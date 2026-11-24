#!/usr/bin/env python3
"""Run a command and report the CPU time of its whole process tree.

usage: measure-cpu.py [--wall-limit SECONDS] COMMAND [ARG...]

The command runs with its standard output sent to this script's standard
error and its standard input from /dev/null.  When every process of its tree
has ended, the script prints one line on its standard output:

    <exit code> <user seconds> <system seconds> <lingering> <backstop>

The seconds are those of every process of the tree, the command and all its
descendants, and of nothing else.  The script is a child subreaper
(PR_SET_CHILD_SUBREAPER, Linux): a descendant whose parent ends before it,
such as a prover that htimeout kills together with itself, becomes its child
rather than init's, so it is waited for and its time counted.

A descendant still running LINGER_GRACE seconds after the command has exited,
such as a process a prover left in the background, is killed with SIGKILL,
and so are the processes it leaves in turn, until none remains; <lingering>
is the number of processes so killed.  With --wall-limit, the whole tree is
killed with SIGKILL when the command has not exited after SECONDS of wall
time, and <backstop> is 1 (else 0); the exit code is then that of the killed
command.  The time of killed processes is counted like any other.

On SIGTERM or SIGINT it kills every process of the tree with SIGKILL, waits
for them, prints nothing and exits with status 1.
"""

import ctypes
import os
import resource
import signal
import sys

PR_SET_CHILD_SUBREAPER = 36
# How long the descendants of an exited command may go on before they are
# killed, and how often the tree is killed again once killing has begun, for
# the processes forked while it was being killed.
LINGER_GRACE = 2.0
KILL_INTERVAL = 0.2


class Tree:
    command_exited = False
    stopping = False
    backstop = False
    lingering: set[int] = set()


def descendants() -> list[int]:
    """The processes whose chain of parents leads to this one."""
    children: dict[int, list[int]] = {}
    for entry in os.listdir("/proc"):
        if not entry.isdigit():
            continue
        try:
            with open(f"/proc/{entry}/stat", "rb") as stream:
                stat = stream.read()
        except OSError:
            continue
        # pid (comm) state ppid ...; comm may hold blanks and parentheses.
        ppid = int(stat[stat.rindex(b")") + 2:].split()[1])
        children.setdefault(ppid, []).append(int(entry))
    found, todo = [], [os.getpid()]
    while todo:
        for child in children.get(todo.pop(), []):
            found.append(child)
            todo.append(child)
    return found


def kill_tree() -> list[int]:
    """Send SIGKILL to every descendant: the processes signalled."""
    killed = []
    for pid in descendants():
        try:
            os.kill(pid, signal.SIGKILL)
            killed.append(pid)
        except ProcessLookupError:
            pass
    return killed


def stop(signum, frame) -> None:
    Tree.stopping = True
    kill_tree()


def expire(signum, frame) -> None:
    """The wall limit of the command, or the grace of its descendants, is
    over."""
    killed = kill_tree()
    if Tree.command_exited:
        Tree.lingering.update(killed)
    else:
        Tree.backstop = True


def main() -> int:
    args = sys.argv[1:]
    wall_limit = None
    if args[:1] == ["--wall-limit"] and len(args) >= 2:
        wall_limit = float(args[1])
        args = args[2:]
    if not args:
        print(__doc__.strip().splitlines()[2], file=sys.stderr)
        return 2
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) != 0:
        print(f"measure-cpu.py: prctl: {os.strerror(ctypes.get_errno())}", file=sys.stderr)
        return 2
    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    signal.signal(signal.SIGALRM, expire)
    pid = os.fork()
    if pid == 0:
        try:
            for signum in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM):
                signal.signal(signum, signal.SIG_DFL)
            devnull = os.open(os.devnull, os.O_RDONLY)
            os.dup2(devnull, 0)
            os.dup2(2, 1)
            os.execvp(args[0], args)
        except OSError as error:
            print(f"measure-cpu.py: {args[0]}: {error.strerror}", file=sys.stderr)
        os._exit(127)
    if wall_limit is not None:
        signal.setitimer(signal.ITIMER_REAL, wall_limit, KILL_INTERVAL)
    if Tree.stopping:
        kill_tree()
    code = 127
    while True:
        try:
            waited, status = os.wait()
        except ChildProcessError:
            break
        if waited == pid:
            code = os.waitstatus_to_exitcode(status)
            Tree.command_exited = True
            # The backstop has killed the tree already: go on killing what
            # remains without a grace.
            grace = KILL_INTERVAL if Tree.backstop else LINGER_GRACE
            signal.setitimer(signal.ITIMER_REAL, grace, KILL_INTERVAL)
        if Tree.stopping:
            # A process forked while the tree was being killed survives it.
            kill_tree()
    signal.setitimer(signal.ITIMER_REAL, 0)
    if Tree.stopping:
        return 1
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    print(f"{code} {usage.ru_utime:.3f} {usage.ru_stime:.3f} "
          f"{len(Tree.lingering)} {int(Tree.backstop)}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
