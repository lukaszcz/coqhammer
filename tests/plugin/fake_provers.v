(* The settings shared by the cases of fake_cases/, which drive the live
   hammer path -- prover detection, premise selection, translation, the
   command line and output filter of each prover, the status gate, the
   extraction of the core, minimization and reconstruction -- with the fake
   provers of fakebin/ in place of the real ones.  The rule of
   fake_provers.vo puts fakebin/ first on PATH and runs each case, through
   run-fake-cases.sh, in its own rocq process, with the canned outputs its
   "fake-env" header lines name; check-fake-provers.sh then checks what the
   cases printed and what the fakes recorded.  A fake serves the outputs
   named in the environment of its process, so cases that need different
   outputs from one prover are different files.

   The settings make each hammer call issue a fixed sequence of prover
   calls:
   - SAutoLimit 0: no sauto pretactic, so every goal goes to the provers;
   - GSMode 0: one call with the premises of the default prediction, not the
     greedy schedule, which runs up to GSMode calls at once with different
     premise selections.  With one prover enabled, the first call is the
     proof search and the second, if any, the minimization;
   - ReconstrRetries 0: no other proof is tried when reconstruction fails;
   - Predictions 128: keeps the problems small and the run short.  The fakes
     ignore the problem, and a minimized problem is selected from all
     accessible objects, so no check depends on which premises are selected;
   - Debug: the status and owners of each record are printed, and the
     problems are kept in TMPDIR, which the runner points at a directory of
     the case;
   - every prover off: a case turns on the one it tests.
   A case that tests the retry of reconstruction with another ATP proof sets
   GSMode and ReconstrRetries itself, as retry.v does. *)

From Hammer Require Export Hammer.
Require Export spec_defs.

#[export] Set Hammer SAutoLimit 0.
#[export] Set Hammer GSMode 0.
#[export] Set Hammer ReconstrRetries 0.
#[export] Set Hammer Predictions 128.
#[export] Set Hammer Debug.
#[export] Unset Hammer Vampire.
#[export] Unset Hammer Eprover.
#[export] Unset Hammer Z3.
#[export] Unset Hammer CVC4.
