# Renames the fresh names of translator output to canonical ones; see
# transl-meaning-lib.sh, whose canon_* functions are the interface.
#
# A fresh name carries a number minted by Coqterms.unique_id (or, for the
# rules of a family, its cover ordinal).  Its canonical form replaces each such
# number with the rank of that number among the numbers of its family, in order
# of first appearance: the family is the name with the number removed, so
# $_member_57 and $_member_12 become $_member_1 and $_member_2, and
# var_0_n_812 becomes var_0_n_1.  The names minted are
#   $_member_N $_lam_N $_type_N $_arrow_N $_link_N $_prop_N $_cast_N
#   $_fix_N_<f> $_case_<ind>$N $_inversion_<ind>$N $_type_<c>_N $_let_<x>_N
#   unsupported__N var_N var_<x>_N X<N>
# where var_<x>_N refreshes a binder name x, which may itself be fresh
# (var_var_X287_315_331).  Derived names keep their suffixes ($_case_<ind>$N$O,
# $_lam_N_$a2, $tdef_$_type_N).  A line beginning with fof( is TPTP: there a
# symbol c<x> or variable V<x> is decoded as Tptp_out.escape_to_hex wrote it,
# renamed and encoded again, and a quoted axiom name is renamed as it is.
#
# Variables:
#   mode=rename   (default) rename the input, numbering over all of it
#   mode=lines    rename each line on its own
#   mode=key      prefix each line with its own renaming and a tab, as a sort
#                 key that does not depend on the minted numbers
#   mode=resolve  read the renamed problem as the first file, then print the
#                 second with each {name} replaced by the TPTP symbol of the
#                 minted name whose canonical form is name
# Run under LC_ALL=C: names are bytes.

function reset_names() {
  split("", rank)
  split("", minted)
  split("", fam_size)
}

function number_in(fam, num,   key) {
  key = fam SUBSEP num
  if (!(key in rank)) {
    rank[key] = ++fam_size[fam]
    minted[fam SUBSEP rank[key]] = num
  }
  return rank[key]
}

# The number a canonical name stands for, in resolve mode.
function minted_number(fam, canonical,   key) {
  key = fam SUBSEP canonical
  if (!(key in minted)) {
    print "transl-canon: no minted name " fam canonical " in the problem" > "/dev/stderr"
    failed = 1
    exit 2
  }
  return minted[key]
}

# The fresh atoms that may occur anywhere in a name, leftmost first.
function next_atom(s,   best_start, best_len, i) {
  best_start = 0
  for (i = 1; i <= n_atom_patterns; i++) {
    if (match(s, atom_pattern[i]) &&
        (best_start == 0 || RSTART < best_start ||
         (RSTART == best_start && RLENGTH > best_len))) {
      best_start = RSTART
      best_len = RLENGTH
    }
  }
  RSTART = best_start
  RLENGTH = best_len
  return best_start > 0
}

function rename_atoms(s, inverse,   out, atom, fam, num) {
  out = ""
  while (next_atom(s)) {
    atom = substr(s, RSTART, RLENGTH)
    out = out substr(s, 1, RSTART - 1)
    s = substr(s, RSTART + RLENGTH)
    match(atom, /[0-9]+$/)
    fam = substr(atom, 1, RSTART - 1)
    num = substr(atom, RSTART)
    out = out fam (inverse ? minted_number(fam, num) : number_in(fam, num))
  }
  return out s
}

# var_<x>_N, nested k times as var_..._var_<x>_N1..._Nk; else the atoms.
function rename_name(s,   k, rest, nums, i, cur, fam) {
  if (s ~ /^X[0-9]+$/)
    return "X" number_in("X", substr(s, 2))
  if (s !~ /^var_/)
    return rename_atoms(s, 0)
  rest = s
  k = 0
  while (rest ~ /^var_/) {
    rest = substr(rest, 5)
    k++
  }
  for (i = 1; i <= k; i++) {
    if (match(rest, /_[0-9]+$/)) {
      nums[i] = substr(rest, RSTART + 1)
      rest = substr(rest, 1, RSTART - 1)
    } else if (i == k && rest ~ /^[0-9]+$/) {
      nums[i] = rest
      rest = ""
    } else {
      return rename_atoms(s, 0)
    }
  }
  if (rest == "") {
    cur = "var_" number_in("var_", nums[k])
    k--
  } else {
    cur = rename_name(rest)
  }
  for (i = k; i >= 1; i--) {
    fam = "var_" cur "_"
    cur = fam number_in(fam, nums[i])
  }
  return cur
}

function tptp_decode(s,   out, i, c, n) {
  out = ""
  n = length(s)
  for (i = 1; i <= n; i++) {
    c = substr(s, i, 1)
    if (c != "_") {
      out = out c
    } else if (substr(s, i + 1, 1) == "_") {
      out = out "_"
      i++
    } else if (substr(s, i + 1, 2) ~ /^[0-9a-f][0-9a-f]$/) {
      out = out sprintf("%c", hex[substr(s, i + 1, 1)] * 16 + hex[substr(s, i + 2, 1)])
      i += 2
    } else {
      return ""
    }
  }
  return out
}

function tptp_encode(s,   out, i, c) {
  out = ""
  for (i = 1; i <= length(s); i++) {
    c = substr(s, i, 1)
    if (c ~ /[A-Za-z0-9]/)
      out = out c
    else if (c == "_")
      out = out "__"
    else
      out = out sprintf("_%02x", ord[c])
  }
  return out
}

function rename_tptp_token(tok,   name) {
  if (tok !~ /^[cV]/)
    return tok
  name = tptp_decode(substr(tok, 2))
  if (name == "")
    return tok
  return substr(tok, 1, 1) tptp_encode(rename_name(name))
}

# The renaming functions call match(), so a caller saves RSTART and RLENGTH
# before calling one.
function rename_tptp(line,   out, q, seg, start, len) {
  out = ""
  while (line != "") {
    q = index(line, "'")
    seg = q ? substr(line, 1, q - 1) : line
    while (match(seg, /[A-Za-z0-9_]+/)) {
      start = RSTART
      len = RLENGTH
      out = out substr(seg, 1, start - 1) rename_tptp_token(substr(seg, start, len))
      seg = substr(seg, start + len)
    }
    out = out seg
    if (!q)
      break
    line = substr(line, q + 1)
    q = index(line, "'")
    if (!q)
      return out "'" line
    out = out "'" rename_atoms(substr(line, 1, q - 1), 0) "'"
    line = substr(line, q + 1)
  }
  return out
}

function rename_printed(line,   out, start, len) {
  out = ""
  while (match(line, /[A-Za-z0-9_$.'\200-\377]+/)) {
    start = RSTART
    len = RLENGTH
    out = out substr(line, 1, start - 1) rename_name(substr(line, start, len))
    line = substr(line, start + len)
  }
  return out line
}

function rename_line(line) {
  return line ~ /^fof\(/ ? rename_tptp(line) : rename_printed(line)
}

# {name} in a formula, the canonical name resolved and encoded.
function resolve_formula(line,   out, start, len) {
  out = ""
  while (match(line, /\{[^{}]+\}/)) {
    start = RSTART
    len = RLENGTH
    out = out substr(line, 1, start - 1) "c" \
          tptp_encode(rename_atoms(substr(line, start + 1, len - 2), 1))
    line = substr(line, start + len)
  }
  return out line
}

BEGIN {
  n_atom_patterns = split("\\$_(member|lam|type|arrow|link|prop|cast|fix)_[0-9]+" \
                          " \\$_(case|inversion)_[^$]*\\$[0-9]+" \
                          " \\$_(type|let)_[^$]*_[0-9]+" \
                          " unsupported__[0-9]+", atom_pattern, " ")
  for (i = 0; i < 16; i++)
    hex[sprintf("%x", i)] = i
  for (i = 1; i < 256; i++)
    ord[sprintf("%c", i)] = i
  if (mode == "")
    mode = "rename"
  reset_names()
}

mode == "resolve" && FILENAME != ARGV[1] { print resolve_formula($0); next }
mode == "resolve" { rename_line($0); next }
mode == "lines" { reset_names(); print rename_line($0); next }
mode == "key" { reset_names(); print rename_line($0) "\t" $0; next }
{ print rename_line($0) }
