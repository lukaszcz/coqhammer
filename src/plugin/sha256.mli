(* SHA-256 (FIPS 180-4) of a byte string, as 64 lowercase hexadecimal
   digits: the form sha256sum prints. *)
val hex_digest : string -> string
