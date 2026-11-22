fof('$_arrow_17', axiom, ![Vvar__18]:(c_24__arrow___24t(cCorelib_2eInit_2eDatatypes_2enat,cCorelib_2eInit_2eDatatypes_2ebool,Vvar__18) => ![Vv__CANONICAL__0]:(cCorelib_2eInit_2eDatatypes_2enat___24t(Vv__CANONICAL__0) => (((happ(Vvar__18,Vv__CANONICAL__0) = cCorelib_2eInit_2eDatatypes_2etrue) & p(c_24True)) | ((happ(Vvar__18,Vv__CANONICAL__0) = cCorelib_2eInit_2eDatatypes_2efalse) & p(c_24True)))))).
fof('$_def_Mutual.even$O', axiom, (cMutual_2eeven___24a1(cCorelib_2eInit_2eDatatypes_2eO) = cCorelib_2eInit_2eDatatypes_2etrue)).
fof('$_def_Mutual.even$S', axiom, ![Vvar__0___24Anonymous__1452]:(cMutual_2eeven___24a1(cCorelib_2eInit_2eDatatypes_2eS___24a1(Vvar__0___24Anonymous__1452)) = c_24__fix__1448__1__odd___24a1(Vvar__0___24Anonymous__1452))).
fof('$_discrim_Corelib.Init.Datatypes.O$Corelib.Init.Datatypes.S', axiom, ![Vvar__0___24Anonymous__1468]:~ ((cCorelib_2eInit_2eDatatypes_2eO = cCorelib_2eInit_2eDatatypes_2eS___24a1(Vvar__0___24Anonymous__1468)))).
fof('$_fix_1448_1_odd$O', axiom, (c_24__fix__1448__1__odd___24a1(cCorelib_2eInit_2eDatatypes_2eO) = cCorelib_2eInit_2eDatatypes_2efalse)).
fof('$_fix_1448_1_odd$S', axiom, ![Vvar__0___24Anonymous__1457]:(c_24__fix__1448__1__odd___24a1(cCorelib_2eInit_2eDatatypes_2eS___24a1(Vvar__0___24Anonymous__1457)) = cMutual_2eeven___24a1(Vvar__0___24Anonymous__1457))).
fof('$_inj_Corelib.Init.Datatypes.S', axiom, ![Vvar__0___24Anonymous__1470,Vvar__0___24Anonymous__1471]:((cCorelib_2eInit_2eDatatypes_2eS___24a1(Vvar__0___24Anonymous__1470) = cCorelib_2eInit_2eDatatypes_2eS___24a1(Vvar__0___24Anonymous__1471)) => (Vvar__0___24Anonymous__1470 = Vvar__0___24Anonymous__1471))).
fof('$_inversion_Corelib.Init.Datatypes.nat', axiom, ![VX1465]:(cCorelib_2eInit_2eDatatypes_2enat___24t(VX1465) => ((VX1465 = cCorelib_2eInit_2eDatatypes_2eO) | ?[Vvar__0___24Anonymous__1466]:(cCorelib_2eInit_2eDatatypes_2enat___24t(Vvar__0___24Anonymous__1466) & (VX1465 = cCorelib_2eInit_2eDatatypes_2eS___24a1(Vvar__0___24Anonymous__1466)))))).
fof('$_typeof_Corelib.Init.Datatypes.nat', axiom, cType___24t(cCorelib_2eInit_2eDatatypes_2enat)).
fof('$_typeof_Mutual.even', axiom, (c_24__arrow___24t(cCorelib_2eInit_2eDatatypes_2enat,cCorelib_2eInit_2eDatatypes_2ebool,cMutual_2eeven) & ![Vvar__0__n__1462]:(cCorelib_2eInit_2eDatatypes_2enat___24t(Vvar__0__n__1462) => (((cMutual_2eeven___24a1(Vvar__0__n__1462) = cCorelib_2eInit_2eDatatypes_2etrue) & p(c_24True)) | ((cMutual_2eeven___24a1(Vvar__0__n__1462) = cCorelib_2eInit_2eDatatypes_2efalse) & p(c_24True)))))).
fof('_HAMMER_COQ_FALSE', axiom, ~ (p(c_24False))).
fof('_HAMMER_COQ_TRUE', axiom, p(c_24True)).
fof('_HAMMER_COQ_TYPE_TYPE', axiom, cType___24t(cType)).
fof('$adef_$_fix_1448_1_odd_$a1', axiom, ![V_24X1]:(happ(c_24__fix__1448__1__odd,V_24X1) = c_24__fix__1448__1__odd___24a1(V_24X1))).
fof('$adef_Mutual.even_$a1', axiom, ![V_24X1]:(happ(cMutual_2eeven,V_24X1) = cMutual_2eeven___24a1(V_24X1))).
fof('$adef_Corelib.Init.Datatypes.S_$a1', axiom, ![V_24X1]:(happ(cCorelib_2eInit_2eDatatypes_2eS,V_24X1) = cCorelib_2eInit_2eDatatypes_2eS___24a1(V_24X1))).
fof('$tdef_$_arrow', axiom, ![V_24X1,V_24X2,V_24Y]:(c_24__arrow___24t(V_24X1,V_24X2,V_24Y) <=> t(V_24Y, c_24__arrow___24a2(V_24X1,V_24X2)))).
fof('$tdef_Type', axiom, ![V_24Y]:(cType___24t(V_24Y) <=> t(V_24Y, cType))).
fof('$tdef_Corelib.Init.Datatypes.nat', axiom, ![V_24Y]:(cCorelib_2eInit_2eDatatypes_2enat___24t(V_24Y) <=> t(V_24Y, cCorelib_2eInit_2eDatatypes_2enat))).
fof('_HAMMER_DIAGNOSTIC', conjecture, (c_24True = c_24True)).
