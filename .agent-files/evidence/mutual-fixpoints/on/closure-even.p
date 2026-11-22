fof('$_arrow_12', axiom, ![Vvar__13]:(c_24__arrow___24t(cCorelib_2eInit_2eDatatypes_2enat,cCorelib_2eInit_2eDatatypes_2ebool,Vvar__13) => ![Vv__CANONICAL__0]:(cCorelib_2eInit_2eDatatypes_2enat___24t(Vv__CANONICAL__0) => (((happ(Vvar__13,Vv__CANONICAL__0) = cCorelib_2eInit_2eDatatypes_2etrue) & p(c_24True)) | ((happ(Vvar__13,Vv__CANONICAL__0) = cCorelib_2eInit_2eDatatypes_2efalse) & p(c_24True)))))).
fof('$_def_Mutual.even$O', axiom, (cMutual_2eeven___24a1(cCorelib_2eInit_2eDatatypes_2eO) = cCorelib_2eInit_2eDatatypes_2etrue)).
fof('$_def_Mutual.even$S', axiom, ![Vvar__0___24Anonymous__1359]:(cMutual_2eeven___24a1(cCorelib_2eInit_2eDatatypes_2eS___24a1(Vvar__0___24Anonymous__1359)) = cMutual_2eodd___24a1(Vvar__0___24Anonymous__1359))).
fof('$_def_Mutual.odd$O', axiom, (cMutual_2eodd___24a1(cCorelib_2eInit_2eDatatypes_2eO) = cCorelib_2eInit_2eDatatypes_2efalse)).
fof('$_def_Mutual.odd$S', axiom, ![Vvar__0___24Anonymous__1369]:(cMutual_2eodd___24a1(cCorelib_2eInit_2eDatatypes_2eS___24a1(Vvar__0___24Anonymous__1369)) = cMutual_2eeven___24a1(Vvar__0___24Anonymous__1369))).
fof('$_discrim_Corelib.Init.Datatypes.O$Corelib.Init.Datatypes.S', axiom, ![Vvar__0___24Anonymous__1380]:~ ((cCorelib_2eInit_2eDatatypes_2eO = cCorelib_2eInit_2eDatatypes_2eS___24a1(Vvar__0___24Anonymous__1380)))).
fof('$_inj_Corelib.Init.Datatypes.S', axiom, ![Vvar__0___24Anonymous__1382,Vvar__0___24Anonymous__1383]:((cCorelib_2eInit_2eDatatypes_2eS___24a1(Vvar__0___24Anonymous__1382) = cCorelib_2eInit_2eDatatypes_2eS___24a1(Vvar__0___24Anonymous__1383)) => (Vvar__0___24Anonymous__1382 = Vvar__0___24Anonymous__1383))).
fof('$_inversion_Corelib.Init.Datatypes.nat', axiom, ![VX1377]:(cCorelib_2eInit_2eDatatypes_2enat___24t(VX1377) => ((VX1377 = cCorelib_2eInit_2eDatatypes_2eO) | ?[Vvar__0___24Anonymous__1378]:(cCorelib_2eInit_2eDatatypes_2enat___24t(Vvar__0___24Anonymous__1378) & (VX1377 = cCorelib_2eInit_2eDatatypes_2eS___24a1(Vvar__0___24Anonymous__1378)))))).
fof('$_typeof_Corelib.Init.Datatypes.nat', axiom, cType___24t(cCorelib_2eInit_2eDatatypes_2enat)).
fof('$_typeof_Mutual.even', axiom, (c_24__arrow___24t(cCorelib_2eInit_2eDatatypes_2enat,cCorelib_2eInit_2eDatatypes_2ebool,cMutual_2eeven) & ![Vvar__0__n__1364]:(cCorelib_2eInit_2eDatatypes_2enat___24t(Vvar__0__n__1364) => (((cMutual_2eeven___24a1(Vvar__0__n__1364) = cCorelib_2eInit_2eDatatypes_2etrue) & p(c_24True)) | ((cMutual_2eeven___24a1(Vvar__0__n__1364) = cCorelib_2eInit_2eDatatypes_2efalse) & p(c_24True)))))).
fof('$_typeof_Mutual.odd', axiom, (c_24__arrow___24t(cCorelib_2eInit_2eDatatypes_2enat,cCorelib_2eInit_2eDatatypes_2ebool,cMutual_2eodd) & ![Vvar__0__n__1374]:(cCorelib_2eInit_2eDatatypes_2enat___24t(Vvar__0__n__1374) => (((cMutual_2eodd___24a1(Vvar__0__n__1374) = cCorelib_2eInit_2eDatatypes_2etrue) & p(c_24True)) | ((cMutual_2eodd___24a1(Vvar__0__n__1374) = cCorelib_2eInit_2eDatatypes_2efalse) & p(c_24True)))))).
fof('_HAMMER_COQ_FALSE', axiom, ~ (p(c_24False))).
fof('_HAMMER_COQ_TRUE', axiom, p(c_24True)).
fof('_HAMMER_COQ_TYPE_TYPE', axiom, cType___24t(cType)).
fof('$adef_Mutual.even_$a1', axiom, ![V_24X1]:(happ(cMutual_2eeven,V_24X1) = cMutual_2eeven___24a1(V_24X1))).
fof('$adef_Corelib.Init.Datatypes.S_$a1', axiom, ![V_24X1]:(happ(cCorelib_2eInit_2eDatatypes_2eS,V_24X1) = cCorelib_2eInit_2eDatatypes_2eS___24a1(V_24X1))).
fof('$adef_Mutual.odd_$a1', axiom, ![V_24X1]:(happ(cMutual_2eodd,V_24X1) = cMutual_2eodd___24a1(V_24X1))).
fof('$tdef_$_arrow', axiom, ![V_24X1,V_24X2,V_24Y]:(c_24__arrow___24t(V_24X1,V_24X2,V_24Y) <=> t(V_24Y, c_24__arrow___24a2(V_24X1,V_24X2)))).
fof('$tdef_Type', axiom, ![V_24Y]:(cType___24t(V_24Y) <=> t(V_24Y, cType))).
fof('$tdef_Corelib.Init.Datatypes.nat', axiom, ![V_24Y]:(cCorelib_2eInit_2eDatatypes_2enat___24t(V_24Y) <=> t(V_24Y, cCorelib_2eInit_2eDatatypes_2enat))).
fof('_HAMMER_DIAGNOSTIC', conjecture, (c_24True = c_24True)).
