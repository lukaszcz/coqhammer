fof('$_arrow_76', axiom, ![Vvar__77]:(c_24__arrow___24t(cMutual_2etree,cCorelib_2eInit_2eDatatypes_2enat,Vvar__77) => ![Vv__CANONICAL__0]:(cMutual_2etree___24t(Vv__CANONICAL__0) => cCorelib_2eInit_2eDatatypes_2enat___24t(happ(Vvar__77,Vv__CANONICAL__0))))).
fof('$_arrow_99', axiom, ![Vvar__100]:(c_24__arrow___24t(cMutual_2eforest,cCorelib_2eInit_2eDatatypes_2enat,Vvar__100) => ![Vv__CANONICAL__0]:(cMutual_2eforest___24t(Vv__CANONICAL__0) => cCorelib_2eInit_2eDatatypes_2enat___24t(happ(Vvar__100,Vv__CANONICAL__0))))).
fof('$_def_Mutual.fsize$fcons', axiom, ![Vvar__0___24Anonymous__1439,Vvar__1___24Anonymous__1438]:(cMutual_2efsize___24a1(cMutual_2efcons___24a2(Vvar__0___24Anonymous__1439,Vvar__1___24Anonymous__1438)) = cCorelib_2eInit_2eNat_2eadd___24a2(cMutual_2etsize___24a1(Vvar__0___24Anonymous__1439),cMutual_2efsize___24a1(Vvar__1___24Anonymous__1438)))).
fof('$_def_Mutual.fsize$fnil', axiom, (cMutual_2efsize___24a1(cMutual_2efnil) = cCorelib_2eInit_2eDatatypes_2eO)).
fof('$_def_Mutual.tsize$node', axiom, ![Vvar__0___24Anonymous__1423,Vvar__1___24Anonymous__1422]:(cMutual_2etsize___24a1(cMutual_2enode___24a2(Vvar__0___24Anonymous__1423,Vvar__1___24Anonymous__1422)) = cCorelib_2eInit_2eDatatypes_2eS___24a1(cMutual_2efsize___24a1(Vvar__1___24Anonymous__1422)))).
fof('$_discrim_Mutual.fnil$Mutual.fcons', axiom, ![Vvar__0___24Anonymous__1483,Vvar__1___24Anonymous__1484]:~ ((cMutual_2efnil = cMutual_2efcons___24a2(Vvar__0___24Anonymous__1483,Vvar__1___24Anonymous__1484)))).
fof('$_inj_Mutual.fcons', axiom, ![Vvar__0___24Anonymous__1489,Vvar__0___24Anonymous__1490,Vvar__1___24Anonymous__1491,Vvar__1___24Anonymous__1492]:((cMutual_2efcons___24a2(Vvar__0___24Anonymous__1489,Vvar__1___24Anonymous__1491) = cMutual_2efcons___24a2(Vvar__0___24Anonymous__1490,Vvar__1___24Anonymous__1492)) => ((Vvar__1___24Anonymous__1491 = Vvar__1___24Anonymous__1492) & (Vvar__0___24Anonymous__1489 = Vvar__0___24Anonymous__1490)))).
fof('$_inj_Mutual.node', axiom, ![Vvar__0___24Anonymous__1462,Vvar__0___24Anonymous__1463,Vvar__1___24Anonymous__1464,Vvar__1___24Anonymous__1465]:((cMutual_2enode___24a2(Vvar__0___24Anonymous__1462,Vvar__1___24Anonymous__1464) = cMutual_2enode___24a2(Vvar__0___24Anonymous__1463,Vvar__1___24Anonymous__1465)) => ((Vvar__1___24Anonymous__1464 = Vvar__1___24Anonymous__1465) & (Vvar__0___24Anonymous__1462 = Vvar__0___24Anonymous__1463)))).
fof('$_inversion_Mutual.forest', axiom, ![VX1476]:(cMutual_2eforest___24t(VX1476) => ((VX1476 = cMutual_2efnil) | ?[Vvar__0___24Anonymous__1478]:(cMutual_2etree___24t(Vvar__0___24Anonymous__1478) & ?[Vvar__1___24Anonymous__1477]:(cMutual_2eforest___24t(Vvar__1___24Anonymous__1477) & (VX1476 = cMutual_2efcons___24a2(Vvar__0___24Anonymous__1478,Vvar__1___24Anonymous__1477))))))).
fof('$_inversion_Mutual.tree', axiom, ![VX1455]:(cMutual_2etree___24t(VX1455) => ?[Vvar__0___24Anonymous__1457]:(cCorelib_2eInit_2eDatatypes_2enat___24t(Vvar__0___24Anonymous__1457) & ?[Vvar__1___24Anonymous__1456]:(cMutual_2eforest___24t(Vvar__1___24Anonymous__1456) & (VX1455 = cMutual_2enode___24a2(Vvar__0___24Anonymous__1457,Vvar__1___24Anonymous__1456)))))).
fof('$_typeof_Mutual.forest', axiom, cType___24t(cMutual_2eforest)).
fof('$_typeof_Mutual.fsize', axiom, c_24__arrow___24t(cMutual_2eforest,cCorelib_2eInit_2eDatatypes_2enat,cMutual_2efsize)).
fof('$_typeof_Mutual.tree', axiom, cType___24t(cMutual_2etree)).
fof('$_typeof_Mutual.tsize', axiom, c_24__arrow___24t(cMutual_2etree,cCorelib_2eInit_2eDatatypes_2enat,cMutual_2etsize)).
fof('_HAMMER_COQ_FALSE', axiom, ~ (p(c_24False))).
fof('_HAMMER_COQ_TRUE', axiom, p(c_24True)).
fof('_HAMMER_COQ_TYPE_TYPE', axiom, cType___24t(cType)).
fof('$adef_Mutual.tsize_$a1', axiom, ![V_24X1]:(happ(cMutual_2etsize,V_24X1) = cMutual_2etsize___24a1(V_24X1))).
fof('$adef_Mutual.fcons_$a2', axiom, ![V_24X1,V_24X2]:(happ(happ(cMutual_2efcons,V_24X1),V_24X2) = cMutual_2efcons___24a2(V_24X1,V_24X2))).
fof('$adef_Mutual.fsize_$a1', axiom, ![V_24X1]:(happ(cMutual_2efsize,V_24X1) = cMutual_2efsize___24a1(V_24X1))).
fof('$adef_Corelib.Init.Datatypes.S_$a1', axiom, ![V_24X1]:(happ(cCorelib_2eInit_2eDatatypes_2eS,V_24X1) = cCorelib_2eInit_2eDatatypes_2eS___24a1(V_24X1))).
fof('$adef_Mutual.node_$a2', axiom, ![V_24X1,V_24X2]:(happ(happ(cMutual_2enode,V_24X1),V_24X2) = cMutual_2enode___24a2(V_24X1,V_24X2))).
fof('$adef_Corelib.Init.Nat.add_$a2', axiom, ![V_24X1,V_24X2]:(happ(happ(cCorelib_2eInit_2eNat_2eadd,V_24X1),V_24X2) = cCorelib_2eInit_2eNat_2eadd___24a2(V_24X1,V_24X2))).
fof('$tdef_Mutual.tree', axiom, ![V_24Y]:(cMutual_2etree___24t(V_24Y) <=> t(V_24Y, cMutual_2etree))).
fof('$tdef_$_arrow', axiom, ![V_24X1,V_24X2,V_24Y]:(c_24__arrow___24t(V_24X1,V_24X2,V_24Y) <=> t(V_24Y, c_24__arrow___24a2(V_24X1,V_24X2)))).
fof('$tdef_Mutual.forest', axiom, ![V_24Y]:(cMutual_2eforest___24t(V_24Y) <=> t(V_24Y, cMutual_2eforest))).
fof('$tdef_Type', axiom, ![V_24Y]:(cType___24t(V_24Y) <=> t(V_24Y, cType))).
fof('$tdef_Corelib.Init.Datatypes.nat', axiom, ![V_24Y]:(cCorelib_2eInit_2eDatatypes_2enat___24t(V_24Y) <=> t(V_24Y, cCorelib_2eInit_2eDatatypes_2enat))).
fof('_HAMMER_DIAGNOSTIC', conjecture, (c_24True = c_24True)).
