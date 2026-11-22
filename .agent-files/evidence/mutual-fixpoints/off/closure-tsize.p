fof('$_arrow_139', axiom, ![Vvar__140]:(c_24__arrow___24t(cMutual_2etree,cCorelib_2eInit_2eDatatypes_2enat,Vvar__140) => ![Vv__CANONICAL__0]:(cMutual_2etree___24t(Vv__CANONICAL__0) => cCorelib_2eInit_2eDatatypes_2enat___24t(happ(Vvar__140,Vv__CANONICAL__0))))).
fof('$_def_Mutual.tsize$node', axiom, ![Vvar__0___24Anonymous__1502,Vvar__1___24Anonymous__1503]:(cMutual_2etsize___24a1(cMutual_2enode___24a2(Vvar__0___24Anonymous__1502,Vvar__1___24Anonymous__1503)) = cCorelib_2eInit_2eDatatypes_2eS___24a1(c_24__fix__1497__1__fsize___24a1(Vvar__1___24Anonymous__1503)))).
fof('$_discrim_Mutual.fnil$Mutual.fcons', axiom, ![Vvar__0___24Anonymous__1539,Vvar__1___24Anonymous__1540]:~ ((cMutual_2efnil = cMutual_2efcons___24a2(Vvar__0___24Anonymous__1539,Vvar__1___24Anonymous__1540)))).
fof('$_fix_1497_1_fsize$fcons', axiom, ![Vvar__0___24Anonymous__1515,Vvar__1___24Anonymous__1516]:(c_24__fix__1497__1__fsize___24a1(cMutual_2efcons___24a2(Vvar__0___24Anonymous__1515,Vvar__1___24Anonymous__1516)) = cCorelib_2eInit_2eNat_2eadd___24a2(cMutual_2etsize___24a1(Vvar__0___24Anonymous__1515),c_24__fix__1497__1__fsize___24a1(Vvar__1___24Anonymous__1516)))).
fof('$_fix_1497_1_fsize$fnil', axiom, (c_24__fix__1497__1__fsize___24a1(cMutual_2efnil) = cCorelib_2eInit_2eDatatypes_2eO)).
fof('$_inj_Mutual.fcons', axiom, ![Vvar__0___24Anonymous__1545,Vvar__0___24Anonymous__1546,Vvar__1___24Anonymous__1547,Vvar__1___24Anonymous__1548]:((cMutual_2efcons___24a2(Vvar__0___24Anonymous__1545,Vvar__1___24Anonymous__1547) = cMutual_2efcons___24a2(Vvar__0___24Anonymous__1546,Vvar__1___24Anonymous__1548)) => ((Vvar__1___24Anonymous__1547 = Vvar__1___24Anonymous__1548) & (Vvar__0___24Anonymous__1545 = Vvar__0___24Anonymous__1546)))).
fof('$_inj_Mutual.node', axiom, ![Vvar__0___24Anonymous__1566,Vvar__0___24Anonymous__1567,Vvar__1___24Anonymous__1568,Vvar__1___24Anonymous__1569]:((cMutual_2enode___24a2(Vvar__0___24Anonymous__1566,Vvar__1___24Anonymous__1568) = cMutual_2enode___24a2(Vvar__0___24Anonymous__1567,Vvar__1___24Anonymous__1569)) => ((Vvar__1___24Anonymous__1568 = Vvar__1___24Anonymous__1569) & (Vvar__0___24Anonymous__1566 = Vvar__0___24Anonymous__1567)))).
fof('$_inversion_Mutual.forest', axiom, ![VX1532]:(cMutual_2eforest___24t(VX1532) => ((VX1532 = cMutual_2efnil) | ?[Vvar__0___24Anonymous__1533]:(cMutual_2etree___24t(Vvar__0___24Anonymous__1533) & ?[Vvar__1___24Anonymous__1534]:(cMutual_2eforest___24t(Vvar__1___24Anonymous__1534) & (VX1532 = cMutual_2efcons___24a2(Vvar__0___24Anonymous__1533,Vvar__1___24Anonymous__1534))))))).
fof('$_inversion_Mutual.tree', axiom, ![VX1559]:(cMutual_2etree___24t(VX1559) => ?[Vvar__0___24Anonymous__1560]:(cCorelib_2eInit_2eDatatypes_2enat___24t(Vvar__0___24Anonymous__1560) & ?[Vvar__1___24Anonymous__1561]:(cMutual_2eforest___24t(Vvar__1___24Anonymous__1561) & (VX1559 = cMutual_2enode___24a2(Vvar__0___24Anonymous__1560,Vvar__1___24Anonymous__1561)))))).
fof('$_typeof_Mutual.forest', axiom, cType___24t(cMutual_2eforest)).
fof('$_typeof_Mutual.tree', axiom, cType___24t(cMutual_2etree)).
fof('$_typeof_Mutual.tsize', axiom, c_24__arrow___24t(cMutual_2etree,cCorelib_2eInit_2eDatatypes_2enat,cMutual_2etsize)).
fof('_HAMMER_COQ_FALSE', axiom, ~ (p(c_24False))).
fof('_HAMMER_COQ_TRUE', axiom, p(c_24True)).
fof('_HAMMER_COQ_TYPE_TYPE', axiom, cType___24t(cType)).
fof('$adef_Mutual.tsize_$a1', axiom, ![V_24X1]:(happ(cMutual_2etsize,V_24X1) = cMutual_2etsize___24a1(V_24X1))).
fof('$adef_Mutual.fcons_$a2', axiom, ![V_24X1,V_24X2]:(happ(happ(cMutual_2efcons,V_24X1),V_24X2) = cMutual_2efcons___24a2(V_24X1,V_24X2))).
fof('$adef_Corelib.Init.Datatypes.S_$a1', axiom, ![V_24X1]:(happ(cCorelib_2eInit_2eDatatypes_2eS,V_24X1) = cCorelib_2eInit_2eDatatypes_2eS___24a1(V_24X1))).
fof('$adef_Mutual.node_$a2', axiom, ![V_24X1,V_24X2]:(happ(happ(cMutual_2enode,V_24X1),V_24X2) = cMutual_2enode___24a2(V_24X1,V_24X2))).
fof('$adef_Corelib.Init.Nat.add_$a2', axiom, ![V_24X1,V_24X2]:(happ(happ(cCorelib_2eInit_2eNat_2eadd,V_24X1),V_24X2) = cCorelib_2eInit_2eNat_2eadd___24a2(V_24X1,V_24X2))).
fof('$adef_$_fix_1497_1_fsize_$a1', axiom, ![V_24X1]:(happ(c_24__fix__1497__1__fsize,V_24X1) = c_24__fix__1497__1__fsize___24a1(V_24X1))).
fof('$tdef_Mutual.tree', axiom, ![V_24Y]:(cMutual_2etree___24t(V_24Y) <=> t(V_24Y, cMutual_2etree))).
fof('$tdef_$_arrow', axiom, ![V_24X1,V_24X2,V_24Y]:(c_24__arrow___24t(V_24X1,V_24X2,V_24Y) <=> t(V_24Y, c_24__arrow___24a2(V_24X1,V_24X2)))).
fof('$tdef_Mutual.forest', axiom, ![V_24Y]:(cMutual_2eforest___24t(V_24Y) <=> t(V_24Y, cMutual_2eforest))).
fof('$tdef_Type', axiom, ![V_24Y]:(cType___24t(V_24Y) <=> t(V_24Y, cType))).
fof('$tdef_Corelib.Init.Datatypes.nat', axiom, ![V_24Y]:(cCorelib_2eInit_2eDatatypes_2enat___24t(V_24Y) <=> t(V_24Y, cCorelib_2eInit_2eDatatypes_2enat))).
fof('_HAMMER_DIAGNOSTIC', conjecture, (c_24True = c_24True)).
