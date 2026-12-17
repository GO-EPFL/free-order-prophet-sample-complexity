import FreeOrder.FullInfo.WidePost.B0001
import FreeOrder.FullInfo.WidePost.B0002
import FreeOrder.FullInfo.WidePost.B0003
import FreeOrder.FullInfo.WidePost.B0004
import FreeOrder.FullInfo.WidePost.B0005
import FreeOrder.FullInfo.WidePost.B0006
import FreeOrder.FullInfo.WidePost.B0007
import FreeOrder.FullInfo.WidePost.B0008
import FreeOrder.FullInfo.WidePost.B0009
import FreeOrder.FullInfo.WidePost.B0010
import FreeOrder.FullInfo.WidePost.B0011
import FreeOrder.FullInfo.WidePost.B0012
import FreeOrder.FullInfo.WidePost.B0013
import FreeOrder.FullInfo.WidePost.B0014
import FreeOrder.FullInfo.WidePost.B0015
import FreeOrder.FullInfo.WidePost.B0016
import FreeOrder.FullInfo.WidePost.B0017
import FreeOrder.FullInfo.WidePost.B0018
import FreeOrder.FullInfo.WidePost.B0019
import FreeOrder.FullInfo.WidePost.B0020
import FreeOrder.FullInfo.WidePost.B0021
import FreeOrder.FullInfo.WidePost.B0022
import FreeOrder.FullInfo.WidePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenWidePost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q1xInput.drop 0)
theorem z1Ok : Solved pWide .post 73 2 z1 :=
  (q1xDone.slice (a:=0) (m:=2) (by decide +kernel)).of_first
def z2 : Cubes := (q1xInput.drop 2)
theorem z2Ok : Solved pWide .post 74 11 z2 :=
  (q1xDone.slice (a:=2) (m:=11) (by decide +kernel)).of_first
def z3 : Cubes := (q10xInput.drop 0)
theorem z3Ok : Solved pWide .post 74 6 z3 :=
  (q10xDone.slice (a:=0) (m:=6) (by decide +kernel)).of_first
def z4 : Cubes := (q13xInput.drop 0)
theorem z4Ok : Solved pWide .post 74 1 z4 :=
  (q13xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z1Ok.routeTo (v:=(q13xLeft.drop 0)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z1Ok.routeTo (v:=(q13xRight.drop 0)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z5 : Cubes := z2.append 11 z3
theorem z5Ok : Solved pWide .post 74 17 z5 :=
  z2Ok.append z3Ok
def z6 : Cubes := z5.append 17 z4
theorem z6Ok : Solved pWide .post 74 18 z6 :=
  z5Ok.append z4Ok
def z7 : Cubes := (q1xInput.drop 13)
theorem z7Ok : Solved pWide .post 75 87 z7 :=
  (q1xDone.slice (a:=13) (m:=87) (by decide +kernel)).of_first
def z8 : Cubes := (q8xInput.drop 0)
theorem z8Ok : Solved pWide .post 75 29 z8 :=
  (q8xDone.slice (a:=0) (m:=29) (by decide +kernel)).of_first
def z9 : Cubes := (q10xInput.drop 6)
theorem z9Ok : Solved pWide .post 75 29 z9 :=
  (q10xDone.slice (a:=6) (m:=29) (by decide +kernel)).of_first
def z10 : Cubes := (q18xInput.drop 0)
theorem z10Ok : Solved pWide .post 75 9 z10 :=
  (q18xDone.slice (offset:=0) (m:=9) (by decide +kernel)).apply (z6Ok.routeTo (v:=(q18xLeft.drop 0)) (code:=0x00090010000f000e00110003000d000c000b) (by decide +kernel) (by decide +kernel)) (z6Ok.routeTo (v:=(q18xRight.drop 0)) (code:=0x000a00080007000600050004000200010000) (by decide +kernel) (by decide +kernel))
def z11 : Cubes := z7.append 87 z8
theorem z11Ok : Solved pWide .post 75 116 z11 :=
  z7Ok.append z8Ok
def z12 : Cubes := z9.append 29 z10
theorem z12Ok : Solved pWide .post 75 38 z12 :=
  z9Ok.append z10Ok
def z13 : Cubes := z11.append 116 z12
theorem z13Ok : Solved pWide .post 75 154 z13 :=
  z11Ok.append z12Ok
def z14 : Cubes := (q1xInput.drop 100)
theorem z14Ok : Solved pWide .post 76 76 z14 :=
  (q1xDone.slice (a:=100) (m:=76) (by decide +kernel)).of_first
def z15 : Cubes := (q2xInput.drop 0)
theorem z15Ok : Solved pWide .post 76 125 z15 :=
  (q2xDone.slice (a:=0) (m:=125) (by decide +kernel)).of_first
def z16 : Cubes := (q8xInput.drop 29)
theorem z16Ok : Solved pWide .post 76 29 z16 :=
  (q8xDone.slice (a:=29) (m:=29) (by decide +kernel)).of_first
def z17 : Cubes := (q10xInput.drop 35)
theorem z17Ok : Solved pWide .post 76 33 z17 :=
  (q10xDone.slice (a:=35) (m:=33) (by decide +kernel)).of_first
def z18 : Cubes := (q13xInput.drop 1)
theorem z18Ok : Solved pWide .post 76 27 z18 :=
  (q13xDone.slice (offset:=1) (m:=27) (by decide +kernel)).apply (z13Ok.routeTo (v:=(q13xLeft.drop 1)) (code:=0x0073007200710070006f006e006d006c006b006a0069006800670066006500640063006200610060005f005e005d005c005b005a0057) (by decide +kernel) (by decide +kernel)) (z13Ok.routeTo (v:=(q13xRight.drop 1)) (code:=0x0056005500540053005200510050004f004e004d004c004b004a0049004800470046004500440043004200410040003f003e003d0058) (by decide +kernel) (by decide +kernel))
def z19 : Cubes := (q16xInput.drop 0)
theorem z19Ok : Solved pWide .post 76 47 z19 :=
  (q16xDone.slice (offset:=0) (m:=47) (by decide +kernel)).apply (z13Ok.routeTo (v:=(q16xLeft.drop 0)) (code:=0x003b00370036003500330099008f008d0097008a00890095008700850083002a002900920080007f002700250024007d0022007b001f001e001d0078001b00190018007500110010000f000e000d000c000b005900080006000400020000) (by decide +kernel) (by decide +kernel)) (z13Ok.routeTo (v:=(q16xRight.drop 0)) (code:=0x003c003a00390038003400320090008e0098008c008b00960088008600840094002b009300820081002800260091007e0023007c0021007a00200079001c001a007700760017001600150014001300740012000a00090007000500030001) (by decide +kernel) (by decide +kernel))
def z20 : Cubes := (q18xInput.drop 9)
theorem z20Ok : Solved pWide .post 76 3 z20 :=
  (q18xDone.slice (offset:=9) (m:=3) (by decide +kernel)).apply (z13Ok.routeTo (v:=(q18xLeft.drop 9)) (code:=0x0030002e002c) (by decide +kernel) (by decide +kernel)) (z13Ok.routeTo (v:=(q18xRight.drop 9)) (code:=0x0031002f002d) (by decide +kernel) (by decide +kernel))
def z21 : Cubes := z14.append 76 z15
theorem z21Ok : Solved pWide .post 76 201 z21 :=
  z14Ok.append z15Ok
def z22 : Cubes := z16.append 29 z17
theorem z22Ok : Solved pWide .post 76 62 z22 :=
  z16Ok.append z17Ok
def z23 : Cubes := z18.append 27 z19
theorem z23Ok : Solved pWide .post 76 74 z23 :=
  z18Ok.append z19Ok
def z24 : Cubes := z21.append 201 z22
theorem z24Ok : Solved pWide .post 76 263 z24 :=
  z21Ok.append z22Ok
def z25 : Cubes := z23.append 74 z20
theorem z25Ok : Solved pWide .post 76 77 z25 :=
  z23Ok.append z20Ok
def z26 : Cubes := z24.append 263 z25
theorem z26Ok : Solved pWide .post 76 340 z26 :=
  z24Ok.append z25Ok
def z27 : Cubes := (q2xInput.drop 125)
theorem z27Ok : Solved pWide .post 77 51 z27 :=
  (q2xDone.slice (a:=125) (m:=51) (by decide +kernel)).of_first
def z28 : Cubes := (q3xInput.drop 0)
theorem z28Ok : Solved pWide .post 77 151 z28 :=
  (q3xDone.slice (a:=0) (m:=151) (by decide +kernel)).of_first
def z29 : Cubes := (q8xInput.drop 58)
theorem z29Ok : Solved pWide .post 77 46 z29 :=
  (q8xDone.slice (a:=58) (m:=46) (by decide +kernel)).of_first
def z30 : Cubes := (q10xInput.drop 68)
theorem z30Ok : Solved pWide .post 77 20 z30 :=
  (q10xDone.slice (a:=68) (m:=20) (by decide +kernel)).of_first
def z31 : Cubes := (q13xInput.drop 28)
theorem z31Ok : Solved pWide .post 77 96 z31 :=
  (q13xDone.slice (offset:=28) (m:=96) (by decide +kernel)).apply (z26Ok.routeTo (v:=(q13xLeft.drop 28)) (code:=0x00e500e400b200b100ae00ad00aa00a900a600a500e300e200e100e000df00de00dd00dc00db00da00d900d800d700d600d500d400d300d200d100d0008f008d008700850080007f0079014e007701050070014b006e01490066014700640101005d005a014400ff01420053004f013f00fb013d004900460045013a01380137003b00360136013300f200f0002f00270023013000ef00ed001d001a00180015012b012a00ec000e0127000c0008012400e9000500ce000300cc000000cb00c9) (by decide +kernel) (by decide +kernel)) (z26Ok.routeTo (v:=(q13xRight.drop 28)) (code:=0x00b600b500b400b300b000af00ac00ab00a800a700a400a300a200a100a0009f009e009d009c009b009a0099009800970096009500940093009200910090008e0088008601500106007b014f0078014d0073014c006f014a00670148006501460062005c0145005901430055005201410140013e004b004a0048013c013b0139003c003a00350135013400f10030002e002601320131012f001e001c001b0019012d012c01290011000d000f000b000a0123000600cf000400cd0002000100ca) (by decide +kernel) (by decide +kernel))
def z32 : Cubes := (q16xInput.drop 47)
theorem z32Ok : Solved pWide .post 77 24 z32 :=
  (q16xDone.slice (offset:=47) (m:=24) (by decide +kernel)).apply (z26Ok.routeTo (v:=(q16xLeft.drop 47)) (code:=0x008a008900830081007c007a007400710069006801520060005e005b00540050003900380034002c002a002800240017) (by decide +kernel) (by decide +kernel)) (z26Ok.routeTo (v:=(q16xRight.drop 47)) (code:=0x008c008b00840082007e007d00750072006b006a01530061005f015100570056003f003e003d002d002b00290025001f) (by decide +kernel) (by decide +kernel))
def z33 : Cubes := (q18xInput.drop 12)
theorem z33Ok : Solved pWide .post 77 50 z33 :=
  (q18xDone.slice (offset:=12) (m:=50) (by decide +kernel)).apply (z26Ok.routeTo (v:=(q18xLeft.drop 12)) (code:=0x0120011e011c011a01180116011401120110010e010c010a0109010800c500c300c100bf00bd00bb00b900b7010401030102010000fd00fc004e004c00f900f700440042004000f500f300330031002100ee00160013012800ea01260009012200e700e6) (by decide +kernel) (by decide +kernel)) (z26Ok.routeTo (v:=(q18xRight.drop 12)) (code:=0x0121011f011d011b01190117011501130111010f010d010b00c800c700c600c400c200c000be00bc00ba00b80076006d006c006300fe00580051004d00fa00f800470043004100f600f40037003200220020012e0014001200eb001001250007010700e8) (by decide +kernel) (by decide +kernel))
def z34 : Cubes := z27.append 51 z28
theorem z34Ok : Solved pWide .post 77 202 z34 :=
  z27Ok.append z28Ok
def z35 : Cubes := z29.append 46 z30
theorem z35Ok : Solved pWide .post 77 66 z35 :=
  z29Ok.append z30Ok
def z36 : Cubes := z31.append 96 z32
theorem z36Ok : Solved pWide .post 77 120 z36 :=
  z31Ok.append z32Ok
def z37 : Cubes := z34.append 202 z35
theorem z37Ok : Solved pWide .post 77 268 z37 :=
  z34Ok.append z35Ok
def z38 : Cubes := z36.append 120 z33
theorem z38Ok : Solved pWide .post 77 170 z38 :=
  z36Ok.append z33Ok
def z39 : Cubes := z37.append 268 z38
theorem z39Ok : Solved pWide .post 77 438 z39 :=
  z37Ok.append z38Ok
def z40 : Cubes := (q3xInput.drop 151)
theorem z40Ok : Solved pWide .post 78 25 z40 :=
  (q3xDone.slice (a:=151) (m:=25) (by decide +kernel)).of_first
def z41 : Cubes := (q4xInput.drop 0)
theorem z41Ok : Solved pWide .post 78 153 z41 :=
  (q4xDone.slice (a:=0) (m:=153) (by decide +kernel)).of_first
def z42 : Cubes := (q8xInput.drop 104)
theorem z42Ok : Solved pWide .post 78 32 z42 :=
  (q8xDone.slice (a:=104) (m:=32) (by decide +kernel)).of_first
def z43 : Cubes := (q12xInput.drop 0)
theorem z43Ok : Solved pWide .post 78 1 z43 :=
  (q12xDone.slice (a:=0) (m:=1) (by decide +kernel)).of_first
def z44 : Cubes := (q13xInput.drop 124)
theorem z44Ok : Solved pWide .post 78 112 z44 :=
  (q13xDone.slice (offset:=124) (m:=112) (by decide +kernel)).apply (z39Ok.routeTo (v:=(q13xLeft.drop 124)) (code:=0x00c800c600c400c200f700f600f500f400f300f200f100f000ef01a900ee01a800ed01a700ec01a600eb01a500ea01a400e901a300e801a200e701a100e601a000e5016b00e4016a00e300e2009500940091009000e100e000df00de00dd00dc00db00da00830082007d007c00d900d8007400720069006600d700d6005d005c01820055018000510049017e0046003e017c003b0034017b01790030017801760026001e017401980194001401730171018f0104010101700010016d018e00ff00fd000b000a00d3018b00d100fc00fb00cf00cd018700cc018500fa000200ca) (by decide +kernel) (by decide +kernel)) (z39Ok.routeTo (v:=(q13xRight.drop 124)) (code:=0x00c900c700c500c300c100c000bf00be00bd00bc00bb00ba00b900b800b700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a800a700a600a500a400a300a2009900980097009600930092008f008e008d008c008b008a0087008600850084007f007e0077007600750073006b006800610060005f005e0183005701810052004c017f00470040017d003c00360035017a0031002b01770027002101750199019500160015017201900105010300130012016f000f018d00fe000d000c016c018c00d2018a018900d000ce0188000501860184000300cb) (by decide +kernel) (by decide +kernel))
def z45 : Cubes := (q16xInput.drop 71)
theorem z45Ok : Solved pWide .post 78 36 z45 :=
  (q16xDone.slice (offset:=71) (m:=36) (by decide +kernel)).apply (z39Ok.routeTo (v:=(q16xLeft.drop 71)) (code:=0x01b401b201b001ae01ac01aa00630062004f004e004b003a0039019e019d00380037002900250024019b019a0023010a00200019013001930108019201910107010600d500d40009) (by decide +kernel) (by decide +kernel)) (z39Ok.routeTo (v:=(q16xRight.drop 71)) (code:=0x01b501b301b101af01ad01ab006d006c00590058004d00450044019f004300420041002a002f002e019c010b002d002c0022001a0017001d001c01970196001b010901020100000e) (by decide +kernel) (by decide +kernel))
def z46 : Cubes := (q18xInput.drop 62)
theorem z46Ok : Solved pWide .post 78 71 z46 :=
  (q18xDone.slice (offset:=62) (m:=71) (by decide +kernel)).apply (z39Ok.routeTo (v:=(q18xLeft.drop 62)) (code:=0x01680166016401620160015e015c015a01580156015401520150014e00a0009e009c009a00880080007a00780070006e0067014d014c014b014a005401490148004801460144003d014201400032013e013c013b013901370136013401320131012e012c012a01280126016e012401220120011e0008011b011900060117011501130112010f010e00f9000000f8) (by decide +kernel) (by decide +kernel)) (z39Ok.routeTo (v:=(q18xRight.drop 62)) (code:=0x01690167016501630161015f015d015b01590157015501530151014f00a1009f009d009b00890081007b00790071006f006a00650064005b005a005600530050004a01470145003f014301410033013f013d0028013a0138001f013501330018012f012d012b012901270011012501230121011f011d011c011a0007011801160114000401110110010d0001010c) (by decide +kernel) (by decide +kernel))
def z47 : Cubes := z40.append 25 z41
theorem z47Ok : Solved pWide .post 78 178 z47 :=
  z40Ok.append z41Ok
def z48 : Cubes := z42.append 32 z43
theorem z48Ok : Solved pWide .post 78 33 z48 :=
  z42Ok.append z43Ok
def z49 : Cubes := z44.append 112 z45
theorem z49Ok : Solved pWide .post 78 148 z49 :=
  z44Ok.append z45Ok
def z50 : Cubes := z47.append 178 z48
theorem z50Ok : Solved pWide .post 78 211 z50 :=
  z47Ok.append z48Ok
def z51 : Cubes := z49.append 148 z46
theorem z51Ok : Solved pWide .post 78 219 z51 :=
  z49Ok.append z46Ok
def z52 : Cubes := z50.append 211 z51
theorem z52Ok : Solved pWide .post 78 430 z52 :=
  z50Ok.append z51Ok
def z53 : Cubes := (q4xInput.drop 153)
theorem z53Ok : Solved pWide .post 79 23 z53 :=
  (q4xDone.slice (a:=153) (m:=23) (by decide +kernel)).of_first
def z54 : Cubes := q5xInput
theorem z54Ok : Solved pWide .post 79 176 z54 :=
  q5xDone.of_first
def z55 : Cubes := (q6xInput.drop 0)
theorem z55Ok : Solved pWide .post 79 31 z55 :=
  (q6xDone.slice (a:=0) (m:=31) (by decide +kernel)).of_first
def z56 : Cubes := (q8xInput.drop 136)
theorem z56Ok : Solved pWide .post 79 26 z56 :=
  (q8xDone.slice (a:=136) (m:=26) (by decide +kernel)).of_first
def z57 : Cubes := (q12xInput.drop 1)
theorem z57Ok : Solved pWide .post 79 1 z57 :=
  (q12xDone.slice (a:=1) (m:=1) (by decide +kernel)).of_first
def z58 : Cubes := (q13xInput.drop 236)
theorem z58Ok : Solved pWide .post 79 20 z58 :=
  (q13xDone.slice (offset:=236) (m:=20) (by decide +kernel)).apply (z52Ok.routeTo (v:=(q13xLeft.drop 236)) (code:=0x00c500c40024014c014a014800c300c2001a0016000e017800c100c0014300bb00ba00b700b600b4) (by decide +kernel) (by decide +kernel)) (z52Ok.routeTo (v:=(q13xRight.drop 236)) (code:=0x0150014f0025014d014b014901470146001d00190010000d01450144000600bd00bc00b900b800b5) (by decide +kernel) (by decide +kernel))
def z59 : Cubes := (q14xInput.drop 0)
theorem z59Ok : Solved pWide .post 79 54 z59 :=
  (q14xDone.slice (offset:=0) (m:=54) (by decide +kernel)).apply (z52Ok.routeTo (v:=(q14xLeft.drop 0)) (code:=0x0166016501640163016201610126012401220120009e009c009a00980096009400920090008e008c00d100d000cf00ce00cd019f00cc019e00cb019d00ca019c00c9011e00c8011d007a0074006b00690060005e0055015f004c015d00c7015a015800c6003c003301530151) (by decide +kernel) (by decide +kernel)) (z52Ok.routeTo (v:=(q14xRight.drop 0)) (code:=0x00ad00a800a700a600a500a400a300a200a100a0009f009d009b00990097009500930091008f008d008b008a0089008800870086008500840083008200810080007f007e007d007c007b0075006d006a0061005f00560160004d015e0049015b0159003f003d003401540152) (by decide +kernel) (by decide +kernel))
def z60 : Cubes := (q16xInput.drop 107)
theorem z60Ok : Solved pWide .post 79 93 z60 :=
  (q16xDone.slice (offset:=107) (m:=93) (by decide +kernel)).apply (z52Ok.routeTo (v:=(q16xLeft.drop 107)) (code:=0x0141013f013d013b01390137013401330130012f012c012b012801270123011f01ac01aa01a801a601a401a201a0019b006c00620199019801950194005701930190018f00ff018e0043018a0042018900f90041018800400032018400310030018300f2002f0182002e002d0023017e00220021017d00ee0020017c001f001e00e60177000c000b00e40176000a00090175000800e300e200da0170016f00d900d8016e00d700bf016d00be00d600d5000100b30168016700b2) (by decide +kernel) (by decide +kernel)) (z52Ok.routeTo (v:=(q16xRight.drop 107)) (code:=0x01420140013e013c013a01380136013501320131012e012d012a01290125012101ad01ab01a901a701a501a301a1007100700064019a0063005901970058019600510192005001910047018d0046018c00fc0045018b0044003b0187003a0039018600f50038018500370036002b0181002a0029018000ef0028017f002700260017017b0015001400ea017a001300120179001100e900e800e10174017300df00de017200050004017100dd00dc00db016c016b016a016900d3) (by decide +kernel) (by decide +kernel))
def z61 : Cubes := (q18xInput.drop 133)
theorem z61Ok : Solved pWide .post 79 48 z61 :=
  (q18xDone.slice (offset:=133) (m:=48) (by decide +kernel)).apply (z52Ok.routeTo (v:=(q18xLeft.drop 133)) (code:=0x00b000ae00ab00a9011b0119011701150078007601130072006e006701110065010f010d005c010b005a010901070053010501040102004e0100004a015c00fd00fa015600f800f6015500f3014e00f000ed001800eb000f00e500e000d40000) (by decide +kernel) (by decide +kernel)) (z52Ok.routeTo (v:=(q18xRight.drop 133)) (code:=0x00b100af00ac00aa011c011a011801160079007701140073006f0068011200660110010e005d010c005b010a01080054010600520103004f0101004b004800fe00fb0157003e00f7003500f4002c00f1001c001b00ec00d200e7000700030002) (by decide +kernel) (by decide +kernel))
def z62 : Cubes := z53.append 23 z54
theorem z62Ok : Solved pWide .post 79 199 z62 :=
  z53Ok.append z54Ok
def z63 : Cubes := z55.append 31 z56
theorem z63Ok : Solved pWide .post 79 57 z63 :=
  z55Ok.append z56Ok
def z64 : Cubes := z57.append 1 z58
theorem z64Ok : Solved pWide .post 79 21 z64 :=
  z57Ok.append z58Ok
def z65 : Cubes := z59.append 54 z60
theorem z65Ok : Solved pWide .post 79 147 z65 :=
  z59Ok.append z60Ok
def z66 : Cubes := z62.append 199 z63
theorem z66Ok : Solved pWide .post 79 256 z66 :=
  z62Ok.append z63Ok
def z67 : Cubes := z64.append 21 z65
theorem z67Ok : Solved pWide .post 79 168 z67 :=
  z64Ok.append z65Ok
def z68 : Cubes := z66.append 256 z67
theorem z68Ok : Solved pWide .post 79 424 z68 :=
  z66Ok.append z67Ok
def z69 : Cubes := z68.append 424 z61
theorem z69Ok : Solved pWide .post 79 472 z69 :=
  z68Ok.append z61Ok
def z70 : Cubes := (q6xInput.drop 31)
theorem z70Ok : Solved pWide .post 80 145 z70 :=
  (q6xDone.slice (a:=31) (m:=145) (by decide +kernel)).of_first
def z71 : Cubes := (q7xInput.drop 0)
theorem z71Ok : Solved pWide .post 80 2 z71 :=
  (q7xDone.slice (a:=0) (m:=2) (by decide +kernel)).of_first
def z72 : Cubes := (q8xInput.drop 162)
theorem z72Ok : Solved pWide .post 80 5 z72 :=
  (q8xDone.slice (a:=162) (m:=5) (by decide +kernel)).of_first
def z73 : Cubes := (q11xInput.drop 0)
theorem z73Ok : Solved pWide .post 80 20 z73 :=
  (q11xDone.slice (a:=0) (m:=20) (by decide +kernel)).of_first
def z74 : Cubes := (q14xInput.drop 54)
theorem z74Ok : Solved pWide .post 80 98 z74 :=
  (q14xDone.slice (offset:=54) (m:=98) (by decide +kernel)).apply (z69Ok.routeTo (v:=(q14xLeft.drop 54)) (code:=0x01a7014a01a6014901a5014801a4014701a3014601a2014501a101a0019f019e019d019c019b019a019901980197019601950194019301920191012a0128006d006900670063005e005d005800530052004e0049004800ff0041018f00fe003e003c018c00fd01c40189018800fc01bf00310185018400fb011c017f017d00fa01190019017801760175017400f8001201b00010016e016c016b016a01ae016401630161015f01aa0005015801570155015300f6014e014c00ef00ee00ec00ea00e700e6) (by decide +kernel) (by decide +kernel)) (z69Ok.routeTo (v:=(q14xRight.drop 54)) (code:=0x00e100e000db00da00d500d400cf00ce00c900c800c300c200bd00bc00b700b600b100b000ab00aa00a500a0009b00960091008c00870082007d0072006f006e006a006800640061005f005a005600540050004b004a0046004201900040003f018e018d003b01c5018b018a003301c0003201870186002401ba01820180001c01b6001b017b017a0179017700f9001301b1001101710170016f016d000e016701660165016200090007015b015a0159015600f7014f014d00f0014b00ed00eb00e900e8) (by decide +kernel) (by decide +kernel))
def z75 : Cubes := (q16xInput.drop 200)
theorem z75Ok : Solved pWide .post 80 56 z75 :=
  (q16xDone.slice (offset:=200) (m:=56) (by decide +kernel)).apply (z69Ok.routeTo (v:=(q16xLeft.drop 200)) (code:=0x01d401430141013f013d013b01390137013501330130012f012c012b012701d200600055004f01d0004c01ce004301cb01ca01c9003d01c60039003801c101bc002c002b01bb00210020001f01b7001701b30014011701b20100000c01ac010a010901ab00f500f400f301a800f200f1) (by decide +kernel) (by decide +kernel)) (z69Ok.routeTo (v:=(q16xRight.drop 200)) (code:=0x01d5014401420140013e013c013a01380136013401320131012e012d012901d300620057005901d1004d01cf004401cc004501cd01c801c701c3003a01c201be0030002f01bd002301b9002201b8001a01b50018011801b4000f000d01af010c010b01ad00020000010301a901020101) (by decide +kernel) (by decide +kernel))
def z76 : Cubes := (q17xInput.drop 0)
theorem z76Ok : Solved pWide .post 80 1 z76 :=
  (q17xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z69Ok.routeTo (v:=(q17xLeft.drop 0)) (code:=0x01d6) (by decide +kernel) (by decide +kernel)) (z69Ok.routeTo (v:=(q17xRight.drop 0)) (code:=0x01d7) (by decide +kernel) (by decide +kernel))
def z77 : Cubes := (q18xInput.drop 181)
theorem z77Ok : Solved pWide .post 80 75 z77 :=
  (q18xDone.slice (offset:=181) (m:=75) (by decide +kernel)).apply (z69Ok.routeTo (v:=(q18xLeft.drop 181)) (code:=0x00d200d000cc00ca00c600c400c000be00ba00b800b400b200ae00ac00a800a600a300a1009e009c0099009700940092008f008d008a0088008500830080007e007b00790077007500730070006b0065005b012601250123012100360034011f002d002900270025011d0181017e017c011a001501720115011301110168010f010d000a015e015c0107010600040152015001040001) (by decide +kernel) (by decide +kernel)) (z69Ok.routeTo (v:=(q18xRight.drop 181)) (code:=0x00d300d100cd00cb00c700c500c100bf00bb00b900b500b300af00ad00a900a700a400a2009f009d009a0098009500930090008e008b0089008600840081007f007c007a0078007600740071006c0066005c0051004701240122003700350120002e002a00280026011e0183001e001d011b0016017301160114011201690110010e000b0160015d0108000800060154015101050003) (by decide +kernel) (by decide +kernel))
def z78 : Cubes := (q19xInput.drop 0)
theorem z78Ok : Solved pWide .post 80 6 z78 :=
  (q19xDone.slice (offset:=0) (m:=6) (by decide +kernel)).apply (z69Ok.routeTo (v:=(q19xLeft.drop 0)) (code:=0x00e400e200de00dc00d800d6) (by decide +kernel) (by decide +kernel)) (z69Ok.routeTo (v:=(q19xRight.drop 0)) (code:=0x00e500e300df00dd00d900d7) (by decide +kernel) (by decide +kernel))
def z79 : Cubes := z70.append 145 z71
theorem z79Ok : Solved pWide .post 80 147 z79 :=
  z70Ok.append z71Ok
def z80 : Cubes := z72.append 5 z73
theorem z80Ok : Solved pWide .post 80 25 z80 :=
  z72Ok.append z73Ok
def z81 : Cubes := z74.append 98 z75
theorem z81Ok : Solved pWide .post 80 154 z81 :=
  z74Ok.append z75Ok
def z82 : Cubes := z76.append 1 z77
theorem z82Ok : Solved pWide .post 80 76 z82 :=
  z76Ok.append z77Ok
def z83 : Cubes := z79.append 147 z80
theorem z83Ok : Solved pWide .post 80 172 z83 :=
  z79Ok.append z80Ok
def z84 : Cubes := z81.append 154 z82
theorem z84Ok : Solved pWide .post 80 230 z84 :=
  z81Ok.append z82Ok
def z85 : Cubes := z83.append 172 z84
theorem z85Ok : Solved pWide .post 80 402 z85 :=
  z83Ok.append z84Ok
def z86 : Cubes := z85.append 402 z78
theorem z86Ok : Solved pWide .post 80 408 z86 :=
  z85Ok.append z78Ok
def z87 : Cubes := (q7xInput.drop 2)
theorem z87Ok : Solved pWide .post 81 124 z87 :=
  (q7xDone.slice (a:=2) (m:=124) (by decide +kernel)).of_first
def z88 : Cubes := (q8xInput.drop 167)
theorem z88Ok : Solved pWide .post 81 9 z88 :=
  (q8xDone.slice (a:=167) (m:=9) (by decide +kernel)).of_first
def z89 : Cubes := (q11xInput.drop 20)
theorem z89Ok : Solved pWide .post 81 39 z89 :=
  (q11xDone.slice (a:=20) (m:=39) (by decide +kernel)).of_first
def z90 : Cubes := (q14xInput.drop 152)
theorem z90Ok : Solved pWide .post 81 74 z90 :=
  (q14xDone.slice (offset:=152) (m:=74) (by decide +kernel)).apply (z86Ok.routeTo (v:=(q14xLeft.drop 152)) (code:=0x010d010c010b010a010901080107010601050104010301020101010000ff00fe00fd00fc00fb00fa014400f9014300f8014200f7014100f6014000f5013f00f4013e00f3013d00f2013c00f1013b013a0139013801370024002101360135013401320130012e001a012c012a00140127000f0123015f00d20120011f015b00ce011a00c7009701140096014d0095014801110110) (by decide +kernel) (by decide +kernel)) (z86Ok.routeTo (v:=(q14xRight.drop 152)) (code:=0x0092014600910145008e008d008a00890086008500820081007e007d007a007900740073006e006d0068006700620061005c005b005600550050004f004a004900440043003e003d0038003700320031002c002b002600250022001f001e001d01330131012f001b012d012b00150129016401260160015e01220121015c015a011d015701530117014f014e014a014901130112) (by decide +kernel) (by decide +kernel))
def z91 : Cubes := (q17xInput.drop 1)
theorem z91Ok : Solved pWide .post 81 55 z91 :=
  (q17xDone.slice (offset:=1) (m:=55) (by decide +kernel)).apply (z86Ok.routeTo (v:=(q17xLeft.drop 1)) (code:=0x0196019401920190018e018c018a01880186018401820180017e017c017a01780176017401720170016e016c00ef016a00eb016800e50019016600df001800110163016200d700d60161000a0009015900cd01580005000400c401540152015101500001000000b9014b00940093) (by decide +kernel) (by decide +kernel)) (z86Ok.routeTo (v:=(q17xRight.drop 1)) (code:=0x0197019501930191018f018d018b01890187018501830181017f017d017b01790177017501730171016f016d00f0016b00ed016900e8001c016700e200de00120013016500db00da00d5000c000b015d00d100cc0007000600c600c50156015500bf0003000200ba014c00b40147) (by decide +kernel) (by decide +kernel))
def z92 : Cubes := (q19xInput.drop 6)
theorem z92Ok : Solved pWide .post 81 59 z92 :=
  (q19xDone.slice (offset:=6) (m:=59) (by decide +kernel)).apply (z86Ok.routeTo (v:=(q19xLeft.drop 6)) (code:=0x007700750071006f006b006900650063005f005d0059005700530051004d004b004700450041003f003b003900350033002f002d0029002700ee00ec00e900e600e300e0001600dc012800d8000d012400d300cf011e011b00c900c800c100c00118011500bc00bb00b600b5010e00b200b000ae00ac) (by decide +kernel) (by decide +kernel)) (z86Ok.routeTo (v:=(q19xRight.drop 6)) (code:=0x0078007600720070006c006a006600640060005e005a005800540052004e004c0048004600420040003c003a003600340030002e002a00280023002000ea00e700e400e1001700dd001000d9000e012500d400d00008011c00cb00ca00c300c20119011600be00bd00b800b7010f00b300b100af00ad) (by decide +kernel) (by decide +kernel))
def z93 : Cubes := (q20xInput.drop 0)
theorem z93Ok : Solved pWide .post 81 16 z93 :=
  (q20xDone.slice (offset:=0) (m:=16) (by decide +kernel)).apply (z86Ok.routeTo (v:=(q20xLeft.drop 0)) (code:=0x00aa00a800a600a40090008f008c008b00880087008400830080007f007c007b) (by decide +kernel) (by decide +kernel)) (z86Ok.routeTo (v:=(q20xRight.drop 0)) (code:=0x00ab00a900a700a500a300a200a100a0009f009e009d009c009b009a00990098) (by decide +kernel) (by decide +kernel))
def z94 : Cubes := z87.append 124 z88
theorem z94Ok : Solved pWide .post 81 133 z94 :=
  z87Ok.append z88Ok
def z95 : Cubes := z89.append 39 z90
theorem z95Ok : Solved pWide .post 81 113 z95 :=
  z89Ok.append z90Ok
def z96 : Cubes := z91.append 55 z92
theorem z96Ok : Solved pWide .post 81 114 z96 :=
  z91Ok.append z92Ok
def z97 : Cubes := z94.append 133 z95
theorem z97Ok : Solved pWide .post 81 246 z97 :=
  z94Ok.append z95Ok
def z98 : Cubes := z96.append 114 z93
theorem z98Ok : Solved pWide .post 81 130 z98 :=
  z96Ok.append z93Ok
def z99 : Cubes := z97.append 246 z98
theorem z99Ok : Solved pWide .post 81 376 z99 :=
  z97Ok.append z98Ok
def z100 : Cubes := (q7xInput.drop 126)
theorem z100Ok : Solved pWide .post 82 23 z100 :=
  (q7xDone.slice (a:=126) (m:=23) (by decide +kernel)).of_first
def z101 : Cubes := (q9xInput.drop 0)
theorem z101Ok : Solved pWide .post 82 3 z101 :=
  (q9xDone.slice (a:=0) (m:=3) (by decide +kernel)).of_first
def z102 : Cubes := (q11xInput.drop 59)
theorem z102Ok : Solved pWide .post 82 12 z102 :=
  (q11xDone.slice (a:=59) (m:=12) (by decide +kernel)).of_first
def z103 : Cubes := (q14xInput.drop 226)
theorem z103Ok : Solved pWide .post 82 30 z103 :=
  (q14xDone.slice (offset:=226) (m:=30) (by decide +kernel)).apply (z99Ok.routeTo (v:=(q14xLeft.drop 226)) (code:=0x00cc001f001b011600cb00160013011400c8000f000b011200c500060002010f00c101450143010a010901400104013c00fd013600840080007e007c) (by decide +kernel) (by decide +kernel)) (z99Ok.routeTo (v:=(q14xRight.drop 226)) (code:=0x01180021001d0019011700180015001201150011000d00090113000800040111011000010000010c010b01410105013d00fe013701310081007f007d) (by decide +kernel) (by decide +kernel))
def z104 : Cubes := (q15xInput.drop 0)
theorem z104Ok : Solved pWide .post 82 56 z104 :=
  (q15xDone.slice (offset:=0) (m:=56) (by decide +kernel)).apply (z99Ok.routeTo (v:=(q15xLeft.drop 0)) (code:=0x00f500f400f300f200f100f000ef00ee00ed00ec00eb00ea00e900e800e700e600e500e400e300e200e100e000df00de006a00dd00dc006300db00da005c00d900d80055005100d700d6004c004800d500d40043003f00d300d2003a003600d100d00031002d00cf00ce0028002400cd) (by decide +kernel) (by decide +kernel)) (z99Ok.routeTo (v:=(q15xRight.drop 0)) (code:=0x007b012c007a012b0079012a0078012900770128007601270075012600740125007301240072012300710122006d0121006c006601200065005f011f005e0058011e00570053004f011d004e004a0046011c00450041003d011b003c00380034011a0033002f002b0119002a00260022) (by decide +kernel) (by decide +kernel))
def z105 : Cubes := (q17xInput.drop 56)
theorem z105Ok : Solved pWide .post 82 33 z105 :=
  (q17xDone.slice (offset:=56) (m:=33) (by decide +kernel)).apply (z99Ok.routeTo (v:=(q17xLeft.drop 56)) (code:=0x0166016401620160015e015c015a01580156015401520150014e014c014a000a014800c2014600bd014200b7013e00b60139013800b30133013200af00ae012e012d) (by decide +kernel) (by decide +kernel)) (z99Ok.routeTo (v:=(q17xRight.drop 56)) (code:=0x0167016501630161015f015d015b01590157015501530151014f014d014b000e01490005014700bf014400bb013f00ba013b013a00b40135013400b100b00130012f) (by decide +kernel) (by decide +kernel))
def z106 : Cubes := (q19xInput.drop 65)
theorem z106Ok : Solved pWide .post 82 41 z106 :=
  (q19xDone.slice (offset:=65) (m:=41) (by decide +kernel)).apply (z99Ok.routeTo (v:=(q19xLeft.drop 65)) (code:=0x006e0069006700620060005b005900540050004b00470042003e003900350030002c00270023001e001a00ca00c900c700c600c400c300c000be00bc00b900b800b5010000ff00b200f900f800ad00ac0082) (by decide +kernel) (by decide +kernel)) (z99Ok.routeTo (v:=(q19xRight.drop 65)) (code:=0x006f006b006800640061005d005a00560052004d004900440040003b00370032002e002900250020001c001700140010000c00070003010e010d01080106010701030101010200fc00fb00fa00f700f60083) (by decide +kernel) (by decide +kernel))
def z107 : Cubes := (q20xInput.drop 16)
theorem z107Ok : Solved pWide .post 82 14 z107 :=
  (q20xDone.slice (offset:=16) (m:=14) (by decide +kernel)).apply (z99Ok.routeTo (v:=(q20xLeft.drop 16)) (code:=0x00aa00a800a600a200a0009c009a009600940090008e008a00880070) (by decide +kernel) (by decide +kernel)) (z99Ok.routeTo (v:=(q20xRight.drop 16)) (code:=0x00ab00a900a700a400a1009e009b009800950092008f008c00890086) (by decide +kernel) (by decide +kernel))
def z108 : Cubes := (q21xInput.drop 0)
theorem z108Ok : Solved pWide .post 82 6 z108 :=
  (q21xDone.slice (offset:=0) (m:=6) (by decide +kernel)).apply (z99Ok.routeTo (v:=(q21xLeft.drop 0)) (code:=0x00a3009d00970091008b0085) (by decide +kernel) (by decide +kernel)) (z99Ok.routeTo (v:=(q21xRight.drop 0)) (code:=0x00a5009f00990093008d0087) (by decide +kernel) (by decide +kernel))
def z109 : Cubes := (q22xInput.drop 0)
theorem z109Ok : Solved pWide .post 82 8 z109 :=
  (q22xDone.slice (offset:=0) (m:=8) (by decide +kernel)).apply (z99Ok.routeTo (v:=(q22xLeft.drop 0)) (code:=0x0176017401720170016e016c016a0168) (by decide +kernel) (by decide +kernel)) (z99Ok.routeTo (v:=(q22xRight.drop 0)) (code:=0x0177017501730171016f016d016b0169) (by decide +kernel) (by decide +kernel))
def z110 : Cubes := z100.append 23 z101
theorem z110Ok : Solved pWide .post 82 26 z110 :=
  z100Ok.append z101Ok
def z111 : Cubes := z102.append 12 z103
theorem z111Ok : Solved pWide .post 82 42 z111 :=
  z102Ok.append z103Ok
def z112 : Cubes := z104.append 56 z105
theorem z112Ok : Solved pWide .post 82 89 z112 :=
  z104Ok.append z105Ok
def z113 : Cubes := z106.append 41 z107
theorem z113Ok : Solved pWide .post 82 55 z113 :=
  z106Ok.append z107Ok
def z114 : Cubes := z108.append 6 z109
theorem z114Ok : Solved pWide .post 82 14 z114 :=
  z108Ok.append z109Ok
def z115 : Cubes := z110.append 26 z111
theorem z115Ok : Solved pWide .post 82 68 z115 :=
  z110Ok.append z111Ok
def z116 : Cubes := z112.append 89 z113
theorem z116Ok : Solved pWide .post 82 144 z116 :=
  z112Ok.append z113Ok
def z117 : Cubes := z115.append 68 z116
theorem z117Ok : Solved pWide .post 82 212 z117 :=
  z115Ok.append z116Ok
def z118 : Cubes := z117.append 212 z114
theorem z118Ok : Solved pWide .post 82 226 z118 :=
  z117Ok.append z114Ok
def z119 : Cubes := (q9xInput.drop 3)
theorem z119Ok : Solved pWide .post 83 2 z119 :=
  (q9xDone.slice (a:=3) (m:=2) (by decide +kernel)).of_first
def z120 : Cubes := (q11xInput.drop 71)
theorem z120Ok : Solved pWide .post 83 9 z120 :=
  (q11xDone.slice (a:=71) (m:=9) (by decide +kernel)).of_first
def z121 : Cubes := (q15xInput.drop 56)
theorem z121Ok : Solved pWide .post 83 48 z121 :=
  (q15xDone.slice (offset:=56) (m:=48) (by decide +kernel)).apply (z118Ok.routeTo (v:=(q15xLeft.drop 56)) (code:=0x00730071006f006d006b006a00690068006700660065006400620061005f005e005c005b00580057005400530050004f004c004b00480047004400430040003f003c003b00380037003400330030002f0085002d0082002b007f007e007c0017) (by decide +kernel) (by decide +kernel)) (z118Ok.routeTo (v:=(q15xRight.drop 56)) (code:=0x00160015001400130012009c0011009b0010009a000e0099000c0098000a0097000800960007009500060094000500930004009200030091000200900001008f0000008e008d008c008b008a00890088008700860084008300810080007d0018) (by decide +kernel) (by decide +kernel))
def z122 : Cubes := (q17xInput.drop 89)
theorem z122Ok : Solved pWide .post 83 38 z122 :=
  (q17xDone.slice (offset:=89) (m:=38) (by decide +kernel)).apply (z118Ok.routeTo (v:=(q17xLeft.drop 89)) (code:=0x000d00c3000b00c1000900bf005900bd005500bb005100b9004d00b7004900b5004500b3004100b1003d00af003900ad003500ab003100a900a700a600a400a300a100a00019009d00280026) (by decide +kernel) (by decide +kernel)) (z118Ok.routeTo (v:=(q17xRight.drop 89)) (code:=0x006300c4006000c2005d00c0005a00be005600bc005200ba004e00b8004a00b6004600b4004200b2003e00b0003a00ae003600ac003200aa002e00a8002c00a5002a00a2009f009e00290027) (by decide +kernel) (by decide +kernel))
def z123 : Cubes := (q21xInput.drop 6)
theorem z123Ok : Solved pWide .post 83 12 z123 :=
  (q21xDone.slice (offset:=6) (m:=12) (by decide +kernel)).apply (z118Ok.routeTo (v:=(q21xLeft.drop 6)) (code:=0x007b007a00790078007700760075007400720070006e006c) (by decide +kernel) (by decide +kernel)) (z118Ok.routeTo (v:=(q21xRight.drop 6)) (code:=0x002500e1002400e0002300df002100de00dd00dc00db00da) (by decide +kernel) (by decide +kernel))
def z124 : Cubes := (q22xInput.drop 8)
theorem z124Ok : Solved pWide .post 83 15 z124 :=
  (q22xDone.slice (offset:=8) (m:=15) (by decide +kernel)).apply (z118Ok.routeTo (v:=(q22xLeft.drop 8)) (code:=0x00220020001f001e00cf001d00cd001c00cb001b00c9001a00c7000f00c5) (by decide +kernel) (by decide +kernel)) (z118Ok.routeTo (v:=(q22xRight.drop 8)) (code:=0x00d300d200d100d900d000d800ce00d700cc00d600ca00d500c800d400c6) (by decide +kernel) (by decide +kernel))
def z125 : Cubes := z119.append 2 z120
theorem z125Ok : Solved pWide .post 83 11 z125 :=
  z119Ok.append z120Ok
def z126 : Cubes := z121.append 48 z122
theorem z126Ok : Solved pWide .post 83 86 z126 :=
  z121Ok.append z122Ok
def z127 : Cubes := z123.append 12 z124
theorem z127Ok : Solved pWide .post 83 27 z127 :=
  z123Ok.append z124Ok
def z128 : Cubes := z125.append 11 z126
theorem z128Ok : Solved pWide .post 83 97 z128 :=
  z125Ok.append z126Ok
def z129 : Cubes := z128.append 97 z127
theorem z129Ok : Solved pWide .post 83 124 z129 :=
  z128Ok.append z127Ok
def z130 : Cubes := (q15xInput.drop 104)
theorem z130Ok : Solved pWide .post 84 37 z130 :=
  (q15xDone.slice (offset:=104) (m:=37) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q15xLeft.drop 104)) (code:=0x002e002d002c002b002a0029002800270026002500240023002200210020001f001e001d001c001b001a0019001800170016001500140013001200110010000f000e000d003c000c003b) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q15xRight.drop 104)) (code:=0x0060005f005e005d005c005b005a0059005800570056005500540053005200510050004f004e004d004c004b004a0049004800470046004500440043004200410040003f003e003d0001) (by decide +kernel) (by decide +kernel))
def z131 : Cubes := (q17xInput.drop 127)
theorem z131Ok : Solved pWide .post 84 1 z131 :=
  (q17xDone.slice (offset:=127) (m:=1) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q17xLeft.drop 127)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q17xRight.drop 127)) (code:=0x000b) (by decide +kernel) (by decide +kernel))
def z132 : Cubes := (q21xInput.drop 18)
theorem z132Ok : Solved pWide .post 84 24 z132 :=
  (q21xDone.slice (offset:=18) (m:=24) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q21xLeft.drop 18)) (code:=0x006c006b006a00690068006700660065003a00640039006300380062003700610036003500340033003200310030002f) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q21xRight.drop 18)) (code:=0x000a000900080007000600050004007b0003007a00020079007800770076007500740073007200710070006f006e006d) (by decide +kernel) (by decide +kernel))
def z133 : Cubes := z130.append 37 z131
theorem z133Ok : Solved pWide .post 84 38 z133 :=
  z130Ok.append z131Ok
def z134 : Cubes := z133.append 38 z132
theorem z134Ok : Solved pWide .post 84 62 z134 :=
  z133Ok.append z132Ok
def z135 : Cubes := (q9xInput.drop 5)
theorem z135Ok : Solved pWide .post 85 1 z135 :=
  (q9xDone.slice (a:=5) (m:=1) (by decide +kernel)).of_first
def z136 : Cubes := (q19xInput.drop 106)
theorem z136Ok : Solved pWide .post 85 19 z136 :=
  (q19xDone.slice (offset:=106) (m:=19) (by decide +kernel)).apply (z134Ok.routeTo (v:=(q19xLeft.drop 106)) (code:=0x00230021001f001d001b00190017001500130011000f000d000b000900070005000300010000) (by decide +kernel) (by decide +kernel)) (z134Ok.routeTo (v:=(q19xRight.drop 106)) (code:=0x002400220020001e001c001a00180016001400120010000e000c000a00080006000400020025) (by decide +kernel) (by decide +kernel))
def z137 : Cubes := (q20xInput.drop 30)
theorem z137Ok : Solved pWide .post 85 12 z137 :=
  (q20xDone.slice (offset:=30) (m:=12) (by decide +kernel)).apply (z134Ok.routeTo (v:=(q20xLeft.drop 30)) (code:=0x003c003a00380036003400320030002e002c002a00280026) (by decide +kernel) (by decide +kernel)) (z134Ok.routeTo (v:=(q20xRight.drop 30)) (code:=0x003d003b00390037003500330031002f002d002b00290027) (by decide +kernel) (by decide +kernel))
def z138 : Cubes := z135.append 1 z136
theorem z138Ok : Solved pWide .post 85 20 z138 :=
  z135Ok.append z136Ok
def z139 : Cubes := z138.append 20 z137
theorem z139Ok : Solved pWide .post 85 32 z139 :=
  z138Ok.append z137Ok
def z140 : Cubes := (q17xInput.drop 128)
theorem z140Ok : Solved pWide .post 86 10 z140 :=
  (q17xDone.slice (offset:=128) (m:=10) (by decide +kernel)).apply (z139Ok.routeTo (v:=(q17xLeft.drop 128)) (code:=0x00120010000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z139Ok.routeTo (v:=(q17xRight.drop 128)) (code:=0x00130011000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z141 : Cubes := (q22xInput.drop 23)
theorem z141Ok : Solved pWide .post 86 6 z141 :=
  (q22xDone.slice (offset:=23) (m:=6) (by decide +kernel)).apply (z139Ok.routeTo (v:=(q22xLeft.drop 23)) (code:=0x001e001c001a001800160014) (by decide +kernel) (by decide +kernel)) (z139Ok.routeTo (v:=(q22xRight.drop 23)) (code:=0x001f001d001b001900170015) (by decide +kernel) (by decide +kernel))
def z142 : Cubes := z140.append 10 z141
theorem z142Ok : Solved pWide .post 86 16 z142 :=
  z140Ok.append z141Ok
def z143 : Cubes := (q17xInput.drop 138)
theorem z143Ok : Solved pWide .post 87 5 z143 :=
  (q17xDone.slice (offset:=138) (m:=5) (by decide +kernel)).apply (z142Ok.routeTo (v:=(q17xLeft.drop 138)) (code:=0x00080006000400020000) (by decide +kernel) (by decide +kernel)) (z142Ok.routeTo (v:=(q17xRight.drop 138)) (code:=0x00090007000500030001) (by decide +kernel) (by decide +kernel))
def z144 : Cubes := (q22xInput.drop 29)
theorem z144Ok : Solved pWide .post 87 3 z144 :=
  (q22xDone.slice (offset:=29) (m:=3) (by decide +kernel)).apply (z142Ok.routeTo (v:=(q22xLeft.drop 29)) (code:=0x000e000c000a) (by decide +kernel) (by decide +kernel)) (z142Ok.routeTo (v:=(q22xRight.drop 29)) (code:=0x000f000d000b) (by decide +kernel) (by decide +kernel))
def z145 : Cubes := z143.append 5 z144
theorem z145Ok : Solved pWide .post 87 8 z145 :=
  z143Ok.append z144Ok
def z146 : Cubes := (q17xInput.drop 143)
theorem z146Ok : Solved pWide .post 88 2 z146 :=
  (q17xDone.slice (offset:=143) (m:=2) (by decide +kernel)).apply (z145Ok.routeTo (v:=(q17xLeft.drop 143)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z145Ok.routeTo (v:=(q17xRight.drop 143)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z147 : Cubes := (q22xInput.drop 32)
theorem z147Ok : Solved pWide .post 88 2 z147 :=
  (q22xDone.slice (offset:=32) (m:=2) (by decide +kernel)).apply (z145Ok.routeTo (v:=(q22xLeft.drop 32)) (code:=0x00060004) (by decide +kernel) (by decide +kernel)) (z145Ok.routeTo (v:=(q22xRight.drop 32)) (code:=0x00070005) (by decide +kernel) (by decide +kernel))
def z148 : Cubes := z146.append 2 z147
theorem z148Ok : Solved pWide .post 88 4 z148 :=
  z146Ok.append z147Ok
def z149 : Cubes := (q17xInput.drop 145)
theorem z149Ok : Solved pWide .post 89 1 z149 :=
  (q17xDone.slice (offset:=145) (m:=1) (by decide +kernel)).apply (z148Ok.routeTo (v:=(q17xLeft.drop 145)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z148Ok.routeTo (v:=(q17xRight.drop 145)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z150 : Cubes := (q22xInput.drop 34)
theorem z150Ok : Solved pWide .post 89 1 z150 :=
  (q22xDone.slice (offset:=34) (m:=1) (by decide +kernel)).apply (z148Ok.routeTo (v:=(q22xLeft.drop 34)) (code:=0x0002) (by decide +kernel) (by decide +kernel)) (z148Ok.routeTo (v:=(q22xRight.drop 34)) (code:=0x0003) (by decide +kernel) (by decide +kernel))
def z151 : Cubes := z149.append 1 z150
theorem z151Ok : Solved pWide .post 89 2 z151 :=
  z149Ok.append z150Ok
def z152 : Cubes := (q22xInput.drop 35)
theorem z152Ok : Solved pWide .post 90 1 z152 :=
  (q22xDone.slice (offset:=35) (m:=1) (by decide +kernel)).apply (z151Ok.routeTo (v:=(q22xLeft.drop 35)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z151Ok.routeTo (v:=(q22xRight.drop 35)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
theorem complete : search make pWide .post (start pWide .post) 90 = none :=
  z152Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenWidePost
