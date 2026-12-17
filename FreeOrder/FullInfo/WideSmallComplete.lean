import FreeOrder.FullInfo.WideSmall.B0001
import FreeOrder.FullInfo.WideSmall.B0002
import FreeOrder.FullInfo.WideSmall.B0003
import FreeOrder.FullInfo.WideSmall.B0004
import FreeOrder.FullInfo.WideSmall.B0005
import FreeOrder.FullInfo.WideSmall.B0006
import FreeOrder.FullInfo.WideSmall.B0007
import FreeOrder.FullInfo.WideSmall.B0008
import FreeOrder.FullInfo.WideSmall.B0009
import FreeOrder.FullInfo.WideSmall.B0010
import FreeOrder.FullInfo.WideSmall.B0011
import FreeOrder.FullInfo.WideSmall.B0012
import FreeOrder.FullInfo.WideSmall.B0013
import FreeOrder.FullInfo.WideSmall.B0014
import FreeOrder.FullInfo.WideSmall.B0015
import FreeOrder.FullInfo.WideSmall.B0016
import FreeOrder.FullInfo.WideSmall.B0017
import FreeOrder.FullInfo.WideSmall.B0018
import FreeOrder.FullInfo.WideSmall.B0019
import FreeOrder.FullInfo.WideSmall.B0020
import FreeOrder.FullInfo.WideSmall.B0021
import FreeOrder.FullInfo.WideSmall.B0022
import FreeOrder.FullInfo.WideSmall.B0023
import FreeOrder.FullInfo.WideSmall.B0024
import FreeOrder.FullInfo.WideSmall.B0025
import FreeOrder.FullInfo.WideSmall.B0026
import FreeOrder.FullInfo.WidePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenWideSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q1xInput.drop 0)
theorem z1Ok : Solved pWide .small 71 6 z1 :=
  (q1xDone.slice (a:=0) (m:=6) (by decide +kernel)).of_first
def z2 : Cubes := (q1xInput.drop 6)
theorem z2Ok : Solved pWide .small 72 26 z2 :=
  (q1xDone.slice (a:=6) (m:=26) (by decide +kernel)).of_first
def z3 : Cubes := (q14xInput.drop 0)
theorem z3Ok : Solved pWide .small 72 3 z3 :=
  (q14xDone.slice (a:=0) (m:=3) (by decide +kernel)).of_first
def z4 : Cubes := (q23xInput.drop 0)
theorem z4Ok : Solved pWide .small 72 3 z4 :=
  (q23xDone.slice (offset:=0) (m:=3) (by decide +kernel)).apply (z1Ok.routeTo (v:=(q23xLeft.drop 0)) (code:=0x000200010000) (by decide +kernel) (by decide +kernel)) (z1Ok.routeTo (v:=(q23xRight.drop 0)) (code:=0x000500040003) (by decide +kernel) (by decide +kernel))
def z5 : Cubes := z2.append 26 z3
theorem z5Ok : Solved pWide .small 72 29 z5 :=
  z2Ok.append z3Ok
def z6 : Cubes := z5.append 29 z4
theorem z6Ok : Solved pWide .small 72 32 z6 :=
  z5Ok.append z4Ok
def z7 : Cubes := (q1xInput.drop 32)
theorem z7Ok : Solved pWide .small 73 132 z7 :=
  (q1xDone.slice (a:=32) (m:=132) (by decide +kernel)).of_first
def z8 : Cubes := (q17xInput.drop 0)
theorem z8Ok : Solved pWide .small 73 6 z8 :=
  (q17xDone.slice (offset:=0) (m:=6) (by decide +kernel)).apply (z6Ok.routeTo (v:=(q17xLeft.drop 0)) (code:=0x0018001600140012000f000d) (by decide +kernel) (by decide +kernel)) (z6Ok.routeTo (v:=(q17xRight.drop 0)) (code:=0x00190017001500130010000e) (by decide +kernel) (by decide +kernel))
def z9 : Cubes := (q20xInput.drop 0)
theorem z9Ok : Solved pWide .small 73 10 z9 :=
  (q20xDone.slice (offset:=0) (m:=10) (by decide +kernel)).apply (z6Ok.routeTo (v:=(q20xLeft.drop 0)) (code:=0x0011000b001a001f0008001d0006000400020000) (by decide +kernel) (by decide +kernel)) (z6Ok.routeTo (v:=(q20xRight.drop 0)) (code:=0x001c000c001b000a0009001e0007000500030001) (by decide +kernel) (by decide +kernel))
def z10 : Cubes := z7.append 132 z8
theorem z10Ok : Solved pWide .small 73 138 z10 :=
  z7Ok.append z8Ok
def z11 : Cubes := z10.append 138 z9
theorem z11Ok : Solved pWide .small 73 148 z11 :=
  z10Ok.append z9Ok
def z12 : Cubes := (q1xInput.drop 164)
theorem z12Ok : Solved pWide .small 74 12 z12 :=
  (q1xDone.slice (a:=164) (m:=12) (by decide +kernel)).of_first
def z13 : Cubes := q2xInput
theorem z13Ok : Solved pWide .small 74 176 z13 :=
  q2xDone.of_first
def z14 : Cubes := (q3xInput.drop 0)
theorem z14Ok : Solved pWide .small 74 88 z14 :=
  (q3xDone.slice (a:=0) (m:=88) (by decide +kernel)).of_first
def z15 : Cubes := (q12xInput.drop 0)
theorem z15Ok : Solved pWide .small 74 2 z15 :=
  (q12xDone.slice (a:=0) (m:=2) (by decide +kernel)).of_first
def z16 : Cubes := (q14xInput.drop 3)
theorem z16Ok : Solved pWide .small 74 4 z16 :=
  (q14xDone.slice (a:=3) (m:=4) (by decide +kernel)).of_first
def z17 : Cubes := (q15xInput.drop 0)
theorem z17Ok : Solved pWide .small 74 4 z17 :=
  (q15xDone.slice (a:=0) (m:=4) (by decide +kernel)).of_first
def z18 : Cubes := (q17xInput.drop 6)
theorem z18Ok : Solved pWide .small 74 36 z18 :=
  (q17xDone.slice (offset:=6) (m:=36) (by decide +kernel)).apply (z11Ok.routeTo (v:=(q17xLeft.drop 6)) (code:=0x008200710061005f00560054004e004d004300420093003f003e003100300027002500230021001f001d0091001b008f0019008d0017008b0015001400120010000e000800060000) (by decide +kernel) (by decide +kernel)) (z11Ok.routeTo (v:=(q17xRight.drop 6)) (code:=0x0083007800620060005700550066006500640063005a0059005800510050004f0026002400220020001e0092001c0090001a008e0018008c0016008a00130011000f000900070001) (by decide +kernel) (by decide +kernel))
def z19 : Cubes := (q20xInput.drop 10)
theorem z19Ok : Solved pWide .small 74 13 z19 :=
  (q20xDone.slice (offset:=10) (m:=13) (by decide +kernel)).apply (z11Ok.routeTo (v:=(q20xLeft.drop 10)) (code:=0x007e007a0074003c003a00380036002e002c000c000a00040002) (by decide +kernel) (by decide +kernel)) (z11Ok.routeTo (v:=(q20xRight.drop 10)) (code:=0x007f007b0075003d003b00390037002f002d000d000b00050003) (by decide +kernel) (by decide +kernel))
def z20 : Cubes := (q23xInput.drop 3)
theorem z20Ok : Solved pWide .small 74 8 z20 :=
  (q23xDone.slice (offset:=3) (m:=8) (by decide +kernel)).apply (z11Ok.routeTo (v:=(q23xLeft.drop 3)) (code:=0x008900880079008700730072006f0067) (by decide +kernel) (by decide +kernel)) (z11Ok.routeTo (v:=(q23xRight.drop 3)) (code:=0x00810080007d007c007700760070006e) (by decide +kernel) (by decide +kernel))
def z21 : Cubes := (q25xInput.drop 0)
theorem z21Ok : Solved pWide .small 74 17 z21 :=
  (q25xDone.slice (offset:=0) (m:=17) (by decide +kernel)).apply (z11Ok.routeTo (v:=(q25xLeft.drop 0)) (code:=0x006c006a0068005d005b0052004b00490047004500440040003500340032002a0028) (by decide +kernel) (by decide +kernel)) (z11Ok.routeTo (v:=(q25xRight.drop 0)) (code:=0x006d006b0069005e005c0053004c004a0048004600860041008500840033002b0029) (by decide +kernel) (by decide +kernel))
def z22 : Cubes := z12.append 12 z13
theorem z22Ok : Solved pWide .small 74 188 z22 :=
  z12Ok.append z13Ok
def z23 : Cubes := z14.append 88 z15
theorem z23Ok : Solved pWide .small 74 90 z23 :=
  z14Ok.append z15Ok
def z24 : Cubes := z16.append 4 z17
theorem z24Ok : Solved pWide .small 74 8 z24 :=
  z16Ok.append z17Ok
def z25 : Cubes := z18.append 36 z19
theorem z25Ok : Solved pWide .small 74 49 z25 :=
  z18Ok.append z19Ok
def z26 : Cubes := z20.append 8 z21
theorem z26Ok : Solved pWide .small 74 25 z26 :=
  z20Ok.append z21Ok
def z27 : Cubes := z22.append 188 z23
theorem z27Ok : Solved pWide .small 74 278 z27 :=
  z22Ok.append z23Ok
def z28 : Cubes := z24.append 8 z25
theorem z28Ok : Solved pWide .small 74 57 z28 :=
  z24Ok.append z25Ok
def z29 : Cubes := z27.append 278 z28
theorem z29Ok : Solved pWide .small 74 335 z29 :=
  z27Ok.append z28Ok
def z30 : Cubes := z29.append 335 z26
theorem z30Ok : Solved pWide .small 74 360 z30 :=
  z29Ok.append z26Ok
def z31 : Cubes := (q3xInput.drop 88)
theorem z31Ok : Solved pWide .small 75 88 z31 :=
  (q3xDone.slice (a:=88) (m:=88) (by decide +kernel)).of_first
def z32 : Cubes := q4xInput
theorem z32Ok : Solved pWide .small 75 176 z32 :=
  q4xDone.of_first
def z33 : Cubes := q5xInput
theorem z33Ok : Solved pWide .small 75 176 z33 :=
  q5xDone.of_first
def z34 : Cubes := q6xInput
theorem z34Ok : Solved pWide .small 75 176 z34 :=
  q6xDone.of_first
def z35 : Cubes := (q7xInput.drop 0)
theorem z35Ok : Solved pWide .small 75 25 z35 :=
  (q7xDone.slice (a:=0) (m:=25) (by decide +kernel)).of_first
def z36 : Cubes := (q11xInput.drop 0)
theorem z36Ok : Solved pWide .small 75 3 z36 :=
  (q11xDone.slice (a:=0) (m:=3) (by decide +kernel)).of_first
def z37 : Cubes := (q12xInput.drop 2)
theorem z37Ok : Solved pWide .small 75 11 z37 :=
  (q12xDone.slice (a:=2) (m:=11) (by decide +kernel)).of_first
def z38 : Cubes := (q14xInput.drop 7)
theorem z38Ok : Solved pWide .small 75 11 z38 :=
  (q14xDone.slice (a:=7) (m:=11) (by decide +kernel)).of_first
def z39 : Cubes := (q15xInput.drop 4)
theorem z39Ok : Solved pWide .small 75 2 z39 :=
  (q15xDone.slice (a:=4) (m:=2) (by decide +kernel)).of_first
def z40 : Cubes := (q17xInput.drop 42)
theorem z40Ok : Solved pWide .small 75 47 z40 :=
  (q17xDone.slice (offset:=42) (m:=47) (by decide +kernel)).apply (z30Ok.routeTo (v:=(q17xLeft.drop 42)) (code:=0x00f800f600e3006f006b00690119005e005c00580054014a01480146004c00490047004500420040003d003b00380034002f002d011801170029002500230021001d001b0116001600150012001100090007000400030002000100000114) (by decide +kernel) (by decide +kernel)) (z30Ok.routeTo (v:=(q17xRight.drop 42)) (code:=0x00f900f700e40070006c006a0062005f005d00590055014b01490147004d004a0048004600430041003e003c003900350030002e002c002b002a002600240022001e001c00180145014401430142000a0008001a0019000b000600050115) (by decide +kernel) (by decide +kernel))
def z41 : Cubes := (q20xInput.drop 23)
theorem z41Ok : Solved pWide .small 75 60 z41 :=
  (q20xDone.slice (offset:=23) (m:=60) (by decide +kernel)).apply (z30Ok.routeTo (v:=(q20xLeft.drop 23)) (code:=0x0111010f010b010701030102015500fa00f300f000ee00ec015300e500db00d900d700d500d300d100cf00cc00ca00c800c6015100c400c300c100bf00bd00bb00b800b000ae00aa00a600a1009f009600920167008c008a00880080007f013e0163007b007900670160015e006500630051015b004f0159) (by decide +kernel) (by decide +kernel)) (z30Ok.routeTo (v:=(q20xRight.drop 23)) (code:=0x01120110010c010801040105015600fb00f400f100ef00ed015400e600dc00da00d800d600d400d200d000cd00cb00c900c7015200c5014000c200c000be00bc00b900b100af00ab00a700a200a0009700950091008d008b008900870086013f0164007c007a00680161015f006600640061015d0050015a) (by decide +kernel) (by decide +kernel))
def z42 : Cubes := (q23xInput.drop 11)
theorem z42Ok : Solved pWide .small 75 36 z42 :=
  (q23xDone.slice (offset:=11) (m:=36) (by decide +kernel)).apply (z30Ok.routeTo (v:=(q23xLeft.drop 11)) (code:=0x010d010a011a01410109010100fd014e00fc00f2014d00e7014c00b700a900a8009e009d009a009801660165013d013c0162007e007d00730133015801570132004b003f01230122) (by decide +kernel) (by decide +kernel)) (z30Ok.routeTo (v:=(q23xRight.drop 11)) (code:=0x0113011d011c010e011b0106010000ff00fe00f500eb00ea00ce00ba00ad00ac00a500a400a30099009400930085008400830082008100780138015c0057005b005a0044012e012d) (by decide +kernel) (by decide +kernel))
def z43 : Cubes := (q25xInput.drop 17)
theorem z43Ok : Solved pWide .small 75 37 z43 :=
  (q25xDone.slice (offset:=17) (m:=37) (by decide +kernel)).apply (z30Ok.routeTo (v:=(q25xLeft.drop 17)) (code:=0x00e800e100df00dd00b600b400b2009b0090008e007600740071006e006d0060005600530052004e003a003600330032012b01290127012500310027001f0017001400130010000e000c) (by decide +kernel) (by decide +kernel)) (z30Ok.routeTo (v:=(q25xRight.drop 17)) (code:=0x00e900e200e000de015000b500b3009c014f008f007700750072013b013a01390137013601350134013100370130012f012c012a0128012601240028002001210120011f011e000f000d) (by decide +kernel) (by decide +kernel))
def z44 : Cubes := z31.append 88 z32
theorem z44Ok : Solved pWide .small 75 264 z44 :=
  z31Ok.append z32Ok
def z45 : Cubes := z33.append 176 z34
theorem z45Ok : Solved pWide .small 75 352 z45 :=
  z33Ok.append z34Ok
def z46 : Cubes := z35.append 25 z36
theorem z46Ok : Solved pWide .small 75 28 z46 :=
  z35Ok.append z36Ok
def z47 : Cubes := z37.append 11 z38
theorem z47Ok : Solved pWide .small 75 22 z47 :=
  z37Ok.append z38Ok
def z48 : Cubes := z39.append 2 z40
theorem z48Ok : Solved pWide .small 75 49 z48 :=
  z39Ok.append z40Ok
def z49 : Cubes := z41.append 60 z42
theorem z49Ok : Solved pWide .small 75 96 z49 :=
  z41Ok.append z42Ok
def z50 : Cubes := z44.append 264 z45
theorem z50Ok : Solved pWide .small 75 616 z50 :=
  z44Ok.append z45Ok
def z51 : Cubes := z46.append 28 z47
theorem z51Ok : Solved pWide .small 75 50 z51 :=
  z46Ok.append z47Ok
def z52 : Cubes := z48.append 49 z49
theorem z52Ok : Solved pWide .small 75 145 z52 :=
  z48Ok.append z49Ok
def z53 : Cubes := z50.append 616 z51
theorem z53Ok : Solved pWide .small 75 666 z53 :=
  z50Ok.append z51Ok
def z54 : Cubes := z52.append 145 z43
theorem z54Ok : Solved pWide .small 75 182 z54 :=
  z52Ok.append z43Ok
def z55 : Cubes := z53.append 666 z54
theorem z55Ok : Solved pWide .small 75 848 z55 :=
  z53Ok.append z54Ok
def z56 : Cubes := (q7xInput.drop 25)
theorem z56Ok : Solved pWide .small 76 151 z56 :=
  (q7xDone.slice (a:=25) (m:=151) (by decide +kernel)).of_first
def z57 : Cubes := q8xInput
theorem z57Ok : Solved pWide .small 76 176 z57 :=
  q8xDone.of_first
def z58 : Cubes := (q9xInput.drop 0)
theorem z58Ok : Solved pWide .small 76 92 z58 :=
  (q9xDone.slice (a:=0) (m:=92) (by decide +kernel)).of_first
def z59 : Cubes := (q11xInput.drop 3)
theorem z59Ok : Solved pWide .small 76 14 z59 :=
  (q11xDone.slice (a:=3) (m:=14) (by decide +kernel)).of_first
def z60 : Cubes := (q12xInput.drop 13)
theorem z60Ok : Solved pWide .small 76 12 z60 :=
  (q12xDone.slice (a:=13) (m:=12) (by decide +kernel)).of_first
def z61 : Cubes := (q14xInput.drop 18)
theorem z61Ok : Solved pWide .small 76 4 z61 :=
  (q14xDone.slice (a:=18) (m:=4) (by decide +kernel)).of_first
def z62 : Cubes := (q15xInput.drop 6)
theorem z62Ok : Solved pWide .small 76 4 z62 :=
  (q15xDone.slice (a:=6) (m:=4) (by decide +kernel)).of_first
def z63 : Cubes := (q16xInput.drop 0)
theorem z63Ok : Solved pWide .small 76 1 z63 :=
  (q16xDone.slice (a:=0) (m:=1) (by decide +kernel)).of_first
def z64 : Cubes := (q17xInput.drop 89)
theorem z64Ok : Solved pWide .small 76 167 z64 :=
  (q17xDone.slice (offset:=89) (m:=167) (by decide +kernel)).apply (z55Ok.routeTo (v:=(q17xLeft.drop 89)) (code:=0x0249024802440243024202410240023f023e02380236023402320230022e022d022a0228022602240222021d021b0219021702150213020d020b020902050203020101ff030601fc01fa01c301c201c101c001bb01ba01b801b701b002fe01af01ae01ad01ac01ab01a501a401a301a202fb01a101a0019f019e019d019c019b034d0190018a01860297017f017d017b017901770175016b016901660296016401620160015e015c015a015801560153012601250121011f0295011a0119011801170116011501140110010f010e010b0294010a0109010801070106010501040101010000fe00fb00f3028800ed00eb00e200e000de00dc00d600d400d200cd00ca00c800c600c400c000bd00bb00b700b500b100a7007a007302dc0072006f006e006d02d902d8006a02d2004602cf003e003902cd0036000d000a00090008000700060005029b029a00010000) (by decide +kernel) (by decide +kernel)) (z55Ok.routeTo (v:=(q17xRight.drop 89)) (code:=0x025c025b025802570256025502540253025202390237023502330231022f0299022b0229022702250223021e021c021a021802160214020e020c020a020602040202020001fe01fd01fb01f001ef030301ee01ea01e901e701e601e0030201df01de01dd01dc01db01d401d301d201d101d001cf01ce01cd01cc01cb01ca01c8034e0191018b0187018002f7017e017c017a01780176016c016a0167016502f201630161015f015d015b015901570154014b028d01480146014202e901410140013f013e013d013c0138013701360135013402e70133013201310130012f012e012b012a0129012800f4028900ee00ec00e300e100df00dd00d700d500d300ce00cb00c900c700c500c100be00bc00b800b600b200a8009d009a0099009700940093009202de008e008c02d3004702d0003f003a02ce0037000e00150014001300120011032b00030002000c000b) (by decide +kernel) (by decide +kernel))
def z65 : Cubes := (q18xInput.drop 0)
theorem z65Ok : Solved pWide .small 76 15 z65 :=
  (q18xDone.slice (offset:=0) (m:=15) (by decide +kernel)).apply (z55Ok.routeTo (v:=(q18xLeft.drop 0)) (code:=0x027f02780277027602750271026f026b02510250024f024e024d024b024a) (by decide +kernel) (by decide +kernel)) (z55Ok.routeTo (v:=(q18xRight.drop 0)) (code:=0x0280027e027d027c027b02720270026c02640263026202610260025e025d) (by decide +kernel) (by decide +kernel))
def z66 : Cubes := (q20xInput.drop 83)
theorem z66Ok : Solved pWide .small 76 88 z66 :=
  (q20xDone.slice (offset:=83) (m:=88) (by decide +kernel)).apply (z55Ok.routeTo (v:=(q20xLeft.drop 83)) (code:=0x023a0211020f02c901aa01940192017401730170016d013b0139012c034b0349011301110102031b00fc00f900f700f500db00da00d800c2031900af00ad00ab00a90317009b00900315008a0089034600870085007f00790078007600740070006b03130311006900670065005e005c004f004a034302c7034102c5004402910040033f02c0033d02be0033030c002f02b6033b033700200335001e001802b102af033202a8033002a6032e0285029c) (by decide +kernel) (by decide +kernel)) (z55Ok.routeTo (v:=(q20xRight.drop 83)) (code:=0x023b0212021002ca01b302c80193018201810171016e0143013a012d031d034a011c01120103031c00fd00fa00f800f600e600e500d900c3031a00b000ae00ac00aa00a0009c00910316008b008f0347008800860080007e007d007700750071006c03140312031000680066005f005d0059004b00490048034202c6029302920041003d02c4033e02bf0034030d0030002602b502b4033a0336001f0290001702b002ae028f02ad02a7032f02860284) (by decide +kernel) (by decide +kernel))
def z67 : Cubes := (q23xInput.drop 47)
theorem z67Ok : Solved pWide .small 76 83 z67 :=
  (q23xDone.slice (offset:=47) (m:=83) (by decide +kernel)).apply (z55Ok.routeTo (v:=(q23xLeft.drop 47)) (code:=0x026a0269025a02470220021f01f901f8030401e801e501e401e301b901b601b501b4034f02f80189018801850184018302f002ef015502ee01470145014402e602e40120011e011d011b02e300ff00ea00e900e800e700e402e102e000ba00b900b4034800a102dd008d02d702d6005b005a02d5034500500344004d004c02cc02cb033c02bd02bc02bb02ba02b902b802b70334033302a502a4032d032c02a302a2029e029d) (by decide +kernel) (by decide +kernel)) (z55Ok.routeTo (v:=(q23xRight.drop 47)) (code:=0x026e026d025f024c0221022c02080207030501ed01eb029801ec01bf01bd01bc01be02fc018f034c018c028e018e018d02f402f3016802f10149028c014a02e801240122028b0123028a010d010c00f000ef00f200f1028702e200d100d000cf00cc00bf00a602df009802db02da00630061006400620060005300520051004502d1034002c302c202c10038002e002d00280339033802ac02ab0331001602aa02a902a102a0) (by decide +kernel) (by decide +kernel))
def z68 : Cubes := (q25xInput.drop 54)
theorem z68Ok : Solved pWide .small 76 71 z68 :=
  (q25xDone.slice (offset:=54) (m:=71) (by decide +kernel)).apply (z55Ok.routeTo (v:=(q25xLeft.drop 54)) (code:=0x0279027302830282026502810245023c01f701f501f401f301f201f101e101da01d801d701d501c901c6032202ff01c401b101a801a701a60199031f02f9019701950172016f015201510150014e014d014c012700b300a400a2009e009500830081007b005700550054004e0042003b003500320031002b00290027002400230021001d001c001b0019000f0004) (by decide +kernel) (by decide +kernel)) (z55Ok.routeTo (v:=(q25xRight.drop 54)) (code:=0x027a027402680267026602590246023d032a01f6032903280327032601e2030101d9032501d6032401c70323030001c501b201a9032102fd019a032002fa0198019602f602f5031e02ed02ec014f02eb02ea02e5031800a500a3009f009600840082007c0058005602d4030f0043003c030e030b030a002c002a0309002502b300220308030702b2001a0010029f) (by decide +kernel) (by decide +kernel))
def z69 : Cubes := z56.append 151 z57
theorem z69Ok : Solved pWide .small 76 327 z69 :=
  z56Ok.append z57Ok
def z70 : Cubes := z58.append 92 z59
theorem z70Ok : Solved pWide .small 76 106 z70 :=
  z58Ok.append z59Ok
def z71 : Cubes := z60.append 12 z61
theorem z71Ok : Solved pWide .small 76 16 z71 :=
  z60Ok.append z61Ok
def z72 : Cubes := z62.append 4 z63
theorem z72Ok : Solved pWide .small 76 5 z72 :=
  z62Ok.append z63Ok
def z73 : Cubes := z64.append 167 z65
theorem z73Ok : Solved pWide .small 76 182 z73 :=
  z64Ok.append z65Ok
def z74 : Cubes := z66.append 88 z67
theorem z74Ok : Solved pWide .small 76 171 z74 :=
  z66Ok.append z67Ok
def z75 : Cubes := z69.append 327 z70
theorem z75Ok : Solved pWide .small 76 433 z75 :=
  z69Ok.append z70Ok
def z76 : Cubes := z71.append 16 z72
theorem z76Ok : Solved pWide .small 76 21 z76 :=
  z71Ok.append z72Ok
def z77 : Cubes := z73.append 182 z74
theorem z77Ok : Solved pWide .small 76 353 z77 :=
  z73Ok.append z74Ok
def z78 : Cubes := z75.append 433 z76
theorem z78Ok : Solved pWide .small 76 454 z78 :=
  z75Ok.append z76Ok
def z79 : Cubes := z77.append 353 z68
theorem z79Ok : Solved pWide .small 76 424 z79 :=
  z77Ok.append z68Ok
def z80 : Cubes := z78.append 454 z79
theorem z80Ok : Solved pWide .small 76 878 z80 :=
  z78Ok.append z79Ok
def z81 : Cubes := (q9xInput.drop 92)
theorem z81Ok : Solved pWide .small 77 84 z81 :=
  (q9xDone.slice (a:=92) (m:=84) (by decide +kernel)).of_first
def z82 : Cubes := (q10xInput.drop 0)
theorem z82Ok : Solved pWide .small 77 33 z82 :=
  (q10xDone.slice (a:=0) (m:=33) (by decide +kernel)).of_first
def z83 : Cubes := (q11xInput.drop 17)
theorem z83Ok : Solved pWide .small 77 29 z83 :=
  (q11xDone.slice (a:=17) (m:=29) (by decide +kernel)).of_first
def z84 : Cubes := (q12xInput.drop 25)
theorem z84Ok : Solved pWide .small 77 8 z84 :=
  (q12xDone.slice (a:=25) (m:=8) (by decide +kernel)).of_first
def z85 : Cubes := (q14xInput.drop 22)
theorem z85Ok : Solved pWide .small 77 4 z85 :=
  (q14xDone.slice (a:=22) (m:=4) (by decide +kernel)).of_first
def z86 : Cubes := (q15xInput.drop 10)
theorem z86Ok : Solved pWide .small 77 3 z86 :=
  (q15xDone.slice (a:=10) (m:=3) (by decide +kernel)).of_first
def z87 : Cubes := (q16xInput.drop 1)
theorem z87Ok : Solved pWide .small 77 2 z87 :=
  (q16xDone.slice (a:=1) (m:=2) (by decide +kernel)).of_first
def z88 : Cubes := (q18xInput.drop 15)
theorem z88Ok : Solved pWide .small 77 208 z88 :=
  (q18xDone.slice (offset:=15) (m:=208) (by decide +kernel)).apply (z80Ok.routeTo (v:=(q18xLeft.drop 15)) (code:=0x019501920191036c01af018c018701850180017e017c017a0325036a0369017201ad016a016801660151015003230367014a01a801a70149013e013d013c0366013b013a0131012f012d012c0125012402d10122011a01180116031f031e01140364010d01040319031803170316035502cf03540353035201010100031503510350034f034e034d00fa00f8031400f503120311030f00f200f000ee02cb00eb02ca02c900e700e500e4030d030c00df030b00dc00da03480347034500d500c300c2030600c103050304030300c000bf030202c300be00bd00bc02c200bb02c100b800b70301030000b502c002bf02be02bd02bc00b300af00ac00a902fe02fc00a700a500a400a200a002ba009e009c009a00950092009002f902f702f60086008502b502b400830081006a00690066033e0064006300620061033c02a802a7005f02a602a5005e005d02a402a3005b02f102f0005a02a202a100590058005702a0029f029e0056004500440339029b0041029a029802940293003c029102e60038028d0035028c002e028502840281028001b801c101b401b2000300010000) (by decide +kernel) (by decide +kernel)) (z80Ok.routeTo (v:=(q18xRight.drop 15)) (code:=0x019b019a0199036d01b00198018801860181017f017d017b0326036b01740173016d016b016901670164016303240368016101ab01aa0160015f015e015d015c015b015a01320130012e0322012601a302d20123011b011901170320036501150113010e010b031d031c031b031a035f035e035d035c035b01090108035a0359035803570107035600fb00f900f700f6031300f4031000f300f100ef02cc00ec034c034b00e800e601c4030e00e100e0034a00dd00db034900d9034600d600d400d300d200d1030a0309030800d000cf00ce02c800cd00cc01bc02c700cb02c600ca00c9030700c800c702c500c602c400c5034400c400b000ad00aa02ff02fd00a800a602fb00a300a102bb009f009d009b01bb0093009102fa02f80089008c008b02b6008402b30082007f007e007b0342007801ba00770076034002b20075007402b1007300720071033f02b0007002f302f2006f02af02ae006e02ad006d02ac006c02ab006b0046033b033a004300420040029902950337003d029202e70039028e01b90034002f028b002702890288001501b601b501b30004000201b1) (by decide +kernel) (by decide +kernel))
def z89 : Cubes := (q20xInput.drop 171)
theorem z89Ok : Solved pWide .small 77 85 z89 :=
  (q20xDone.slice (offset:=171) (m:=85) (by decide +kernel)).apply (z80Ok.routeTo (v:=(q20xLeft.drop 171)) (code:=0x025802570255025301a4024d024b011f011e036203600111010f023e023c023a010202340232023000fe02270225022300ed021d021b021900e2020f020d020b02090203020101ff01fd01f301f1009701eb01e9008d034302ec02eb033802e8003f003e033502e300370036033302e100320030002c002a0331002802df0330032f032d02dc00220021032b0020001b00190018001602da02d8001302d600120011000f01cd01cb0009) (by decide +kernel) (by decide +kernel)) (z80Ok.routeTo (v:=(q20xRight.drop 171)) (code:=0x02590127025602540252024e024c012002480363036101120110023f023d023b0239023502330231022f0228022602240222021e021c021a02180210020e020c020a02040202020001fe01f401f2009801ec01ea008e02f502ef02ee02ea02e9033601d302e502e4003b003a033402e200330031002d002b0332002902e002de0025032e02dd00230024032c032a001c001a01c5001702db02d9001402d7032801d00010000e01cc000a) (by decide +kernel) (by decide +kernel))
def z90 : Cubes := (q21xInput.drop 0)
theorem z90Ok : Solved pWide .small 77 40 z90 :=
  (q21xDone.slice (offset:=0) (m:=40) (by decide +kernel)).apply (z80Ok.routeTo (v:=(q21xLeft.drop 0)) (code:=0x01a1027b019e019c0196027901930277018f018d018902750183027401770175016f01560272027001bf0153026e026c01a9026a014c0268014b014601440142014102630261025f025d025c0134025a) (by decide +kernel) (by decide +kernel)) (z80Ok.routeTo (v:=(q21xRight.drop 0)) (code:=0x01a201a0019f019d0197027a019402780190018e018a027601840182017801760170015702730271026f01540152026d026b014e014d0269026701470145014301a5013802620260025e01360135025b) (by decide +kernel) (by decide +kernel))
def z91 : Cubes := (q23xInput.drop 130)
theorem z91Ok : Solved pWide .small 77 76 z91 :=
  (q23xDone.slice (offset:=130) (m:=76) (by decide +kernel)).apply (z80Ok.routeTo (v:=(q23xLeft.drop 130)) (code:=0x018b0179016e0162014f026502640140013f012b01290128024a0249011d011c010a02430242024102400103022e022d00fd00fc022a022902170216021500de00d800d70212021101fc01fb01fa00b600ab01f601f501e701e601e501e4007a03410065033d02a901da01d901d8004d004c004b004a029d029c0290028f01d201d102870286001d0329027f027e01ca032701c901c8027c) (by decide +kernel) (by decide +kernel)) (z80Ok.routeTo (v:=(q23xRight.drop 130)) (code:=0x01ae01c00171016501550266014801a601be013701bd013302510250024f0121010c0247024602450244010502380237023600ff022c022b02210220021f00e301c301c20214021302070206020500b900ae01f801f701ef01ee01ed0094007d007c0068006702aa01e001df01de0055005400530052005100500297029601d701d6028a0026001f001e0283028201cf01ce000c000b027d) (by decide +kernel) (by decide +kernel))
def z92 : Cubes := (q25xInput.drop 125)
theorem z92Ok : Solved pWide .small 77 30 z92 :=
  (q25xDone.slice (offset:=125) (m:=30) (by decide +kernel)).apply (z80Ok.routeTo (v:=(q25xLeft.drop 125)) (code:=0x01ac015801390321010602cd00e900ba00b400b100990096008f008a0088008700800079006001dc005c004e0048004701d401b70008000700060005) (by decide +kernel) (by decide +kernel)) (z80Ok.routeTo (v:=(q25xRight.drop 125)) (code:=0x016c015902d3012a02d002ce00ea020801f900b202b901f002b801e802b701e301e202f401e101dd01db004f004902ed01d5000d02d502d401c701c6) (by decide +kernel) (by decide +kernel))
def z93 : Cubes := z81.append 84 z82
theorem z93Ok : Solved pWide .small 77 117 z93 :=
  z81Ok.append z82Ok
def z94 : Cubes := z83.append 29 z84
theorem z94Ok : Solved pWide .small 77 37 z94 :=
  z83Ok.append z84Ok
def z95 : Cubes := z85.append 4 z86
theorem z95Ok : Solved pWide .small 77 7 z95 :=
  z85Ok.append z86Ok
def z96 : Cubes := z87.append 2 z88
theorem z96Ok : Solved pWide .small 77 210 z96 :=
  z87Ok.append z88Ok
def z97 : Cubes := z89.append 85 z90
theorem z97Ok : Solved pWide .small 77 125 z97 :=
  z89Ok.append z90Ok
def z98 : Cubes := z91.append 76 z92
theorem z98Ok : Solved pWide .small 77 106 z98 :=
  z91Ok.append z92Ok
def z99 : Cubes := z93.append 117 z94
theorem z99Ok : Solved pWide .small 77 154 z99 :=
  z93Ok.append z94Ok
def z100 : Cubes := z95.append 7 z96
theorem z100Ok : Solved pWide .small 77 217 z100 :=
  z95Ok.append z96Ok
def z101 : Cubes := z97.append 125 z98
theorem z101Ok : Solved pWide .small 77 231 z101 :=
  z97Ok.append z98Ok
def z102 : Cubes := z99.append 154 z100
theorem z102Ok : Solved pWide .small 77 371 z102 :=
  z99Ok.append z100Ok
def z103 : Cubes := z102.append 371 z101
theorem z103Ok : Solved pWide .small 77 602 z103 :=
  z102Ok.append z101Ok
def z104 : Cubes := (q10xInput.drop 33)
theorem z104Ok : Solved pWide .small 78 30 z104 :=
  (q10xDone.slice (a:=33) (m:=30) (by decide +kernel)).of_first
def z105 : Cubes := (q11xInput.drop 46)
theorem z105Ok : Solved pWide .small 78 22 z105 :=
  (q11xDone.slice (a:=46) (m:=22) (by decide +kernel)).of_first
def z106 : Cubes := (q12xInput.drop 33)
theorem z106Ok : Solved pWide .small 78 16 z106 :=
  (q12xDone.slice (a:=33) (m:=16) (by decide +kernel)).of_first
def z107 : Cubes := (q13xInput.drop 0)
theorem z107Ok : Solved pWide .small 78 2 z107 :=
  (q13xDone.slice (a:=0) (m:=2) (by decide +kernel)).of_first
def z108 : Cubes := (q14xInput.drop 26)
theorem z108Ok : Solved pWide .small 78 2 z108 :=
  (q14xDone.slice (a:=26) (m:=2) (by decide +kernel)).of_first
def z109 : Cubes := (q15xInput.drop 13)
theorem z109Ok : Solved pWide .small 78 6 z109 :=
  (q15xDone.slice (a:=13) (m:=6) (by decide +kernel)).of_first
def z110 : Cubes := (q16xInput.drop 3)
theorem z110Ok : Solved pWide .small 78 3 z110 :=
  (q16xDone.slice (a:=3) (m:=3) (by decide +kernel)).of_first
def z111 : Cubes := (q18xInput.drop 223)
theorem z111Ok : Solved pWide .small 78 33 z111 :=
  (q18xDone.slice (offset:=223) (m:=33) (by decide +kernel)).apply (z103Ok.routeTo (v:=(q18xLeft.drop 223)) (code:=0x0203020101ff0242019a0198019601fd019401920190018e00a200090180017f00a1017e017d000801f601f5017c017b017a0007017901780177000600a0009e01f0) (by decide +kernel) (by decide +kernel)) (z103Ok.routeTo (v:=(q18xRight.drop 223)) (code:=0x0204020202000243019b0199019701fe019501930191018f0012018a01880010000f01870186000e01fa01f901850184018300940182000d0181000c000301750092) (by decide +kernel) (by decide +kernel))
def z112 : Cubes := (q19xInput.drop 0)
theorem z112Ok : Solved pWide .small 78 38 z112 :=
  (q19xDone.slice (offset:=0) (m:=38) (by decide +kernel)).apply (z103Ok.routeTo (v:=(q19xLeft.drop 0)) (code:=0x008c0088023a004a00480237007b007a025700440043004202560230004101bd01bb003f0226003b0254003a00390253021a0035002d002b01a0019d019c0026020a02090208001b00190018) (by decide +kernel) (by decide +kernel)) (z103Ok.routeTo (v:=(q19xRight.drop 0)) (code:=0x008d00890083004b00490238007d007c025800470046004502320231007901be01bc0040022b003e0255003d003c0038021b003600330213024f024d024b0027020c020b02480023001a0244) (by decide +kernel) (by decide +kernel))
def z113 : Cubes := (q21xInput.drop 40)
theorem z113Ok : Solved pWide .small 78 95 z113 :=
  (q21xDone.slice (offset:=40) (m:=95) (by decide +kernel)).apply (z103Ok.routeTo (v:=(q21xLeft.drop 40)) (code:=0x006f00660064005f005e005d0170016e0087008600570056008400540052016b0169016701650081007f0163007e004d02590160015f015d015b015901570156015501530151014f014d0148014701460078014401420140013f013a013901370135013401330131012f012a01290121011f011b0037011701160034010f010e0030009c0250002c00f500f400ee00e7024c00970249002500d6024700cd024500be00bc00b7024101f7000400a901f3000100a7023e01f1023c00a40093) (by decide +kernel) (by decide +kernel)) (z103Ok.routeTo (v:=(q21xRight.drop 40)) (code:=0x007000670065006101720171005c016f005b016d00850058023b00550053016c016a016801660082008001640162004f02390161004c015e015c015a015802360235015401520150014e022f022e022d022c01450143022a0229013c013b0138013602250224013201300221022001220120021d021c011a0119011802190218025200320251002e0212021100ef00e8024e00e9024a002900d700d500ce0246009b00bd009a00b601f80005000201f4024000a8023f01f2023d00a50000) (by decide +kernel) (by decide +kernel))
def z114 : Cubes := (q23xInput.drop 206)
theorem z114Ok : Solved pWide .small 78 50 z114 :=
  (q23xDone.slice (offset:=206) (m:=50) (by decide +kernel)).apply (z103Ok.routeTo (v:=(q23xLeft.drop 206)) (code:=0x01da01d901d801d701d201d101d001cf01ca01c901c801c701c001bf01b601b501b401b3012d01ae01ad01ac01ab01150114011201a601a501a401a300f900f800f6019f019e002400db00da00c000bf00b400ae018c018b000a00ab00aa0174017300a3) (by decide +kernel) (by decide +kernel)) (z103Ok.routeTo (v:=(q23xRight.drop 206)) (code:=0x01de01dd01dc01db01d601d501d401d301ce01cd01cc01cb01c401c301ba01b901b801b7012e01b201b101b001af011e009d011301aa01a901a801a70101003100f701a201a1002800dd00dc00c400c300b800b00013018d000b00ad00ac0176009f00a6) (by decide +kernel) (by decide +kernel))
def z115 : Cubes := (q24xInput.drop 0)
theorem z115Ok : Solved pWide .small 78 21 z115 :=
  (q24xDone.slice (offset:=0) (m:=21) (by decide +kernel)).apply (z103Ok.routeTo (v:=(q24xLeft.drop 0)) (code:=0x0074007300910071006d006c0069006801ed008e0060008a01e901e8005a005901e301e201df0050004e) (by decide +kernel) (by decide +kernel)) (z103Ok.routeTo (v:=(q24xRight.drop 0)) (code:=0x0099009801ef00720090006e006b006a01ee008f01ec008b01eb01ea01e701e601e501e401e101e00051) (by decide +kernel) (by decide +kernel))
def z116 : Cubes := (q25xInput.drop 155)
theorem z116Ok : Solved pWide .small 78 64 z116 :=
  (q25xDone.slice (offset:=155) (m:=64) (by decide +kernel)).apply (z103Ok.routeTo (v:=(q25xLeft.drop 155)) (code:=0x0062023301c5014b014901c100770227013d02220075012b012701250123021e011c0110010c010a0108010601040102021600ff0214002f00fc00fa00f200f000ec00ea020f00e5020d002a00e200e000de00d800d3002200d0002100cb0096020600c9001f001e00c6001d00c1009500ba0017001601fb00b2001500140011) (by decide +kernel) (by decide +kernel)) (z103Ok.routeTo (v:=(q25xRight.drop 155)) (code:=0x0063023401c6014c014a01c201410228013e02230076012c012801260124021f011d0111010d010b010901070105010302170100021500fe00fd00fb00f300f100ed00eb021000e6020e00e400e300e100df00d900d400d200d100cf00cc0020020700ca020500c800c700c500c2001c00bb00b900b501fc00b300b100af0189) (by decide +kernel) (by decide +kernel))
def z117 : Cubes := z104.append 30 z105
theorem z117Ok : Solved pWide .small 78 52 z117 :=
  z104Ok.append z105Ok
def z118 : Cubes := z106.append 16 z107
theorem z118Ok : Solved pWide .small 78 18 z118 :=
  z106Ok.append z107Ok
def z119 : Cubes := z108.append 2 z109
theorem z119Ok : Solved pWide .small 78 8 z119 :=
  z108Ok.append z109Ok
def z120 : Cubes := z110.append 3 z111
theorem z120Ok : Solved pWide .small 78 36 z120 :=
  z110Ok.append z111Ok
def z121 : Cubes := z112.append 38 z113
theorem z121Ok : Solved pWide .small 78 133 z121 :=
  z112Ok.append z113Ok
def z122 : Cubes := z114.append 50 z115
theorem z122Ok : Solved pWide .small 78 71 z122 :=
  z114Ok.append z115Ok
def z123 : Cubes := z117.append 52 z118
theorem z123Ok : Solved pWide .small 78 70 z123 :=
  z117Ok.append z118Ok
def z124 : Cubes := z119.append 8 z120
theorem z124Ok : Solved pWide .small 78 44 z124 :=
  z119Ok.append z120Ok
def z125 : Cubes := z121.append 133 z122
theorem z125Ok : Solved pWide .small 78 204 z125 :=
  z121Ok.append z122Ok
def z126 : Cubes := z123.append 70 z124
theorem z126Ok : Solved pWide .small 78 114 z126 :=
  z123Ok.append z124Ok
def z127 : Cubes := z125.append 204 z116
theorem z127Ok : Solved pWide .small 78 268 z127 :=
  z125Ok.append z116Ok
def z128 : Cubes := z126.append 114 z127
theorem z128Ok : Solved pWide .small 78 382 z128 :=
  z126Ok.append z127Ok
def z129 : Cubes := (q10xInput.drop 63)
theorem z129Ok : Solved pWide .small 79 11 z129 :=
  (q10xDone.slice (a:=63) (m:=11) (by decide +kernel)).of_first
def z130 : Cubes := (q11xInput.drop 68)
theorem z130Ok : Solved pWide .small 79 20 z130 :=
  (q11xDone.slice (a:=68) (m:=20) (by decide +kernel)).of_first
def z131 : Cubes := (q12xInput.drop 49)
theorem z131Ok : Solved pWide .small 79 12 z131 :=
  (q12xDone.slice (a:=49) (m:=12) (by decide +kernel)).of_first
def z132 : Cubes := (q13xInput.drop 2)
theorem z132Ok : Solved pWide .small 79 6 z132 :=
  (q13xDone.slice (a:=2) (m:=6) (by decide +kernel)).of_first
def z133 : Cubes := (q14xInput.drop 28)
theorem z133Ok : Solved pWide .small 79 3 z133 :=
  (q14xDone.slice (a:=28) (m:=3) (by decide +kernel)).of_first
def z134 : Cubes := (q15xInput.drop 19)
theorem z134Ok : Solved pWide .small 79 7 z134 :=
  (q15xDone.slice (a:=19) (m:=7) (by decide +kernel)).of_first
def z135 : Cubes := (q19xInput.drop 38)
theorem z135Ok : Solved pWide .small 79 19 z135 :=
  (q19xDone.slice (offset:=38) (m:=19) (by decide +kernel)).apply (z128Ok.routeTo (v:=(q19xLeft.drop 38)) (code:=0x00df00de000f00ae00ad00ac00ab0004005000fc00a2000100490000004800f8009d009b0099) (by decide +kernel) (by decide +kernel)) (z128Ok.routeTo (v:=(q19xRight.drop 38)) (code:=0x00eb00ea001000b600b500b400b3000500fe00fd013e000300a100a000f9009f009e009c009a) (by decide +kernel) (by decide +kernel))
def z136 : Cubes := (q21xInput.drop 135)
theorem z136Ok : Solved pWide .small 79 69 z136 :=
  (q21xDone.slice (offset:=135) (m:=69) (by decide +kernel)).apply (z128Ok.routeTo (v:=(q21xLeft.drop 135)) (code:=0x0019002c002b00290025002200210020001100910090008c008a017900470086017500840173000e0172016f0080000d016d007f007e016c016901680166016401620160007d000b0009003a007c015d015c007a015a01580156003900370077007601530152014f014e014c014a01470146006d0145006b0143006a01410067013f00640060004e0051) (by decide +kernel) (by decide +kernel)) (z128Ok.routeTo (v:=(q21xRight.drop 135)) (code:=0x002e002d0097002a0096002300950129001f0092017c008d008b017a008901770176008501740081011601710170001e016e01110110010f016b016a0167016501630161010a0109000a003b0108015f015e007b015b0159007901050038010401030075015401510150014d014b01490148006f006e006c0144010001420069014000650061004f00f7) (by decide +kernel) (by decide +kernel))
def z137 : Cubes := (q24xInput.drop 21)
theorem z137Ok : Solved pWide .small 79 23 z137 :=
  (q24xDone.slice (offset:=21) (m:=23) (by decide +kernel)).apply (z128Ok.routeTo (v:=(q24xLeft.drop 21)) (code:=0x0017001400f100ec00e600e0008f008e01780083008200af015500a800a7007200a400a300660002005500540052) (by decide +kernel) (by decide +kernel)) (z128Ok.routeTo (v:=(q24xRight.drop 21)) (code:=0x0018017d00f200ed00e700e1004d004c017b004b004a00b0015700aa00a9007300a600a500680046005900580053) (by decide +kernel) (by decide +kernel))
def z138 : Cubes := (q25xInput.drop 219)
theorem z138Ok : Solved pWide .small 79 37 z138 :=
  (q25xDone.slice (offset:=219) (m:=37) (by decide +kernel)).apply (z128Ok.routeTo (v:=(q25xLeft.drop 219)) (code:=0x011b00d000ce00cc008700ca00c800c60119011700c400c200c000be0114011200bc00ba000c00b7010d010b00b101060008010100070036007000350062005e00fa005c005a00560034) (by decide +kernel) (by decide +kernel)) (z128Ok.routeTo (v:=(q25xRight.drop 219)) (code:=0x011c00d100cf00cd008800cb00c900c7011a011800c500c300c100bf0115011300bd00bb00b900b8010e010c00b201070078010200740006007100ff0063005f00fb005d005b00570098) (by decide +kernel) (by decide +kernel))
def z139 : Cubes := (q26xInput.drop 0)
theorem z139Ok : Solved pWide .small 79 43 z139 :=
  (q26xDone.slice (offset:=0) (m:=43) (by decide +kernel)).apply (z128Ok.routeTo (v:=(q26xLeft.drop 0)) (code:=0x00450044003300320031003e013c003c002f001b013a00f6013800150136013400f4013200f300270026013000ef0024012e00e8012c00e400e2012a00dc00930127012500da00d80123012100d600d4011f011d00d2) (by decide +kernel) (by decide +kernel)) (z128Ok.routeTo (v:=(q26xRight.drop 0)) (code:=0x0043004200410040001d003f013d003d0030001c013b001a013900160137013500f50133001300280012013100f000ee012f00e9012d00e500e3012b00dd00940128012600db00d90124012200d700d50120011e00d3) (by decide +kernel) (by decide +kernel))
def z140 : Cubes := z129.append 11 z130
theorem z140Ok : Solved pWide .small 79 31 z140 :=
  z129Ok.append z130Ok
def z141 : Cubes := z131.append 12 z132
theorem z141Ok : Solved pWide .small 79 18 z141 :=
  z131Ok.append z132Ok
def z142 : Cubes := z133.append 3 z134
theorem z142Ok : Solved pWide .small 79 10 z142 :=
  z133Ok.append z134Ok
def z143 : Cubes := z135.append 19 z136
theorem z143Ok : Solved pWide .small 79 88 z143 :=
  z135Ok.append z136Ok
def z144 : Cubes := z137.append 23 z138
theorem z144Ok : Solved pWide .small 79 60 z144 :=
  z137Ok.append z138Ok
def z145 : Cubes := z140.append 31 z141
theorem z145Ok : Solved pWide .small 79 49 z145 :=
  z140Ok.append z141Ok
def z146 : Cubes := z142.append 10 z143
theorem z146Ok : Solved pWide .small 79 98 z146 :=
  z142Ok.append z143Ok
def z147 : Cubes := z144.append 60 z139
theorem z147Ok : Solved pWide .small 79 103 z147 :=
  z144Ok.append z139Ok
def z148 : Cubes := z145.append 49 z146
theorem z148Ok : Solved pWide .small 79 147 z148 :=
  z145Ok.append z146Ok
def z149 : Cubes := z148.append 147 z147
theorem z149Ok : Solved pWide .small 79 250 z149 :=
  z148Ok.append z147Ok
def z150 : Cubes := (q11xInput.drop 88)
theorem z150Ok : Solved pWide .small 80 14 z150 :=
  (q11xDone.slice (a:=88) (m:=14) (by decide +kernel)).of_first
def z151 : Cubes := (q12xInput.drop 61)
theorem z151Ok : Solved pWide .small 80 10 z151 :=
  (q12xDone.slice (a:=61) (m:=10) (by decide +kernel)).of_first
def z152 : Cubes := (q13xInput.drop 8)
theorem z152Ok : Solved pWide .small 80 8 z152 :=
  (q13xDone.slice (a:=8) (m:=8) (by decide +kernel)).of_first
def z153 : Cubes := (q15xInput.drop 26)
theorem z153Ok : Solved pWide .small 80 1 z153 :=
  (q15xDone.slice (a:=26) (m:=1) (by decide +kernel)).of_first
def z154 : Cubes := (q19xInput.drop 57)
theorem z154Ok : Solved pWide .small 80 90 z154 :=
  (q19xDone.slice (offset:=57) (m:=90) (by decide +kernel)).apply (z149Ok.routeTo (v:=(q19xLeft.drop 57)) (code:=0x002f002e002500f80024002300f7002200f400f300f2001a0019000900f1001800170016000800eb00ea00e90090008f000600a800e800e700e600e5001100df00a500de008c00dd000e00dc00a4008b00db008a00d100d000cf00860085008400a100ce00cd00cc00cb0083007e00c2007d007c00c1007b00c000bf007a00be00bd00bc006c00b8006b006a009e00b700690068006700660065006400590058009900980057005600550054005300520034004e) (by decide +kernel) (by decide +kernel)) (z149Ok.routeTo (v:=(q19xRight.drop 57)) (code:=0x002a00300029002d0028002700f90026002100f6002c001e002b002000f5001d001c001b000a00f000ef00ee00920015000700a900ed00ec00910014001300e400a700e3008e00e2001000e100a6008d00e0000f00d900d800d7008900d6000d00d500d400d3008800d2008700c9008200c8008100c7000c00c600c500c4008000c3007f007700bb0076007500ba00b90074007300720071006e006d00610060009c009b005f005e005d005c005b005a000000aa) (by decide +kernel) (by decide +kernel))
def z155 : Cubes := (q21xInput.drop 204)
theorem z155Ok : Solved pWide .small 80 17 z155 :=
  (q21xDone.slice (offset:=204) (m:=17) (by decide +kernel)).apply (z149Ok.routeTo (v:=(q21xLeft.drop 204)) (code:=0x000300b600b4001f00b2004600020045004300af00ad00ab004200010040003f003c) (by decide +kernel) (by decide +kernel)) (z149Ok.routeTo (v:=(q21xRight.drop 204)) (code:=0x000b009d00b500b3009a009700b10096004400b000ae00ac0095009400410093003e) (by decide +kernel) (by decide +kernel))
def z156 : Cubes := (q24xInput.drop 44)
theorem z156Ok : Solved pWide .small 80 12 z156 :=
  (q24xDone.slice (offset:=44) (m:=12) (by decide +kernel)).apply (z149Ok.routeTo (v:=(q24xLeft.drop 44)) (code:=0x0012000500da0033003200ca0004004800470050004f003b) (by decide +kernel) (by decide +kernel)) (z149Ok.routeTo (v:=(q24xRight.drop 44)) (code:=0x003a0039003800370036004b0031004a004900510035003d) (by decide +kernel) (by decide +kernel))
def z157 : Cubes := (q26xInput.drop 43)
theorem z157Ok : Solved pWide .small 80 6 z157 :=
  (q26xDone.slice (offset:=43) (m:=6) (by decide +kernel)).apply (z149Ok.routeTo (v:=(q26xLeft.drop 43)) (code:=0x004c00a2009f0078006f0062) (by decide +kernel) (by decide +kernel)) (z149Ok.routeTo (v:=(q26xRight.drop 43)) (code:=0x004d00a300a0007900700063) (by decide +kernel) (by decide +kernel))
def z158 : Cubes := z150.append 14 z151
theorem z158Ok : Solved pWide .small 80 24 z158 :=
  z150Ok.append z151Ok
def z159 : Cubes := z152.append 8 z153
theorem z159Ok : Solved pWide .small 80 9 z159 :=
  z152Ok.append z153Ok
def z160 : Cubes := z154.append 90 z155
theorem z160Ok : Solved pWide .small 80 107 z160 :=
  z154Ok.append z155Ok
def z161 : Cubes := z156.append 12 z157
theorem z161Ok : Solved pWide .small 80 18 z161 :=
  z156Ok.append z157Ok
def z162 : Cubes := z158.append 24 z159
theorem z162Ok : Solved pWide .small 80 33 z162 :=
  z158Ok.append z159Ok
def z163 : Cubes := z160.append 107 z161
theorem z163Ok : Solved pWide .small 80 125 z163 :=
  z160Ok.append z161Ok
def z164 : Cubes := z162.append 33 z163
theorem z164Ok : Solved pWide .small 80 158 z164 :=
  z162Ok.append z163Ok
def z165 : Cubes := (q11xInput.drop 102)
theorem z165Ok : Solved pWide .small 81 2 z165 :=
  (q11xDone.slice (a:=102) (m:=2) (by decide +kernel)).of_first
def z166 : Cubes := (q12xInput.drop 71)
theorem z166Ok : Solved pWide .small 81 5 z166 :=
  (q12xDone.slice (a:=71) (m:=5) (by decide +kernel)).of_first
def z167 : Cubes := (q13xInput.drop 16)
theorem z167Ok : Solved pWide .small 81 16 z167 :=
  (q13xDone.slice (a:=16) (m:=16) (by decide +kernel)).of_first
def z168 : Cubes := (q19xInput.drop 147)
theorem z168Ok : Solved pWide .small 81 20 z168 :=
  (q19xDone.slice (offset:=147) (m:=20) (by decide +kernel)).apply (z164Ok.routeTo (v:=(q19xLeft.drop 147)) (code:=0x00060005009700020095009400920091009a008b008a00870086008500200022008d007d007c007b) (by decide +kernel) (by decide +kernel)) (z164Ok.routeTo (v:=(q19xRight.drop 147)) (code:=0x000900080004000300960001009c0093009b0000009900980089008800840083008e008200810080) (by decide +kernel) (by decide +kernel))
def z169 : Cubes := (q21xInput.drop 221)
theorem z169Ok : Solved pWide .small 81 35 z169 :=
  (q21xDone.slice (offset:=221) (m:=35) (by decide +kernel)).apply (z164Ok.routeTo (v:=(q21xLeft.drop 221)) (code:=0x0011001d0010001b001a00190076000d0073000c0070006f006b006a00650064005f005e00590058009d0053004e004d0048004700420041003c003b00360035003100300021) (by decide +kernel) (by decide +kernel)) (z164Ok.routeTo (v:=(q21xRight.drop 221)) (code:=0x0012001e001c007a000f0079007800770075007400720071006d006c0067006600610060005b005a005500540050004f004a004900440043003e003d0038003700340033008c) (by decide +kernel) (by decide +kernel))
def z170 : Cubes := (q22xInput.drop 0)
theorem z170Ok : Solved pWide .small 81 3 z170 :=
  (q22xDone.slice (offset:=0) (m:=3) (by decide +kernel)).apply (z164Ok.routeTo (v:=(q22xLeft.drop 0)) (code:=0x001600140013) (by decide +kernel) (by decide +kernel)) (z164Ok.routeTo (v:=(q22xRight.drop 0)) (code:=0x00170015001f) (by decide +kernel) (by decide +kernel))
def z171 : Cubes := (q24xInput.drop 56)
theorem z171Ok : Solved pWide .small 81 15 z171 :=
  (q24xDone.slice (offset:=56) (m:=15) (by decide +kernel)).apply (z164Ok.routeTo (v:=(q24xLeft.drop 56)) (code:=0x000b000a00690068005d005c0052005100460045003a0039002f00240023) (by decide +kernel) (by decide +kernel)) (z164Ok.routeTo (v:=(q24xRight.drop 56)) (code:=0x0018000e006e00070063006200570056004c004b0040003f003200280027) (by decide +kernel) (by decide +kernel))
def z172 : Cubes := (q26xInput.drop 49)
theorem z172Ok : Solved pWide .small 81 6 z172 :=
  (q26xDone.slice (offset:=49) (m:=6) (by decide +kernel)).apply (z164Ok.routeTo (v:=(q26xLeft.drop 49)) (code:=0x008f002d002b00290025007e) (by decide +kernel) (by decide +kernel)) (z164Ok.routeTo (v:=(q26xRight.drop 49)) (code:=0x0090002e002c002a0026007f) (by decide +kernel) (by decide +kernel))
def z173 : Cubes := z165.append 2 z166
theorem z173Ok : Solved pWide .small 81 7 z173 :=
  z165Ok.append z166Ok
def z174 : Cubes := z167.append 16 z168
theorem z174Ok : Solved pWide .small 81 36 z174 :=
  z167Ok.append z168Ok
def z175 : Cubes := z169.append 35 z170
theorem z175Ok : Solved pWide .small 81 38 z175 :=
  z169Ok.append z170Ok
def z176 : Cubes := z171.append 15 z172
theorem z176Ok : Solved pWide .small 81 21 z176 :=
  z171Ok.append z172Ok
def z177 : Cubes := z173.append 7 z174
theorem z177Ok : Solved pWide .small 81 43 z177 :=
  z173Ok.append z174Ok
def z178 : Cubes := z175.append 38 z176
theorem z178Ok : Solved pWide .small 81 59 z178 :=
  z175Ok.append z176Ok
def z179 : Cubes := z177.append 43 z178
theorem z179Ok : Solved pWide .small 81 102 z179 :=
  z177Ok.append z178Ok
def z180 : Cubes := (q11xInput.drop 104)
theorem z180Ok : Solved pWide .small 82 1 z180 :=
  (q11xDone.slice (a:=104) (m:=1) (by decide +kernel)).of_first
def z181 : Cubes := (q13xInput.drop 32)
theorem z181Ok : Solved pWide .small 82 16 z181 :=
  (q13xDone.slice (a:=32) (m:=16) (by decide +kernel)).of_first
def z182 : Cubes := (q19xInput.drop 167)
theorem z182Ok : Solved pWide .small 82 1 z182 :=
  (q19xDone.slice (offset:=167) (m:=1) (by decide +kernel)).apply (z179Ok.routeTo (v:=(q19xLeft.drop 167)) (code:=0x002b) (by decide +kernel) (by decide +kernel)) (z179Ok.routeTo (v:=(q19xRight.drop 167)) (code:=0x0060) (by decide +kernel) (by decide +kernel))
def z183 : Cubes := (q22xInput.drop 3)
theorem z183Ok : Solved pWide .small 82 21 z183 :=
  (q22xDone.slice (offset:=3) (m:=21) (by decide +kernel)).apply (z179Ok.routeTo (v:=(q22xLeft.drop 3)) (code:=0x000b0009000700010000002a0029002800270026002500240023002200210020006400630061001b0018) (by decide +kernel) (by decide +kernel)) (z179Ok.routeTo (v:=(q22xRight.drop 3)) (code:=0x000c000a0008005f005e005d005c005b005a00590058005700560055005400530065001f0062001c001a) (by decide +kernel) (by decide +kernel))
def z184 : Cubes := (q24xInput.drop 71)
theorem z184Ok : Solved pWide .small 82 15 z184 :=
  (q24xDone.slice (offset:=71) (m:=15) (by decide +kernel)).apply (z179Ok.routeTo (v:=(q24xLeft.drop 71)) (code:=0x0016001500140013001100100050000d0039003800350034003100300017) (by decide +kernel) (by decide +kernel)) (z179Ok.routeTo (v:=(q24xRight.drop 71)) (code:=0x000600050004000300120002000f000e003b003a00370036003300320019) (by decide +kernel) (by decide +kernel))
def z185 : Cubes := (q26xInput.drop 55)
theorem z185Ok : Solved pWide .small 82 14 z185 :=
  (q26xDone.slice (offset:=55) (m:=14) (by decide +kernel)).apply (z179Ok.routeTo (v:=(q26xLeft.drop 55)) (code:=0x004e004c004a00480046004400420040003e003c002e002c0051001d) (by decide +kernel) (by decide +kernel)) (z179Ok.routeTo (v:=(q26xRight.drop 55)) (code:=0x004f004d004b00490047004500430041003f003d002f002d0052001e) (by decide +kernel) (by decide +kernel))
def z186 : Cubes := z180.append 1 z181
theorem z186Ok : Solved pWide .small 82 17 z186 :=
  z180Ok.append z181Ok
def z187 : Cubes := z182.append 1 z183
theorem z187Ok : Solved pWide .small 82 22 z187 :=
  z182Ok.append z183Ok
def z188 : Cubes := z184.append 15 z185
theorem z188Ok : Solved pWide .small 82 29 z188 :=
  z184Ok.append z185Ok
def z189 : Cubes := z186.append 17 z187
theorem z189Ok : Solved pWide .small 82 39 z189 :=
  z186Ok.append z187Ok
def z190 : Cubes := z189.append 39 z188
theorem z190Ok : Solved pWide .small 82 68 z190 :=
  z189Ok.append z188Ok
def z191 : Cubes := (q13xInput.drop 48)
theorem z191Ok : Solved pWide .small 83 2 z191 :=
  (q13xDone.slice (a:=48) (m:=2) (by decide +kernel)).of_first
def z192 : Cubes := (q19xInput.drop 168)
theorem z192Ok : Solved pWide .small 83 4 z192 :=
  (q19xDone.slice (offset:=168) (m:=4) (by decide +kernel)).apply (z190Ok.routeTo (v:=(q19xLeft.drop 168)) (code:=0x002b002a00170016) (by decide +kernel) (by decide +kernel)) (z190Ok.routeTo (v:=(q19xRight.drop 168)) (code:=0x002d002c00190018) (by decide +kernel) (by decide +kernel))
def z193 : Cubes := (q22xInput.drop 24)
theorem z193Ok : Solved pWide .small 83 2 z193 :=
  (q22xDone.slice (offset:=24) (m:=2) (by decide +kernel)).apply (z190Ok.routeTo (v:=(q22xLeft.drop 24)) (code:=0x00360011) (by decide +kernel) (by decide +kernel)) (z190Ok.routeTo (v:=(q22xRight.drop 24)) (code:=0x00370027) (by decide +kernel) (by decide +kernel))
def z194 : Cubes := (q24xInput.drop 86)
theorem z194Ok : Solved pWide .small 83 8 z194 :=
  (q24xDone.slice (offset:=86) (m:=8) (by decide +kernel)).apply (z190Ok.routeTo (v:=(q24xLeft.drop 86)) (code:=0x00420040003e003c003a003800140012) (by decide +kernel) (by decide +kernel)) (z190Ok.routeTo (v:=(q24xRight.drop 86)) (code:=0x00430041003f003d003b003900150013) (by decide +kernel) (by decide +kernel))
def z195 : Cubes := (q26xInput.drop 69)
theorem z195Ok : Solved pWide .small 83 20 z195 :=
  (q26xDone.slice (offset:=69) (m:=20) (by decide +kernel)).apply (z190Ok.routeTo (v:=(q26xLeft.drop 69)) (code:=0x000f000d000b0009000700050034003200300003002e00020001000000220020001e001c001a0028) (by decide +kernel) (by decide +kernel)) (z190Ok.routeTo (v:=(q26xRight.drop 69)) (code:=0x0010000e000c000a000800060035003300310004002f00260025002400230021001f001d001b0029) (by decide +kernel) (by decide +kernel))
def z196 : Cubes := z191.append 2 z192
theorem z196Ok : Solved pWide .small 83 6 z196 :=
  z191Ok.append z192Ok
def z197 : Cubes := z193.append 2 z194
theorem z197Ok : Solved pWide .small 83 10 z197 :=
  z193Ok.append z194Ok
def z198 : Cubes := z196.append 6 z197
theorem z198Ok : Solved pWide .small 83 16 z198 :=
  z196Ok.append z197Ok
def z199 : Cubes := z198.append 16 z195
theorem z199Ok : Solved pWide .small 83 36 z199 :=
  z198Ok.append z195Ok
def z200 : Cubes := (q13xInput.drop 50)
theorem z200Ok : Solved pWide .small 84 4 z200 :=
  (q13xDone.slice (a:=50) (m:=4) (by decide +kernel)).of_first
def z201 : Cubes := (q19xInput.drop 172)
theorem z201Ok : Solved pWide .small 84 16 z201 :=
  (q19xDone.slice (offset:=172) (m:=16) (by decide +kernel)).apply (z199Ok.routeTo (v:=(q19xLeft.drop 172)) (code:=0x00230021001f001d001b001a000f0017000d0015000b00130011000a00080006) (by decide +kernel) (by decide +kernel)) (z199Ok.routeTo (v:=(q19xRight.drop 172)) (code:=0x000100220020001e001c000000190018000e0016000c00140012001000090007) (by decide +kernel) (by decide +kernel))
def z202 : Cubes := (q26xInput.drop 89)
theorem z202Ok : Solved pWide .small 84 2 z202 :=
  (q26xDone.slice (offset:=89) (m:=2) (by decide +kernel)).apply (z199Ok.routeTo (v:=(q26xLeft.drop 89)) (code:=0x00040002) (by decide +kernel) (by decide +kernel)) (z199Ok.routeTo (v:=(q26xRight.drop 89)) (code:=0x00050003) (by decide +kernel) (by decide +kernel))
def z203 : Cubes := z200.append 4 z201
theorem z203Ok : Solved pWide .small 84 20 z203 :=
  z200Ok.append z201Ok
def z204 : Cubes := z203.append 20 z202
theorem z204Ok : Solved pWide .small 84 22 z204 :=
  z203Ok.append z202Ok
def z205 : Cubes := (q13xInput.drop 54)
theorem z205Ok : Solved pWide .small 85 1 z205 :=
  (q13xDone.slice (a:=54) (m:=1) (by decide +kernel)).of_first
def z206 : Cubes := (q22xInput.drop 26)
theorem z206Ok : Solved pWide .small 85 11 z206 :=
  (q22xDone.slice (offset:=26) (m:=11) (by decide +kernel)).apply (z204Ok.routeTo (v:=(q22xLeft.drop 26)) (code:=0x0003000200010000000e000c000a0008000700140004) (by decide +kernel) (by decide +kernel)) (z204Ok.routeTo (v:=(q22xRight.drop 26)) (code:=0x0013001200110010000f000d000b0009001500060005) (by decide +kernel) (by decide +kernel))
def z207 : Cubes := z205.append 1 z206
theorem z207Ok : Solved pWide .small 85 12 z207 :=
  z205Ok.append z206Ok
def z208 : Cubes := (q19xInput.drop 188)
theorem z208Ok : Solved pWide .small 86 6 z208 :=
  (q19xDone.slice (offset:=188) (m:=6) (by decide +kernel)).apply (z207Ok.routeTo (v:=(q19xLeft.drop 188)) (code:=0x000b00090007000500030001) (by decide +kernel) (by decide +kernel)) (z207Ok.routeTo (v:=(q19xRight.drop 188)) (code:=0x0000000a0008000600040002) (by decide +kernel) (by decide +kernel))
def z209 : Cubes := (q13xInput.drop 55)
theorem z209Ok : Solved pWide .small 87 1 z209 :=
  (q13xDone.slice (a:=55) (m:=1) (by decide +kernel)).of_first
def z210 : Cubes := (q19xInput.drop 194)
theorem z210Ok : Solved pWide .small 87 3 z210 :=
  (q19xDone.slice (offset:=194) (m:=3) (by decide +kernel)).apply (z208Ok.routeTo (v:=(q19xLeft.drop 194)) (code:=0x000400020000) (by decide +kernel) (by decide +kernel)) (z208Ok.routeTo (v:=(q19xRight.drop 194)) (code:=0x000500030001) (by decide +kernel) (by decide +kernel))
def z211 : Cubes := z209.append 1 z210
theorem z211Ok : Solved pWide .small 87 4 z211 :=
  z209Ok.append z210Ok
def z212 : Cubes := (q19xInput.drop 197)
theorem z212Ok : Solved pWide .small 88 2 z212 :=
  (q19xDone.slice (offset:=197) (m:=2) (by decide +kernel)).apply (z211Ok.routeTo (v:=(q19xLeft.drop 197)) (code:=0x00030001) (by decide +kernel) (by decide +kernel)) (z211Ok.routeTo (v:=(q19xRight.drop 197)) (code:=0x00000002) (by decide +kernel) (by decide +kernel))
def z213 : Cubes := (q13xInput.drop 56)
theorem z213Ok : Solved pWide .small 89 1 z213 :=
  (q13xDone.slice (a:=56) (m:=1) (by decide +kernel)).of_first
def z214 : Cubes := (q19xInput.drop 199)
theorem z214Ok : Solved pWide .small 89 1 z214 :=
  (q19xDone.slice (offset:=199) (m:=1) (by decide +kernel)).apply (z212Ok.routeTo (v:=(q19xLeft.drop 199)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z212Ok.routeTo (v:=(q19xRight.drop 199)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z215 : Cubes := z213.append 1 z214
theorem z215Ok : Solved pWide .small 89 2 z215 :=
  z213Ok.append z214Ok
def z216 : Cubes := (q19xInput.drop 200)
theorem z216Ok : Solved pWide .small 90 1 z216 :=
  (q19xDone.slice (offset:=200) (m:=1) (by decide +kernel)).apply (z215Ok.routeTo (v:=(q19xLeft.drop 200)) (code:=0x0001) (by decide +kernel) (by decide +kernel)) (z215Ok.routeTo (v:=(q19xRight.drop 200)) (code:=0x0000) (by decide +kernel) (by decide +kernel))
theorem complete : search make pWide .small (start pWide .small) 90 = none :=
  z216Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenWideSmall
