import FreeOrder.FullInfo.MidTenSmall.B0001
import FreeOrder.FullInfo.MidTenSmall.B0002
import FreeOrder.FullInfo.MidTenSmall.B0003
import FreeOrder.FullInfo.MidTenSmall.B0004
import FreeOrder.FullInfo.MidTenSmall.B0005
import FreeOrder.FullInfo.MidTenSmall.B0006
import FreeOrder.FullInfo.MidTenSmall.B0007
import FreeOrder.FullInfo.MidTenSmall.B0008
import FreeOrder.FullInfo.MidTenSmall.B0009
import FreeOrder.FullInfo.MidTenSmall.B0010
import FreeOrder.FullInfo.MidTenSmall.B0011
import FreeOrder.FullInfo.MidTenSmall.B0012
import FreeOrder.FullInfo.MidTenSmall.B0013
import FreeOrder.FullInfo.MidTenSmall.B0014
import FreeOrder.FullInfo.MidTenSmall.B0015
import FreeOrder.FullInfo.MidTenSmall.B0016
import FreeOrder.FullInfo.MidTenSmall.B0017
import FreeOrder.FullInfo.MidTenSmall.B0018
import FreeOrder.FullInfo.MidTenSmall.B0019
import FreeOrder.FullInfo.MidTenSmall.B0020
import FreeOrder.FullInfo.MidTenSmall.B0021
import FreeOrder.FullInfo.MidTenSmall.B0022
import FreeOrder.FullInfo.MidTenSmall.B0023
import FreeOrder.FullInfo.MidTenSmall.B0024
import FreeOrder.FullInfo.MidTenSmall.B0025
import FreeOrder.FullInfo.MidTenSmall.B0026
import FreeOrder.FullInfo.MidTenSmall.B0027
import FreeOrder.FullInfo.MidTenSmall.B0028
import FreeOrder.FullInfo.MidTenSmall.B0029
import FreeOrder.FullInfo.MidTenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidTenSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q1xInput.drop 0)
theorem z1Ok : Solved pMidTen .small 67 4 z1 :=
  (q1xDone.slice (a:=0) (m:=4) (by decide +kernel)).of_first
def z2 : Cubes := (q15xInput.drop 0)
theorem z2Ok : Solved pMidTen .small 67 4 z2 :=
  (q15xDone.slice (a:=0) (m:=4) (by decide +kernel)).of_first
def z3 : Cubes := z1.append 4 z2
theorem z3Ok : Solved pMidTen .small 67 8 z3 :=
  z1Ok.append z2Ok
def z4 : Cubes := (q1xInput.drop 4)
theorem z4Ok : Solved pMidTen .small 68 6 z4 :=
  (q1xDone.slice (a:=4) (m:=6) (by decide +kernel)).of_first
def z5 : Cubes := (q15xInput.drop 4)
theorem z5Ok : Solved pMidTen .small 68 4 z5 :=
  (q15xDone.slice (a:=4) (m:=4) (by decide +kernel)).of_first
def z6 : Cubes := (q19xInput.drop 0)
theorem z6Ok : Solved pMidTen .small 68 4 z6 :=
  (q19xDone.slice (offset:=0) (m:=4) (by decide +kernel)).apply (z3Ok.routeTo (v:=(q19xLeft.drop 0)) (code:=0x0007000600050004) (by decide +kernel) (by decide +kernel)) (z3Ok.routeTo (v:=(q19xRight.drop 0)) (code:=0x0003000200010000) (by decide +kernel) (by decide +kernel))
def z7 : Cubes := z4.append 6 z5
theorem z7Ok : Solved pMidTen .small 68 10 z7 :=
  z4Ok.append z5Ok
def z8 : Cubes := z7.append 10 z6
theorem z8Ok : Solved pMidTen .small 68 14 z8 :=
  z7Ok.append z6Ok
def z9 : Cubes := (q1xInput.drop 10)
theorem z9Ok : Solved pMidTen .small 69 4 z9 :=
  (q1xDone.slice (a:=10) (m:=4) (by decide +kernel)).of_first
def z10 : Cubes := (q13xInput.drop 0)
theorem z10Ok : Solved pMidTen .small 69 4 z10 :=
  (q13xDone.slice (a:=0) (m:=4) (by decide +kernel)).of_first
def z11 : Cubes := (q15xInput.drop 8)
theorem z11Ok : Solved pMidTen .small 69 1 z11 :=
  (q15xDone.slice (a:=8) (m:=1) (by decide +kernel)).of_first
def z12 : Cubes := (q19xInput.drop 4)
theorem z12Ok : Solved pMidTen .small 69 4 z12 :=
  (q19xDone.slice (offset:=4) (m:=4) (by decide +kernel)).apply (z8Ok.routeTo (v:=(q19xLeft.drop 4)) (code:=0x0009000800070006) (by decide +kernel) (by decide +kernel)) (z8Ok.routeTo (v:=(q19xRight.drop 4)) (code:=0x0005000300020001) (by decide +kernel) (by decide +kernel))
def z13 : Cubes := (q29xInput.drop 0)
theorem z13Ok : Solved pMidTen .small 69 3 z13 :=
  (q29xDone.slice (offset:=0) (m:=3) (by decide +kernel)).apply (z8Ok.routeTo (v:=(q29xLeft.drop 0)) (code:=0x000b000a0000) (by decide +kernel) (by decide +kernel)) (z8Ok.routeTo (v:=(q29xRight.drop 0)) (code:=0x000d000c0004) (by decide +kernel) (by decide +kernel))
def z14 : Cubes := z9.append 4 z10
theorem z14Ok : Solved pMidTen .small 69 8 z14 :=
  z9Ok.append z10Ok
def z15 : Cubes := z11.append 1 z12
theorem z15Ok : Solved pMidTen .small 69 5 z15 :=
  z11Ok.append z12Ok
def z16 : Cubes := z14.append 8 z15
theorem z16Ok : Solved pMidTen .small 69 13 z16 :=
  z14Ok.append z15Ok
def z17 : Cubes := z16.append 13 z13
theorem z17Ok : Solved pMidTen .small 69 16 z17 :=
  z16Ok.append z13Ok
def z18 : Cubes := (q1xInput.drop 14)
theorem z18Ok : Solved pMidTen .small 70 26 z18 :=
  (q1xDone.slice (a:=14) (m:=26) (by decide +kernel)).of_first
def z19 : Cubes := (q13xInput.drop 4)
theorem z19Ok : Solved pMidTen .small 70 2 z19 :=
  (q13xDone.slice (a:=4) (m:=2) (by decide +kernel)).of_first
def z20 : Cubes := (q15xInput.drop 9)
theorem z20Ok : Solved pMidTen .small 70 19 z20 :=
  (q15xDone.slice (a:=9) (m:=19) (by decide +kernel)).of_first
def z21 : Cubes := (q16xInput.drop 0)
theorem z21Ok : Solved pMidTen .small 70 3 z21 :=
  (q16xDone.slice (a:=0) (m:=3) (by decide +kernel)).of_first
def z22 : Cubes := (q23xInput.drop 0)
theorem z22Ok : Solved pMidTen .small 70 6 z22 :=
  (q23xDone.slice (offset:=0) (m:=6) (by decide +kernel)).apply (z17Ok.routeTo (v:=(q23xLeft.drop 0)) (code:=0x00010006000a000e00000004) (by decide +kernel) (by decide +kernel)) (z17Ok.routeTo (v:=(q23xRight.drop 0)) (code:=0x00020007000b000f000d0005) (by decide +kernel) (by decide +kernel))
def z23 : Cubes := (q29xInput.drop 3)
theorem z23Ok : Solved pMidTen .small 70 2 z23 :=
  (q29xDone.slice (offset:=3) (m:=2) (by decide +kernel)).apply (z17Ok.routeTo (v:=(q29xLeft.drop 3)) (code:=0x000c0009) (by decide +kernel) (by decide +kernel)) (z17Ok.routeTo (v:=(q29xRight.drop 3)) (code:=0x00030008) (by decide +kernel) (by decide +kernel))
def z24 : Cubes := z18.append 26 z19
theorem z24Ok : Solved pMidTen .small 70 28 z24 :=
  z18Ok.append z19Ok
def z25 : Cubes := z20.append 19 z21
theorem z25Ok : Solved pMidTen .small 70 22 z25 :=
  z20Ok.append z21Ok
def z26 : Cubes := z22.append 6 z23
theorem z26Ok : Solved pMidTen .small 70 8 z26 :=
  z22Ok.append z23Ok
def z27 : Cubes := z24.append 28 z25
theorem z27Ok : Solved pMidTen .small 70 50 z27 :=
  z24Ok.append z25Ok
def z28 : Cubes := z27.append 50 z26
theorem z28Ok : Solved pMidTen .small 70 58 z28 :=
  z27Ok.append z26Ok
def z29 : Cubes := (q1xInput.drop 40)
theorem z29Ok : Solved pMidTen .small 71 110 z29 :=
  (q1xDone.slice (a:=40) (m:=110) (by decide +kernel)).of_first
def z30 : Cubes := (q10xInput.drop 0)
theorem z30Ok : Solved pMidTen .small 71 6 z30 :=
  (q10xDone.slice (a:=0) (m:=6) (by decide +kernel)).of_first
def z31 : Cubes := (q15xInput.drop 28)
theorem z31Ok : Solved pMidTen .small 71 5 z31 :=
  (q15xDone.slice (a:=28) (m:=5) (by decide +kernel)).of_first
def z32 : Cubes := (q19xInput.drop 8)
theorem z32Ok : Solved pMidTen .small 71 19 z32 :=
  (q19xDone.slice (offset:=8) (m:=19) (by decide +kernel)).apply (z28Ok.routeTo (v:=(q19xLeft.drop 8)) (code:=0x0013001100240023002200210039003700090036001f001e001d001c00380034003300000032) (by decide +kernel) (by decide +kernel)) (z28Ok.routeTo (v:=(q19xRight.drop 8)) (code:=0x001400120010000f000e000d000c000b000a001b00080007000600050004000300020001001a) (by decide +kernel) (by decide +kernel))
def z33 : Cubes := (q23xInput.drop 6)
theorem z33Ok : Solved pMidTen .small 71 3 z33 :=
  (q23xDone.slice (offset:=6) (m:=3) (by decide +kernel)).apply (z28Ok.routeTo (v:=(q23xLeft.drop 6)) (code:=0x001700160015) (by decide +kernel) (by decide +kernel)) (z28Ok.routeTo (v:=(q23xRight.drop 6)) (code:=0x00310030002f) (by decide +kernel) (by decide +kernel))
def z34 : Cubes := (q29xInput.drop 5)
theorem z34Ok : Solved pMidTen .small 71 7 z34 :=
  (q29xDone.slice (offset:=5) (m:=7) (by decide +kernel)).apply (z28Ok.routeTo (v:=(q29xLeft.drop 5)) (code:=0x0019002c00180027002600250035) (by decide +kernel) (by decide +kernel)) (z28Ok.routeTo (v:=(q29xRight.drop 5)) (code:=0x002e002d002b002a002900280020) (by decide +kernel) (by decide +kernel))
def z35 : Cubes := z29.append 110 z30
theorem z35Ok : Solved pMidTen .small 71 116 z35 :=
  z29Ok.append z30Ok
def z36 : Cubes := z31.append 5 z32
theorem z36Ok : Solved pMidTen .small 71 24 z36 :=
  z31Ok.append z32Ok
def z37 : Cubes := z33.append 3 z34
theorem z37Ok : Solved pMidTen .small 71 10 z37 :=
  z33Ok.append z34Ok
def z38 : Cubes := z35.append 116 z36
theorem z38Ok : Solved pMidTen .small 71 140 z38 :=
  z35Ok.append z36Ok
def z39 : Cubes := z38.append 140 z37
theorem z39Ok : Solved pMidTen .small 71 150 z39 :=
  z38Ok.append z37Ok
def z40 : Cubes := (q1xInput.drop 150)
theorem z40Ok : Solved pMidTen .small 72 26 z40 :=
  (q1xDone.slice (a:=150) (m:=26) (by decide +kernel)).of_first
def z41 : Cubes := (q2xInput.drop 0)
theorem z41Ok : Solved pMidTen .small 72 138 z41 :=
  (q2xDone.slice (a:=0) (m:=138) (by decide +kernel)).of_first
def z42 : Cubes := (q10xInput.drop 6)
theorem z42Ok : Solved pMidTen .small 72 17 z42 :=
  (q10xDone.slice (a:=6) (m:=17) (by decide +kernel)).of_first
def z43 : Cubes := (q15xInput.drop 33)
theorem z43Ok : Solved pMidTen .small 72 6 z43 :=
  (q15xDone.slice (a:=33) (m:=6) (by decide +kernel)).of_first
def z44 : Cubes := (q19xInput.drop 27)
theorem z44Ok : Solved pMidTen .small 72 45 z44 :=
  (q19xDone.slice (offset:=27) (m:=45) (by decide +kernel)).apply (z39Ok.routeTo (v:=(q19xLeft.drop 27)) (code:=0x0070006e0061005f005e005c005b005a00580056005400520050004d004b0045003f003d0039003300320031002f002d002b0029002800270026002400220020001e00180016001400120010000e000c000a0075000600040074) (by decide +kernel) (by decide +kernel)) (z39Ok.routeTo (v:=(q19xRight.drop 27)) (code:=0x0071006f00620060008e005d008d008c00590057005500530051004e004c00460040003e003a0044004300420030002e002c002a003800370036002500230021001f00190017001500130011000f000d000b000800070005008f) (by decide +kernel) (by decide +kernel))
def z45 : Cubes := (q23xInput.drop 9)
theorem z45Ok : Solved pMidTen .small 72 6 z45 :=
  (q23xDone.slice (offset:=9) (m:=6) (by decide +kernel)).apply (z39Ok.routeTo (v:=(q23xLeft.drop 9)) (code:=0x006c00910089000200000080) (by decide +kernel) (by decide +kernel)) (z39Ok.routeTo (v:=(q23xRight.drop 9)) (code:=0x006d00920009000300010081) (by decide +kernel) (by decide +kernel))
def z46 : Cubes := (q26xInput.drop 0)
theorem z46Ok : Solved pMidTen .small 72 15 z46 :=
  (q26xDone.slice (offset:=0) (m:=15) (by decide +kernel)).apply (z39Ok.routeTo (v:=(q26xLeft.drop 0)) (code:=0x006b0072006a0069006800650063004f004900470041003b0034001c001a) (by decide +kernel) (by decide +kernel)) (z39Ok.routeTo (v:=(q26xRight.drop 0)) (code:=0x0073009500940093009000660064008b004a0048008a003c0035001d001b) (by decide +kernel) (by decide +kernel))
def z47 : Cubes := (q29xInput.drop 12)
theorem z47Ok : Solved pMidTen .small 72 9 z47 :=
  (q29xDone.slice (offset:=12) (m:=9) (by decide +kernel)).apply (z39Ok.routeTo (v:=(q29xLeft.drop 12)) (code:=0x00760067007f007e007d007c007b007a0079) (by decide +kernel) (by decide +kernel)) (z39Ok.routeTo (v:=(q29xRight.drop 12)) (code:=0x007800770088008700860085008400830082) (by decide +kernel) (by decide +kernel))
def z48 : Cubes := z40.append 26 z41
theorem z48Ok : Solved pMidTen .small 72 164 z48 :=
  z40Ok.append z41Ok
def z49 : Cubes := z42.append 17 z43
theorem z49Ok : Solved pMidTen .small 72 23 z49 :=
  z42Ok.append z43Ok
def z50 : Cubes := z44.append 45 z45
theorem z50Ok : Solved pMidTen .small 72 51 z50 :=
  z44Ok.append z45Ok
def z51 : Cubes := z46.append 15 z47
theorem z51Ok : Solved pMidTen .small 72 24 z51 :=
  z46Ok.append z47Ok
def z52 : Cubes := z48.append 164 z49
theorem z52Ok : Solved pMidTen .small 72 187 z52 :=
  z48Ok.append z49Ok
def z53 : Cubes := z50.append 51 z51
theorem z53Ok : Solved pMidTen .small 72 75 z53 :=
  z50Ok.append z51Ok
def z54 : Cubes := z52.append 187 z53
theorem z54Ok : Solved pMidTen .small 72 262 z54 :=
  z52Ok.append z53Ok
def z55 : Cubes := (q2xInput.drop 138)
theorem z55Ok : Solved pMidTen .small 73 38 z55 :=
  (q2xDone.slice (a:=138) (m:=38) (by decide +kernel)).of_first
def z56 : Cubes := (q3xInput.drop 0)
theorem z56Ok : Solved pMidTen .small 73 113 z56 :=
  (q3xDone.slice (a:=0) (m:=113) (by decide +kernel)).of_first
def z57 : Cubes := (q10xInput.drop 23)
theorem z57Ok : Solved pMidTen .small 73 21 z57 :=
  (q10xDone.slice (a:=23) (m:=21) (by decide +kernel)).of_first
def z58 : Cubes := (q13xInput.drop 6)
theorem z58Ok : Solved pMidTen .small 73 1 z58 :=
  (q13xDone.slice (a:=6) (m:=1) (by decide +kernel)).of_first
def z59 : Cubes := (q15xInput.drop 39)
theorem z59Ok : Solved pMidTen .small 73 3 z59 :=
  (q15xDone.slice (a:=39) (m:=3) (by decide +kernel)).of_first
def z60 : Cubes := (q16xInput.drop 3)
theorem z60Ok : Solved pMidTen .small 73 7 z60 :=
  (q16xDone.slice (a:=3) (m:=7) (by decide +kernel)).of_first
def z61 : Cubes := (q19xInput.drop 72)
theorem z61Ok : Solved pMidTen .small 73 71 z61 :=
  (q19xDone.slice (offset:=72) (m:=71) (by decide +kernel)).apply (z54Ok.routeTo (v:=(q19xLeft.drop 72)) (code:=0x00a200ed00fb00fa00b100b000ae00ac010400f600a500a4009b009a0090008c00870077007500720070006900670064005d005b00590057005500530051004f004d004b004a00480046004400430041003f003d003b00390037003500330030002e002c002600240021001f001d00180014001200110010000f000e000d000c000b00ba00b9000500b700b600b5) (by decide +kernel) (by decide +kernel)) (z54Ok.routeTo (v:=(q19xRight.drop 72)) (code:=0x00a300a100fc00a000b200f900af00ad00f800f700ab00aa009d009c0091008d00880078007600730071006a00680065005e005c005a00580056005400520050004e004c00ef00490047004500ee00420040003e003c003a0038003600340031002f002d0027002500220020001e00190015002b002a0029001c001b001a0017001300eb000800060002000100ea) (by decide +kernel) (by decide +kernel))
def z62 : Cubes := (q23xInput.drop 15)
theorem z62Ok : Solved pMidTen .small 73 8 z62 :=
  (q23xDone.slice (offset:=15) (m:=8) (by decide +kernel)).apply (z54Ok.routeTo (v:=(q23xLeft.drop 15)) (code:=0x00e700e600a800a60102010000fe00fd) (by decide +kernel) (by decide +kernel)) (z54Ok.routeTo (v:=(q23xRight.drop 15)) (code:=0x00b400b300a900a70103010100ff0000) (by decide +kernel) (by decide +kernel))
def z63 : Cubes := (q26xInput.drop 15)
theorem z63Ok : Solved pMidTen .small 73 13 z63 :=
  (q26xDone.slice (offset:=15) (m:=13) (by decide +kernel)).apply (z54Ok.routeTo (v:=(q26xLeft.drop 15)) (code:=0x009f009e008b0082007b0079006e006b00620060003200230004) (by decide +kernel) (by decide +kernel)) (z54Ok.routeTo (v:=(q26xRight.drop 15)) (code:=0x010500ec00de0083007c00d400d100cd006300ca00c600c200bd) (by decide +kernel) (by decide +kernel))
def z64 : Cubes := (q29xInput.drop 21)
theorem z64Ok : Solved pMidTen .small 73 39 z64 :=
  (q29xDone.slice (offset:=21) (m:=39) (by decide +kernel)).apply (z54Ok.routeTo (v:=(q29xLeft.drop 21)) (code:=0x00980097009400e20093009200dd0086008500dc008400810080007e00f200d700d6007d00f100d5007a006c00cc00cb0066006100c900c800c7005f00c100c000bf001600bc000300e900bb00e8) (by decide +kernel) (by decide +kernel)) (z54Ok.routeTo (v:=(q29xRight.drop 21)) (code:=0x009900e500e400e30096009500e1008f008e00e000df008a008900db00f500da00d900f400f300d8007f00f000d300d20074006f00d000cf00ce006d00c500c400c30028000a0009000700b800be) (by decide +kernel) (by decide +kernel))
def z65 : Cubes := z55.append 38 z56
theorem z65Ok : Solved pMidTen .small 73 151 z65 :=
  z55Ok.append z56Ok
def z66 : Cubes := z57.append 21 z58
theorem z66Ok : Solved pMidTen .small 73 22 z66 :=
  z57Ok.append z58Ok
def z67 : Cubes := z59.append 3 z60
theorem z67Ok : Solved pMidTen .small 73 10 z67 :=
  z59Ok.append z60Ok
def z68 : Cubes := z61.append 71 z62
theorem z68Ok : Solved pMidTen .small 73 79 z68 :=
  z61Ok.append z62Ok
def z69 : Cubes := z63.append 13 z64
theorem z69Ok : Solved pMidTen .small 73 52 z69 :=
  z63Ok.append z64Ok
def z70 : Cubes := z65.append 151 z66
theorem z70Ok : Solved pMidTen .small 73 173 z70 :=
  z65Ok.append z66Ok
def z71 : Cubes := z67.append 10 z68
theorem z71Ok : Solved pMidTen .small 73 89 z71 :=
  z67Ok.append z68Ok
def z72 : Cubes := z70.append 173 z71
theorem z72Ok : Solved pMidTen .small 73 262 z72 :=
  z70Ok.append z71Ok
def z73 : Cubes := z72.append 262 z69
theorem z73Ok : Solved pMidTen .small 73 314 z73 :=
  z72Ok.append z69Ok
def z74 : Cubes := (q3xInput.drop 113)
theorem z74Ok : Solved pMidTen .small 74 63 z74 :=
  (q3xDone.slice (a:=113) (m:=63) (by decide +kernel)).of_first
def z75 : Cubes := q4xInput
theorem z75Ok : Solved pMidTen .small 74 176 z75 :=
  q4xDone.of_first
def z76 : Cubes := (q5xInput.drop 0)
theorem z76Ok : Solved pMidTen .small 74 1 z76 :=
  (q5xDone.slice (a:=0) (m:=1) (by decide +kernel)).of_first
def z77 : Cubes := (q10xInput.drop 44)
theorem z77Ok : Solved pMidTen .small 74 39 z77 :=
  (q10xDone.slice (a:=44) (m:=39) (by decide +kernel)).of_first
def z78 : Cubes := (q13xInput.drop 7)
theorem z78Ok : Solved pMidTen .small 74 14 z78 :=
  (q13xDone.slice (a:=7) (m:=14) (by decide +kernel)).of_first
def z79 : Cubes := (q15xInput.drop 42)
theorem z79Ok : Solved pMidTen .small 74 2 z79 :=
  (q15xDone.slice (a:=42) (m:=2) (by decide +kernel)).of_first
def z80 : Cubes := (q16xInput.drop 10)
theorem z80Ok : Solved pMidTen .small 74 10 z80 :=
  (q16xDone.slice (a:=10) (m:=10) (by decide +kernel)).of_first
def z81 : Cubes := (q19xInput.drop 143)
theorem z81Ok : Solved pMidTen .small 74 18 z81 :=
  (q19xDone.slice (offset:=143) (m:=18) (by decide +kernel)).apply (z73Ok.routeTo (v:=(q19xLeft.drop 143)) (code:=0x0111008f003f003d003b0036003100140012001000ae00ad011401130101010000ff00fe) (by decide +kernel) (by decide +kernel)) (z73Ok.routeTo (v:=(q19xRight.drop 143)) (code:=0x011200900040003e003c00370032001500130011000901150004000300020001000000ac) (by decide +kernel) (by decide +kernel))
def z82 : Cubes := (q23xInput.drop 23)
theorem z82Ok : Solved pMidTen .small 74 56 z82 :=
  (q23xDone.slice (offset:=23) (m:=56) (by decide +kernel)).apply (z73Ok.routeTo (v:=(q23xLeft.drop 23)) (code:=0x00aa00a800fa0093009100f800f600f4008d008b008900f200f00084013900820080007e0138007b007900750137007300710070006e006c006a0135006800670066006500630061005f0132005d005c012f005a005500540052012b01290051010e0125004f004c004b01240046002c) (by decide +kernel) (by decide +kernel)) (z73Ok.routeTo (v:=(q23xRight.drop 23)) (code:=0x00ab00a900fb0094009200f900f700f5008e008c008a00f300f10085008300b60081007f007d007c007a0076007400b500720136006f006d006b0069013400b400b300b20064006200600133005e01310130012e005600b10053012c012a0128012701260050004d00b0004a0120002d) (by decide +kernel) (by decide +kernel))
def z83 : Cubes := (q26xInput.drop 28)
theorem z83Ok : Solved pMidTen .small 74 42 z83 :=
  (q26xDone.slice (offset:=28) (m:=42) (by decide +kernel)).apply (z73Ok.routeTo (v:=(q26xLeft.drop 28)) (code:=0x0096009500a600a500a400a200a100a0009e009c009a0088008600970077005900570049004800470044004300420041003a00330030002f002e002a00250024002300220020001f001e00170016000800070005) (by decide +kernel) (by decide +kernel)) (z73Ok.routeTo (v:=(q26xRight.drop 28)) (code:=0x00fd00fc00a70105010400a301030102009f009d009b0099008700980078012d0058012301220121011f011e011d011c00dd003400d600d300d200d0011b011a01190118002100c400c300c100c0011701160006) (by decide +kernel) (by decide +kernel))
def z84 : Cubes := (q29xInput.drop 60)
theorem z84Ok : Solved pMidTen .small 74 41 z84 :=
  (q29xDone.slice (offset:=60) (m:=41) (by decide +kernel)).apply (z73Ok.routeTo (v:=(q29xLeft.drop 60)) (code:=0x00ed005b010f010b00e800e700e6010a0045010900dc00db00da00d900d800d700d500d4002b00d1002900ca0107002600c900c800c700c600c500bf00be00bd000f000e000d000c00ba010600b900b800b7) (by decide +kernel) (by decide +kernel)) (z73Ok.routeTo (v:=(q29xRight.drop 60)) (code:=0x00ef00ee0110010d00ec00eb00ea00e9004e010c00e500e400e300e200e100e000df00de00390038003500cf0108002800ce00cd00cc00cb002700c2001d001c001b001a00190018000b000a00af00bc00bb) (by decide +kernel) (by decide +kernel))
def z85 : Cubes := z74.append 63 z75
theorem z85Ok : Solved pMidTen .small 74 239 z85 :=
  z74Ok.append z75Ok
def z86 : Cubes := z76.append 1 z77
theorem z86Ok : Solved pMidTen .small 74 40 z86 :=
  z76Ok.append z77Ok
def z87 : Cubes := z78.append 14 z79
theorem z87Ok : Solved pMidTen .small 74 16 z87 :=
  z78Ok.append z79Ok
def z88 : Cubes := z80.append 10 z81
theorem z88Ok : Solved pMidTen .small 74 28 z88 :=
  z80Ok.append z81Ok
def z89 : Cubes := z82.append 56 z83
theorem z89Ok : Solved pMidTen .small 74 98 z89 :=
  z82Ok.append z83Ok
def z90 : Cubes := z85.append 239 z86
theorem z90Ok : Solved pMidTen .small 74 279 z90 :=
  z85Ok.append z86Ok
def z91 : Cubes := z87.append 16 z88
theorem z91Ok : Solved pMidTen .small 74 44 z91 :=
  z87Ok.append z88Ok
def z92 : Cubes := z89.append 98 z84
theorem z92Ok : Solved pMidTen .small 74 139 z92 :=
  z89Ok.append z84Ok
def z93 : Cubes := z90.append 279 z91
theorem z93Ok : Solved pMidTen .small 74 323 z93 :=
  z90Ok.append z91Ok
def z94 : Cubes := z93.append 323 z92
theorem z94Ok : Solved pMidTen .small 74 462 z94 :=
  z93Ok.append z92Ok
def z95 : Cubes := (q5xInput.drop 1)
theorem z95Ok : Solved pMidTen .small 75 175 z95 :=
  (q5xDone.slice (a:=1) (m:=175) (by decide +kernel)).of_first
def z96 : Cubes := q6xInput
theorem z96Ok : Solved pMidTen .small 75 176 z96 :=
  q6xDone.of_first
def z97 : Cubes := (q7xInput.drop 0)
theorem z97Ok : Solved pMidTen .small 75 86 z97 :=
  (q7xDone.slice (a:=0) (m:=86) (by decide +kernel)).of_first
def z98 : Cubes := (q10xInput.drop 83)
theorem z98Ok : Solved pMidTen .small 75 71 z98 :=
  (q10xDone.slice (a:=83) (m:=71) (by decide +kernel)).of_first
def z99 : Cubes := (q13xInput.drop 21)
theorem z99Ok : Solved pMidTen .small 75 118 z99 :=
  (q13xDone.slice (a:=21) (m:=118) (by decide +kernel)).of_first
def z100 : Cubes := (q15xInput.drop 44)
theorem z100Ok : Solved pMidTen .small 75 5 z100 :=
  (q15xDone.slice (a:=44) (m:=5) (by decide +kernel)).of_first
def z101 : Cubes := (q16xInput.drop 20)
theorem z101Ok : Solved pMidTen .small 75 6 z101 :=
  (q16xDone.slice (a:=20) (m:=6) (by decide +kernel)).of_first
def z102 : Cubes := (q17xInput.drop 0)
theorem z102Ok : Solved pMidTen .small 75 2 z102 :=
  (q17xDone.slice (a:=0) (m:=2) (by decide +kernel)).of_first
def z103 : Cubes := (q19xInput.drop 161)
theorem z103Ok : Solved pMidTen .small 75 95 z103 :=
  (q19xDone.slice (offset:=161) (m:=95) (by decide +kernel)).apply (z94Ok.routeTo (v:=(q19xLeft.drop 161)) (code:=0x00c700c600c500c300c100bf011f011d011b011900be00bd00bb00ba00b800fc00fb00b600f900f800f700f500f300b400b2016800af0166016500ad00ab00a900a700a600f000a400a200a00163009b01610099015f009700950093008b00890087008501590158007d01570156015501540153007a007600730072014f014e006a0068014c014b01490065006400620060005e014600590145014400550047014300440042001a00180016001400120010000e000b0009000500030001) (by decide +kernel) (by decide +kernel)) (z94Ok.routeTo (v:=(q19xRight.drop 161)) (code:=0x00c800d600d500c400c200c00120011e011c011a00d000cf00bc00ce00b900ff019c00b700fa019700fd00f600f400b500b300b100b00167019600ae00ac00aa00a800f200f100a500a300a10164009c0162009a0160009800960094008c008a00880086015e0090008f007c007b015d008e015c008d0077008200810150006c006b0069014d0067014a0066014800630061005f0147005a0058005700560048004600450043001b00190017001500130011000f000c000a000600040002) (by decide +kernel) (by decide +kernel))
def z104 : Cubes := (q20xInput.drop 0)
theorem z104Ok : Solved pMidTen .small 75 34 z104 :=
  (q20xDone.slice (offset:=0) (m:=34) (by decide +kernel)).apply (z94Ok.routeTo (v:=(q20xLeft.drop 0)) (code:=0x00ee00ec00ea00e80115011301110179010e0178010c017600e600e400e300e10109010701a201a0017100df00dd00db00d900d700d300d101010100019d00cb016d016b) (by decide +kernel) (by decide +kernel)) (z94Ok.routeTo (v:=(q20xRight.drop 0)) (code:=0x00ef00ed00eb00e9011601140112017a010f01a3010d017700e700e5010b00e2010a0108010601a1017200e000de00dc00da00d800d400d20102019f019e00cc0170016c) (by decide +kernel) (by decide +kernel))
def z105 : Cubes := (q23xInput.drop 79)
theorem z105Ok : Solved pMidTen .small 75 59 z105 :=
  (q23xDone.slice (offset:=79) (m:=59) (by decide +kernel)).apply (z94Ok.routeTo (v:=(q23xLeft.drop 79)) (code:=0x01a4019a019800c9009e009d00910080012d007e01cd01cb01940074006e006d005c005b019301c8019101c601c50190018e00510050004f004e004c01c2004b01c001be004901bc00410040003d012701b701b5003b018501b30039018301b100380036000701a8017c01a600000137013501330131) (by decide +kernel) (by decide +kernel)) (z94Ok.routeTo (v:=(q23xRight.drop 79)) (code:=0x0110019b019900ca009f01300092012f012e007f012c01cc01950075006f012b005d012a01ca01c9019201c7005401c4018f00530052018d0129004d01c3018b01c101bf004a01bd01bb01ba003e012801b801b6003c018601b4003a018401b201820037000801a9017d01a7017b01a5013601340132) (by decide +kernel) (by decide +kernel))
def z106 : Cubes := (q26xInput.drop 70)
theorem z106Ok : Solved pMidTen .small 75 20 z106 :=
  (q26xDone.slice (offset:=70) (m:=20) (by decide +kernel)).apply (z94Ok.routeTo (v:=(q26xLeft.drop 70)) (code:=0x010501040141010300fe00cd008300790078003f002c0029002700260024002200210020001e001c) (by decide +kernel) (by decide +kernel)) (z94Ok.routeTo (v:=(q26xRight.drop 70)) (code:=0x0175017401420173016f016e00840152015101b901b001af01ae01ad002501ac01ab01aa001f001d) (by decide +kernel) (by decide +kernel))
def z107 : Cubes := (q29xInput.drop 101)
theorem z107Ok : Solved pMidTen .small 75 23 z107 :=
  (q29xDone.slice (offset:=101) (m:=23) (by decide +kernel)).apply (z94Ok.routeTo (v:=(q29xLeft.drop 101)) (code:=0x0122012101170169015a0070013c018a018901880187017f002d017e002b013b002a013a002801390023000d0138) (by decide +kernel) (by decide +kernel)) (z94Ok.routeTo (v:=(q29xRight.drop 101)) (code:=0x012401230118016a015b00710140013f013e018c013d0181003501800034003300320031002e0030002f01260125) (by decide +kernel) (by decide +kernel))
def z108 : Cubes := z95.append 175 z96
theorem z108Ok : Solved pMidTen .small 75 351 z108 :=
  z95Ok.append z96Ok
def z109 : Cubes := z97.append 86 z98
theorem z109Ok : Solved pMidTen .small 75 157 z109 :=
  z97Ok.append z98Ok
def z110 : Cubes := z99.append 118 z100
theorem z110Ok : Solved pMidTen .small 75 123 z110 :=
  z99Ok.append z100Ok
def z111 : Cubes := z101.append 6 z102
theorem z111Ok : Solved pMidTen .small 75 8 z111 :=
  z101Ok.append z102Ok
def z112 : Cubes := z103.append 95 z104
theorem z112Ok : Solved pMidTen .small 75 129 z112 :=
  z103Ok.append z104Ok
def z113 : Cubes := z105.append 59 z106
theorem z113Ok : Solved pMidTen .small 75 79 z113 :=
  z105Ok.append z106Ok
def z114 : Cubes := z108.append 351 z109
theorem z114Ok : Solved pMidTen .small 75 508 z114 :=
  z108Ok.append z109Ok
def z115 : Cubes := z110.append 123 z111
theorem z115Ok : Solved pMidTen .small 75 131 z115 :=
  z110Ok.append z111Ok
def z116 : Cubes := z112.append 129 z113
theorem z116Ok : Solved pMidTen .small 75 208 z116 :=
  z112Ok.append z113Ok
def z117 : Cubes := z114.append 508 z115
theorem z117Ok : Solved pMidTen .small 75 639 z117 :=
  z114Ok.append z115Ok
def z118 : Cubes := z116.append 208 z107
theorem z118Ok : Solved pMidTen .small 75 231 z118 :=
  z116Ok.append z107Ok
def z119 : Cubes := z117.append 639 z118
theorem z119Ok : Solved pMidTen .small 75 870 z119 :=
  z117Ok.append z118Ok
def z120 : Cubes := (q7xInput.drop 86)
theorem z120Ok : Solved pMidTen .small 76 90 z120 :=
  (q7xDone.slice (a:=86) (m:=90) (by decide +kernel)).of_first
def z121 : Cubes := (q8xInput.drop 0)
theorem z121Ok : Solved pMidTen .small 76 157 z121 :=
  (q8xDone.slice (a:=0) (m:=157) (by decide +kernel)).of_first
def z122 : Cubes := (q10xInput.drop 154)
theorem z122Ok : Solved pMidTen .small 76 22 z122 :=
  (q10xDone.slice (a:=154) (m:=22) (by decide +kernel)).of_first
def z123 : Cubes := (q11xInput.drop 0)
theorem z123Ok : Solved pMidTen .small 76 60 z123 :=
  (q11xDone.slice (a:=0) (m:=60) (by decide +kernel)).of_first
def z124 : Cubes := (q13xInput.drop 139)
theorem z124Ok : Solved pMidTen .small 76 37 z124 :=
  (q13xDone.slice (a:=139) (m:=37) (by decide +kernel)).of_first
def z125 : Cubes := (q14xInput.drop 0)
theorem z125Ok : Solved pMidTen .small 76 54 z125 :=
  (q14xDone.slice (a:=0) (m:=54) (by decide +kernel)).of_first
def z126 : Cubes := (q15xInput.drop 49)
theorem z126Ok : Solved pMidTen .small 76 1 z126 :=
  (q15xDone.slice (a:=49) (m:=1) (by decide +kernel)).of_first
def z127 : Cubes := (q16xInput.drop 26)
theorem z127Ok : Solved pMidTen .small 76 9 z127 :=
  (q16xDone.slice (a:=26) (m:=9) (by decide +kernel)).of_first
def z128 : Cubes := (q17xInput.drop 2)
theorem z128Ok : Solved pMidTen .small 76 10 z128 :=
  (q17xDone.slice (a:=2) (m:=10) (by decide +kernel)).of_first
def z129 : Cubes := (q18xInput.drop 0)
theorem z129Ok : Solved pMidTen .small 76 1 z129 :=
  (q18xDone.slice (a:=0) (m:=1) (by decide +kernel)).of_first
def z130 : Cubes := (q20xInput.drop 34)
theorem z130Ok : Solved pMidTen .small 76 104 z130 :=
  (q20xDone.slice (offset:=34) (m:=104) (by decide +kernel)).apply (z119Ok.routeTo (v:=(q20xLeft.drop 34)) (code:=0x01f7033a01e8034d034b01db0339033801530151014a03370116010f0362010a00e90335027c036100c500c40333027b0330032f032e032d00ac00aa027a036000940092032b02790329032703250320007d0079006f031e031d031c031b031a006b03160060005f0059021c021a0313005203110310030e030d030b004e0309004c0213004a004802110047020e00460044020b0209020702050042003f003d0037003500330031002b002a0028002700210201002001fe01fc00130275027402730272034f03050303030203010300) (by decide +kernel) (by decide +kernel)) (z119Ok.routeTo (v:=(q20xRight.drop 34)) (code:=0x01f801f601f5034e034c0171034a0349016a01520163014801590110010e010b00ea033600e500e400e300e203340332033103470346034800ad00ab0097009600950093032c0087032a032803260321007e007a007003240081032300800322007f031f0078007700760228021b0314005303120051030f0050030c004f030a004d0214004b004902120210020f020d0045020c020a0208020600430040003e0038003600340032002c02040029020300220202020001ff01fd00140350000f00060308030703060304000200010000) (by decide +kernel) (by decide +kernel))
def z131 : Cubes := (q23xInput.drop 138)
theorem z131Ok : Solved pMidTen .small 76 118 z131 :=
  (q23xDone.slice (offset:=138) (m:=118) (by decide +kernel)).apply (z119Ok.routeTo (v:=(q23xLeft.drop 138)) (code:=0x0122012001cb011d011b0270026e02d001c902cd01c602cb01c401c301c2011702c901c002c6010d010c02c101090107010501030101010000fe00fd026d00fb026b00f900f700f5026500ee026302b800e602b000e000de00dc00db026100d9025f00d700d500d300d10259025700ca00c80255025300b700b60250024f00b4024d00b2024b00a200a0009e009c009a0098023e023c023a02380236023402320230022e022c022a0082006d006c035e035c0345005a035a035903440356003b03550342035203400039002f002d033f033d033b00250023001e001a0289001702870015000d000b00090003) (by decide +kernel) (by decide +kernel)) (z119Ok.routeTo (v:=(q23xRight.drop 138)) (code:=0x01230121011f011e011c02d4026f02d302d202ce01c702cc01c501ca0119011802ca01c10114011302c502c202c00108010601040102011200ff0111036300fc026c00fa00f800f6026600ef026402b900e702b100e100df00dd00eb026200da026000d800d600d400d2025a025800cb00c90256025400c700c60252025100b5024e00b3024c00a300a1009f009d009b0099023f023d023b02390237023502330231022f022d022b0083006e0278035f035d035b005b0041027703580357003c003a03430354034103510030002e0353033e033c00260024001f001b028a001802880016000e000c000a027f) (by decide +kernel) (by decide +kernel))
def z132 : Cubes := (q24xInput.drop 0)
theorem z132Ok : Solved pMidTen .small 76 92 z132 :=
  (q24xDone.slice (offset:=0) (m:=92) (by decide +kernel)).apply (z119Ok.routeTo (v:=(q24xLeft.drop 0)) (code:=0x01b301b102ff01ae01fb01ab01a901a701a5019c019a019801960194019201f3018f018d018b0189018701ef01ee01ed01ec02fb017e017c02f4017902f302f1017601e401e3017401e2017201e002ee01de02ec01dc016d016b02e902e80166016402e601d701620161015f015d01d601d502e301d302e101d10150014f014e014c014b02db014601430141013f013d01ce01cd013901370136013501330131012f012d01cc027e012c02d7012a0271012802d501260124) (by decide +kernel) (by decide +kernel)) (z119Ok.routeTo (v:=(q24xRight.drop 0)) (code:=0x01b401b201b001af01ad01ac01aa01a801a6019d019b019901970195019301910190018e018c018a018801830182018101f101eb017f017d017b017a017802f20177017502f0018001e7017301e102ef01df02ed01dd0170016c02ea01680167016502e701d8016f016e0160015e01da01d902e502e402e201d2015801570156014d02e002dc0147014401420140013e013c013b013a013801550154013401320130012e01d0036501cf0364012b027d012902d601270125) (by decide +kernel) (by decide +kernel))
def z133 : Cubes := (q26xInput.drop 90)
theorem z133Ok : Solved pMidTen .small 76 115 z133 :=
  (q26xDone.slice (offset:=90) (m:=115) (by decide +kernel)).apply (z119Ok.routeTo (v:=(q26xLeft.drop 90)) (code:=0x01a301f9018501f202fd01f001ea01e902f702f501e5016901d4015a014902dd02d90145011a01c801bf01be011502c30269026700f402bd00f200f001bc01bb01b900e802b602b402b2025d025b00d000cf00cd02ac01b700cc00c202aa00c100bf00be00bd02a502a300bb00ba00b8024a02480247024602440242024000ae00a800a601b500a4029e00910090029a0298008e0296008d008b008900880292008600850084007b0229007300710318006a00680067006600650064022702260225005e005c0057022302220221021f021d0219021702150012001100100008000700050004) (by decide +kernel) (by decide +kernel)) (z119Ok.routeTo (v:=(q26xRight.drop 90)) (code:=0x01a401fa018602fe018402fc02fa02f902f802f601e602eb015c015b02df02de02da02d802d102cf02c802c701bd02c4026a026802bf02be00f300f102bc02bb01ba02ba02b702b502b3025e025c02af02ae00ce02ad01b801b600c302ab02a900c002a802a702a602a400bc02a200b900b1024900b000af02450243024102a100a900a702a000a5029f029d029c029b0299008f02970295008c008a0294029302910290028f007c007500740072031903170069028e028d028c028b0063006200610315005d00580224005600550220021e0054021802160286028502840283028202810280) (by decide +kernel) (by decide +kernel))
def z134 : Cubes := (q29xInput.drop 124)
theorem z134Ok : Solved pMidTen .small 76 6 z134 :=
  (q29xDone.slice (offset:=124) (m:=6) (by decide +kernel)).apply (z119Ok.routeTo (v:=(q29xLeft.drop 124)) (code:=0x019f019e01f400ec001c0019) (by decide +kernel) (by decide +kernel)) (z119Ok.routeTo (v:=(q29xRight.drop 124)) (code:=0x01a201a101a000ed0276001d) (by decide +kernel) (by decide +kernel))
def z135 : Cubes := z120.append 90 z121
theorem z135Ok : Solved pMidTen .small 76 247 z135 :=
  z120Ok.append z121Ok
def z136 : Cubes := z122.append 22 z123
theorem z136Ok : Solved pMidTen .small 76 82 z136 :=
  z122Ok.append z123Ok
def z137 : Cubes := z124.append 37 z125
theorem z137Ok : Solved pMidTen .small 76 91 z137 :=
  z124Ok.append z125Ok
def z138 : Cubes := z126.append 1 z127
theorem z138Ok : Solved pMidTen .small 76 10 z138 :=
  z126Ok.append z127Ok
def z139 : Cubes := z128.append 10 z129
theorem z139Ok : Solved pMidTen .small 76 11 z139 :=
  z128Ok.append z129Ok
def z140 : Cubes := z130.append 104 z131
theorem z140Ok : Solved pMidTen .small 76 222 z140 :=
  z130Ok.append z131Ok
def z141 : Cubes := z132.append 92 z133
theorem z141Ok : Solved pMidTen .small 76 207 z141 :=
  z132Ok.append z133Ok
def z142 : Cubes := z135.append 247 z136
theorem z142Ok : Solved pMidTen .small 76 329 z142 :=
  z135Ok.append z136Ok
def z143 : Cubes := z137.append 91 z138
theorem z143Ok : Solved pMidTen .small 76 101 z143 :=
  z137Ok.append z138Ok
def z144 : Cubes := z139.append 11 z140
theorem z144Ok : Solved pMidTen .small 76 233 z144 :=
  z139Ok.append z140Ok
def z145 : Cubes := z141.append 207 z134
theorem z145Ok : Solved pMidTen .small 76 213 z145 :=
  z141Ok.append z134Ok
def z146 : Cubes := z142.append 329 z143
theorem z146Ok : Solved pMidTen .small 76 430 z146 :=
  z142Ok.append z143Ok
def z147 : Cubes := z144.append 233 z145
theorem z147Ok : Solved pMidTen .small 76 446 z147 :=
  z144Ok.append z145Ok
def z148 : Cubes := z146.append 430 z147
theorem z148Ok : Solved pMidTen .small 76 876 z148 :=
  z146Ok.append z147Ok
def z149 : Cubes := (q8xInput.drop 157)
theorem z149Ok : Solved pMidTen .small 77 19 z149 :=
  (q8xDone.slice (a:=157) (m:=19) (by decide +kernel)).of_first
def z150 : Cubes := (q9xInput.drop 0)
theorem z150Ok : Solved pMidTen .small 77 30 z150 :=
  (q9xDone.slice (a:=0) (m:=30) (by decide +kernel)).of_first
def z151 : Cubes := (q11xInput.drop 60)
theorem z151Ok : Solved pMidTen .small 77 55 z151 :=
  (q11xDone.slice (a:=60) (m:=55) (by decide +kernel)).of_first
def z152 : Cubes := (q14xInput.drop 54)
theorem z152Ok : Solved pMidTen .small 77 9 z152 :=
  (q14xDone.slice (a:=54) (m:=9) (by decide +kernel)).of_first
def z153 : Cubes := (q15xInput.drop 50)
theorem z153Ok : Solved pMidTen .small 77 4 z153 :=
  (q15xDone.slice (a:=50) (m:=4) (by decide +kernel)).of_first
def z154 : Cubes := (q16xInput.drop 35)
theorem z154Ok : Solved pMidTen .small 77 9 z154 :=
  (q16xDone.slice (a:=35) (m:=9) (by decide +kernel)).of_first
def z155 : Cubes := (q17xInput.drop 12)
theorem z155Ok : Solved pMidTen .small 77 2 z155 :=
  (q17xDone.slice (a:=12) (m:=2) (by decide +kernel)).of_first
def z156 : Cubes := (q20xInput.drop 138)
theorem z156Ok : Solved pMidTen .small 77 69 z156 :=
  (q20xDone.slice (offset:=138) (m:=69) (by decide +kernel)).apply (z148Ok.routeTo (v:=(q20xLeft.drop 138)) (code:=0x010e010d025f025e010000ff01b4025d01b3025c01a0019f00ac00aa00a800a702520250024e024c0247024500f801b00244019701ae024301940070006e0053004a01a60240023f023e023d023c003b002e01a5023a023802340232023000160011000f014e000b000a00090008000702290006022802270226022501a4022402230003022200020001) (by decide +kernel) (by decide +kernel)) (z148Ok.routeTo (v:=(q20xRight.drop 138)) (code:=0x010f00ba027101060105010401b6027001b501a301a201a100b600ab00a9033802530251024f024d01b2024600f901b10199019801af019601950071006f006d024200490241030e030d03040303003c002f001e023b0239023502330231001700120010014f023702360018022f0015022e0014022d0013022c022b0004000e022a000d014a000c0149) (by decide +kernel) (by decide +kernel))
def z157 : Cubes := (q24xInput.drop 92)
theorem z157Ok : Solved pMidTen .small 77 164 z157 :=
  (q24xDone.slice (offset:=92) (m:=164) (by decide +kernel)).apply (z148Ok.routeTo (v:=(q24xLeft.drop 92)) (code:=0x035000bb01a80212034e034c034a03480346010801070210034403430341033f033d033c033a0103010100af00ad020d020b03370208033503330331020600a6032e009c009a032c032a009800960328019e03260203009400930323009100fe032200fc008e008d008b019d019c019a020101ff0087008500830321031f031d00820080007e007c0192031a007a0318007800760190018e018c00f7018b018a0188018601840182006c006b0069006701fc031501fa0313006500630061018101f8005f005e005c005a017f017e017c0057017b01790177017501730171016f005200510050030f01f6004d004b0048030a00460044004203080307030500370036030102ff00340032016c02fd01eb016b01680166016402fb01620161015f015d015b01590157015501520150014d014b0367036602f902f701c102f501bf02f301bd01bb01b9) (by decide +kernel) (by decide +kernel)) (z148Ok.routeTo (v:=(q24xRight.drop 92)) (code:=0x0351034f01a902130211034d034b034903470109034501a70368020f03420340033e00b1033b0339010200b000ae020e020c020a020903360334033202070330032f009d009b032d032b00990097032903270205020400950325032400920090008f00fd00fb00fa008c008a0089019b0202020000880086008401fe0320031e031c0081007f007d0193031b007b0319007900770191018f018d031700750074018901870185018300730072006a006801fd031601fb0314006600640062006001f9031201f7005d005b01800059017d00580311017a017801760174017201700056005500540310004f004e004c030c030b00470045004303090041030600380302016e030000350033016d02fe0031003001690167016502fc016302fa0160015e015c015a015801560153015101c4014c01b8000501c302f801c202f601c002f401be01bc01ba) (by decide +kernel) (by decide +kernel))
def z158 : Cubes := (q25xInput.drop 0)
theorem z158Ok : Solved pMidTen .small 77 35 z158 :=
  (q25xDone.slice (offset:=0) (m:=35) (by decide +kernel)).apply (z148Ok.routeTo (v:=(q25xLeft.drop 0)) (code:=0x00f500ef00ed00e300df00d8036400d300d1036203610129035e035c00cb00c901240122021c021b00c5035a0120011f011d0219011901ab00c1021703570356035401150352) (by decide +kernel) (by decide +kernel)) (z148Ok.routeTo (v:=(q25xRight.drop 0)) (code:=0x00f600f000ee00e400e000d9036500d400d2036300cc0360035f035d01ad00ca035b0123021d012100c600c203590358011e021a011a01ac021801aa02160215035501160353) (by decide +kernel) (by decide +kernel))
def z159 : Cubes := (q26xInput.drop 205)
theorem z159Ok : Solved pMidTen .small 77 51 z159 :=
  (q26xDone.slice (offset:=205) (m:=51) (by decide +kernel)).apply (z148Ok.routeTo (v:=(q26xLeft.drop 205)) (code:=0x0262026000a400a300a1009f0259025802560254024a024801f401f201f001ee0040003f003d0039016a01e8002c002a01e601e40028002601e201e0002401df0022002101dc01da01d901d701d50154001c001b001a001901cf01cd01cb01c901c701c50000) (by decide +kernel) (by decide +kernel)) (z148Ok.routeTo (v:=(q26xRight.drop 205)) (code:=0x0263026100a5025b00a200a0025a009e02570255024b024901f501f301f101ef01ed01ec003e003a01ea01e9002d002b01e701e50029002701e301e10025002301de01dd002001db001f01d801d601d4001d01d301d201d101d001ce01cc01ca01c801c60221) (by decide +kernel) (by decide +kernel))
def z160 : Cubes := (q27xInput.drop 0)
theorem z160Ok : Solved pMidTen .small 77 119 z160 :=
  (q27xDone.slice (offset:=0) (m:=119) (by decide +kernel)).apply (z148Ok.routeTo (v:=(q27xLeft.drop 0)) (code:=0x00f300f102f100eb00e9014700e70146014500e102ef0144014201410140013f013d00da02ec02eb013c013a01380137036b036a0135013402e802e602e500ce02e302e1013302df0131012f012e012c012b02db012a0128021e012600c702d702d502d302d1012502ce02cc02ca02c800c402c602c402c202c002be02bc02ba02b802b6011b00c002b300bf00be02af02ad02ab02a902a702a602a502a302a1029f029d029b0299029702950118011702910290028e028c028a01130287011102850110010b028300b90280027e027c027b027a027802760274010a0272026e00b5026b00b3026a026802660264) (by decide +kernel) (by decide +kernel)) (z148Ok.routeTo (v:=(q27xRight.drop 0)) (code:=0x00f400f202f200ec00ea014800e800e600e500e202f000de014300dd02ee00dc013e00db02ed00d702ea013b0139022000d600d50136036902e902e700d000cf02e402e202e000cd0132013002de012d02dd02dc02da02d9021f012700c802d802d602d402d202d002cf02cd02cb02c902c700c302c502c302c102bf02bd02bb02b902b7011c02b502b402b202b102b002ae02ac02aa02a800bd00bc02a402a202a0029e029c029a029802960294029302920114028f028d028b02890288011202860214010c028402820281027f027d00b800b7027902770275027301b7026f026d026c00b400b2026902670265) (by decide +kernel) (by decide +kernel))
def z161 : Cubes := z149.append 19 z150
theorem z161Ok : Solved pMidTen .small 77 49 z161 :=
  z149Ok.append z150Ok
def z162 : Cubes := z151.append 55 z152
theorem z162Ok : Solved pMidTen .small 77 64 z162 :=
  z151Ok.append z152Ok
def z163 : Cubes := z153.append 4 z154
theorem z163Ok : Solved pMidTen .small 77 13 z163 :=
  z153Ok.append z154Ok
def z164 : Cubes := z155.append 2 z156
theorem z164Ok : Solved pMidTen .small 77 71 z164 :=
  z155Ok.append z156Ok
def z165 : Cubes := z157.append 164 z158
theorem z165Ok : Solved pMidTen .small 77 199 z165 :=
  z157Ok.append z158Ok
def z166 : Cubes := z159.append 51 z160
theorem z166Ok : Solved pMidTen .small 77 170 z166 :=
  z159Ok.append z160Ok
def z167 : Cubes := z161.append 49 z162
theorem z167Ok : Solved pMidTen .small 77 113 z167 :=
  z161Ok.append z162Ok
def z168 : Cubes := z163.append 13 z164
theorem z168Ok : Solved pMidTen .small 77 84 z168 :=
  z163Ok.append z164Ok
def z169 : Cubes := z165.append 199 z166
theorem z169Ok : Solved pMidTen .small 77 369 z169 :=
  z165Ok.append z166Ok
def z170 : Cubes := z167.append 113 z168
theorem z170Ok : Solved pMidTen .small 77 197 z170 :=
  z167Ok.append z168Ok
def z171 : Cubes := z170.append 197 z169
theorem z171Ok : Solved pMidTen .small 77 566 z171 :=
  z170Ok.append z169Ok
def z172 : Cubes := (q9xInput.drop 30)
theorem z172Ok : Solved pMidTen .small 78 9 z172 :=
  (q9xDone.slice (a:=30) (m:=9) (by decide +kernel)).of_first
def z173 : Cubes := (q11xInput.drop 115)
theorem z173Ok : Solved pMidTen .small 78 28 z173 :=
  (q11xDone.slice (a:=115) (m:=28) (by decide +kernel)).of_first
def z174 : Cubes := (q14xInput.drop 63)
theorem z174Ok : Solved pMidTen .small 78 5 z174 :=
  (q14xDone.slice (a:=63) (m:=5) (by decide +kernel)).of_first
def z175 : Cubes := (q17xInput.drop 14)
theorem z175Ok : Solved pMidTen .small 78 1 z175 :=
  (q17xDone.slice (a:=14) (m:=1) (by decide +kernel)).of_first
def z176 : Cubes := (q20xInput.drop 207)
theorem z176Ok : Solved pMidTen .small 78 49 z176 :=
  (q20xDone.slice (offset:=207) (m:=49) (by decide +kernel)).apply (z171Ok.routeTo (v:=(q20xLeft.drop 207)) (code:=0x010e010d010c010b010a010901080107010601050104010301020101010000ff00fe00fd00fc00fb00fa00f9000c00f600f400f200f000ee00ec00ea00e800e600e400e200dc00da00d800d600050074007300720071008600cb00c900c700c600c5) (by decide +kernel) (by decide +kernel)) (z171Ok.routeTo (v:=(q20xRight.drop 207)) (code:=0x0129012801270126012501240123012201210120011f011e011d011c011b011a01190118011701160115006c00f800f700f500f300f100ef00ed00eb00e900e700e500e300dd00db00d900d7000600cf0003000200ce00cd00cc00ca00c8018c0000) (by decide +kernel) (by decide +kernel))
def z177 : Cubes := (q21xInput.drop 0)
theorem z177Ok : Solved pMidTen .small 78 155 z177 :=
  (q21xDone.slice (offset:=0) (m:=155) (by decide +kernel)).apply (z171Ok.routeTo (v:=(q21xLeft.drop 0)) (code:=0x0027002600250024018b0066006500640022023400620020001e0189023302310230022e005e005c005a001c02260225001b02240186022302220221022000540185021f00530052007d0018021c021a00160014018302180216021402120211020f020e004d0181020c004b01800049017f017e0047020800440013017701fd01fc017601fb01fa01f901f801f701f6017501740173003e01f501f401f3003d007c016e01f101ef016c016b01ec01ea01e801e601e401e201e001de01dd01dc016901d901d701d60168016701d30035007b015d015c01c6015b015a01c501c401c301c201c101c001bf01be015901bd01580157015601550154003201530152014e014c014a014801bb01b901b701b50146014401420140013e013c013a0138013601350133013101b301140113011201110110010f) (by decide +kernel) (by decide +kernel)) (z171Ok.routeTo (v:=(q21xRight.drop 0)) (code:=0x002e002d002c002b0067002a002900280023023500630021001f018a006102320060022f005f005d005b001d022d00590188022c0187022b022a0229022800580227005700560055001a0019021d021b001700150184021902170215021300500210004f004e0182020d004c020b004a020a0209004800460045017d017c02070206020502040203020202010200017b0043017a0042004101ff01fe0040003f0170016f01f201f0016d01ee01ed01eb01e901e701e501e301e101df016a003a01db01da01d8003901d501d40036007f0166016501d201d1016401d001cf01ce01cd01cc01cb01ca01c901c8016301c7016201610160015f015e003400330012014f014d014b014901bc01ba01b801b60147014501430141013f013d013b0139013700310134013201b4000e012e012d012c012b012a) (by decide +kernel) (by decide +kernel))
def z178 : Cubes := (q25xInput.drop 35)
theorem z178Ok : Solved pMidTen .small 78 46 z178 :=
  (q25xDone.slice (offset:=35) (m:=46) (by decide +kernel)).apply (z171Ok.routeTo (v:=(q25xLeft.drop 35)) (code:=0x006f002f021e00b800b700b5000f000d00a600a5007601b200a201b000a001ae009e01ac01ab01aa006a0009000701a901a701a501a301a1019f019d019b01990197009b019500990193009701910095018f00930069018d00010068) (by decide +kernel) (by decide +kernel)) (z171Ok.routeTo (v:=(q25xRight.drop 35)) (code:=0x0070003000510011007a00b60010007900a70078007700a400a301b100a101af009f01ad009d000b006b000a0008009c01a801a601a401a201a0019e019c019a019800750196009a0194009801920096019000940092018e00810080) (by decide +kernel) (by decide +kernel))
def z179 : Cubes := (q27xInput.drop 119)
theorem z179Ok : Solved pMidTen .small 78 33 z179 :=
  (q27xDone.slice (offset:=119) (m:=33) (by decide +kernel)).apply (z171Ok.routeTo (v:=(q27xLeft.drop 119)) (code:=0x01780171003b0038003700c100bf00bd00bb006e00b9015000b300b100af00ad00ab00a9006d012f00e000de00d400d200d00004008f008d008b0089008700840082) (by decide +kernel) (by decide +kernel)) (z171Ok.routeTo (v:=(q27xRight.drop 119)) (code:=0x01790172003c00c400c300c200c000be00bc00ba007e015100b400b200b000ae00ac00aa00a8013000e100df00d500d300d100910090008e008c008a008800850083) (by decide +kernel) (by decide +kernel))
def z180 : Cubes := z172.append 9 z173
theorem z180Ok : Solved pMidTen .small 78 37 z180 :=
  z172Ok.append z173Ok
def z181 : Cubes := z174.append 5 z175
theorem z181Ok : Solved pMidTen .small 78 6 z181 :=
  z174Ok.append z175Ok
def z182 : Cubes := z176.append 49 z177
theorem z182Ok : Solved pMidTen .small 78 204 z182 :=
  z176Ok.append z177Ok
def z183 : Cubes := z178.append 46 z179
theorem z183Ok : Solved pMidTen .small 78 79 z183 :=
  z178Ok.append z179Ok
def z184 : Cubes := z180.append 37 z181
theorem z184Ok : Solved pMidTen .small 78 43 z184 :=
  z180Ok.append z181Ok
def z185 : Cubes := z182.append 204 z183
theorem z185Ok : Solved pMidTen .small 78 283 z185 :=
  z182Ok.append z183Ok
def z186 : Cubes := z184.append 43 z185
theorem z186Ok : Solved pMidTen .small 78 326 z186 :=
  z184Ok.append z185Ok
def z187 : Cubes := (q9xInput.drop 39)
theorem z187Ok : Solved pMidTen .small 79 2 z187 :=
  (q9xDone.slice (a:=39) (m:=2) (by decide +kernel)).of_first
def z188 : Cubes := (q11xInput.drop 143)
theorem z188Ok : Solved pMidTen .small 79 15 z188 :=
  (q11xDone.slice (a:=143) (m:=15) (by decide +kernel)).of_first
def z189 : Cubes := (q14xInput.drop 68)
theorem z189Ok : Solved pMidTen .small 79 2 z189 :=
  (q14xDone.slice (a:=68) (m:=2) (by decide +kernel)).of_first
def z190 : Cubes := (q15xInput.drop 54)
theorem z190Ok : Solved pMidTen .small 79 1 z190 :=
  (q15xDone.slice (a:=54) (m:=1) (by decide +kernel)).of_first
def z191 : Cubes := (q16xInput.drop 44)
theorem z191Ok : Solved pMidTen .small 79 1 z191 :=
  (q16xDone.slice (a:=44) (m:=1) (by decide +kernel)).of_first
def z192 : Cubes := (q17xInput.drop 15)
theorem z192Ok : Solved pMidTen .small 79 1 z192 :=
  (q17xDone.slice (a:=15) (m:=1) (by decide +kernel)).of_first
def z193 : Cubes := (q18xInput.drop 1)
theorem z193Ok : Solved pMidTen .small 79 1 z193 :=
  (q18xDone.slice (a:=1) (m:=1) (by decide +kernel)).of_first
def z194 : Cubes := (q21xInput.drop 155)
theorem z194Ok : Solved pMidTen .small 79 30 z194 :=
  (q21xDone.slice (offset:=155) (m:=30) (by decide +kernel)).apply (z186Ok.routeTo (v:=(q21xLeft.drop 155)) (code:=0x0028012301220011000e014401430120011f011d011c011a011801160114011201110110010301020101010000ff00fe00fd00fc00fb00fa00f9012d) (by decide +kernel) (by decide +kernel)) (z186Ok.routeTo (v:=(q21xRight.drop 155)) (code:=0x0029000800170016000f0145000d0121013a011e0132011b011901170115011301310130010d010c010b010a01090108010701060105012f0104012e) (by decide +kernel) (by decide +kernel))
def z195 : Cubes := (q25xInput.drop 81)
theorem z195Ok : Solved pMidTen .small 79 92 z195 :=
  (q25xDone.slice (offset:=81) (m:=92) (by decide +kernel)).apply (z186Ok.routeTo (v:=(q25xLeft.drop 81)) (code:=0x002a0023002100f400f300f1002000ef00eb00ea00e800e600e5001f001e001d001b00e2001800de00dd00db00d900d8001500d400d300ce00cd00cb00c900c800c700c5001000c000bf00bd00bb00ba00b800b600b400b200b000ae00a900a700a500a300a1009f009d009b009900970095009300910141000b000a008d008b00890087008500830081007f013f013d013c00250071006f0138013701350133000300010035012b0033012900310127002f0125002d002b) (by decide +kernel) (by decide +kernel)) (z186Ok.routeTo (v:=(q25xRight.drop 81)) (code:=0x002700240022000700f600f200f000f5000600ee00e900e700ed00ec00e400e3001c001a0019000500e100dc00da00e000df00d600d500d200d100cc00ca00d000cf00c600c400c300c200be00bc00c100b900b700b500b300b100af00aa00a800a600a400a200a0009e009c009a009800960094009201420090008f008e008c008a008800860084008200800140013e0009013b007200700139006201360134000400020000012c0034012a0032012800300126002e002c) (by decide +kernel) (by decide +kernel))
def z196 : Cubes := (q27xInput.drop 152)
theorem z196Ok : Solved pMidTen .small 79 41 z196 :=
  (q27xDone.slice (offset:=152) (m:=41) (by decide +kernel)).apply (z186Ok.routeTo (v:=(q27xLeft.drop 152)) (code:=0x00260014001200ac000c007d007b0079007700750073006d006b00690067006500630060005e005c005a00580056005400520050004e004c004a00480046004400420040003e003c003a00380036010e00f7) (by decide +kernel) (by decide +kernel)) (z186Ok.routeTo (v:=(q27xRight.drop 152)) (code:=0x012400d7001300ad00ab007e007c007a007800760074006e006c006a0068006600640061005f005d005b00590057005500530051004f004d004b00490047004500430041003f003d003b00390037010f00f8) (by decide +kernel) (by decide +kernel))
def z197 : Cubes := z187.append 2 z188
theorem z197Ok : Solved pMidTen .small 79 17 z197 :=
  z187Ok.append z188Ok
def z198 : Cubes := z189.append 2 z190
theorem z198Ok : Solved pMidTen .small 79 3 z198 :=
  z189Ok.append z190Ok
def z199 : Cubes := z191.append 1 z192
theorem z199Ok : Solved pMidTen .small 79 2 z199 :=
  z191Ok.append z192Ok
def z200 : Cubes := z193.append 1 z194
theorem z200Ok : Solved pMidTen .small 79 31 z200 :=
  z193Ok.append z194Ok
def z201 : Cubes := z195.append 92 z196
theorem z201Ok : Solved pMidTen .small 79 133 z201 :=
  z195Ok.append z196Ok
def z202 : Cubes := z197.append 17 z198
theorem z202Ok : Solved pMidTen .small 79 20 z202 :=
  z197Ok.append z198Ok
def z203 : Cubes := z199.append 2 z200
theorem z203Ok : Solved pMidTen .small 79 33 z203 :=
  z199Ok.append z200Ok
def z204 : Cubes := z202.append 20 z203
theorem z204Ok : Solved pMidTen .small 79 53 z204 :=
  z202Ok.append z203Ok
def z205 : Cubes := z204.append 53 z201
theorem z205Ok : Solved pMidTen .small 79 186 z205 :=
  z204Ok.append z201Ok
def z206 : Cubes := (q11xInput.drop 158)
theorem z206Ok : Solved pMidTen .small 80 16 z206 :=
  (q11xDone.slice (a:=158) (m:=16) (by decide +kernel)).of_first
def z207 : Cubes := (q14xInput.drop 70)
theorem z207Ok : Solved pMidTen .small 80 7 z207 :=
  (q14xDone.slice (a:=70) (m:=7) (by decide +kernel)).of_first
def z208 : Cubes := (q16xInput.drop 45)
theorem z208Ok : Solved pMidTen .small 80 1 z208 :=
  (q16xDone.slice (a:=45) (m:=1) (by decide +kernel)).of_first
def z209 : Cubes := (q17xInput.drop 16)
theorem z209Ok : Solved pMidTen .small 80 4 z209 :=
  (q17xDone.slice (a:=16) (m:=4) (by decide +kernel)).of_first
def z210 : Cubes := (q18xInput.drop 2)
theorem z210Ok : Solved pMidTen .small 80 1 z210 :=
  (q18xDone.slice (a:=2) (m:=1) (by decide +kernel)).of_first
def z211 : Cubes := (q21xInput.drop 185)
theorem z211Ok : Solved pMidTen .small 80 16 z211 :=
  (q21xDone.slice (offset:=185) (m:=16) (by decide +kernel)).apply (z205Ok.routeTo (v:=(q21xLeft.drop 185)) (code:=0x00b90056005500440043004200410001003f00130016003c003a003800360035) (by decide +kernel) (by decide +kernel)) (z205Ok.routeTo (v:=(q21xRight.drop 185)) (code:=0x0011002f002e004a004900480047004000920000003e003d003b003900370091) (by decide +kernel) (by decide +kernel))
def z212 : Cubes := (q25xInput.drop 173)
theorem z212Ok : Solved pMidTen .small 80 31 z212 :=
  (q25xDone.slice (offset:=173) (m:=31) (by decide +kernel)).apply (z205Ok.routeTo (v:=(q25xLeft.drop 173)) (code:=0x00090008000600b50004000200b300b1002c00af00ad00ab00a9002a00a700a500a300a1009f009d009b0029009900270097002500950023009300190017) (by decide +kernel) (by decide +kernel)) (z205Ok.routeTo (v:=(q25xRight.drop 173)) (code:=0x00b800b7003000b60005000300b400b2002d00b000ae00ac00aa002b00a800a600a400a200a0009e009c0014009a002800980026009600240094001a0018) (by decide +kernel) (by decide +kernel))
def z213 : Cubes := (q27xInput.drop 193)
theorem z213Ok : Solved pMidTen .small 80 46 z213 :=
  (q27xDone.slice (offset:=193) (m:=46) (by decide +kernel)).apply (z205Ok.routeTo (v:=(q27xLeft.drop 193)) (code:=0x00120015000f008e000e008c008a000d000b008700850083000a0080007e007c007a007800760031007400720070006e006c006a00070067006500630061005f005d005b0059005700530051004f004d004b00450021001f001d001b) (by decide +kernel) (by decide +kernel)) (z205Ok.routeTo (v:=(q27xRight.drop 193)) (code:=0x003400900010008f0033008d008b0089000c00880086008400820081007f007d007b007900770032007500730071006f006d006b006900680066006400620060005e005c005a0058005400520050004e004c004600220020001e001c) (by decide +kernel) (by decide +kernel))
def z214 : Cubes := z206.append 16 z207
theorem z214Ok : Solved pMidTen .small 80 23 z214 :=
  z206Ok.append z207Ok
def z215 : Cubes := z208.append 1 z209
theorem z215Ok : Solved pMidTen .small 80 5 z215 :=
  z208Ok.append z209Ok
def z216 : Cubes := z210.append 1 z211
theorem z216Ok : Solved pMidTen .small 80 17 z216 :=
  z210Ok.append z211Ok
def z217 : Cubes := z212.append 31 z213
theorem z217Ok : Solved pMidTen .small 80 77 z217 :=
  z212Ok.append z213Ok
def z218 : Cubes := z214.append 23 z215
theorem z218Ok : Solved pMidTen .small 80 28 z218 :=
  z214Ok.append z215Ok
def z219 : Cubes := z216.append 17 z217
theorem z219Ok : Solved pMidTen .small 80 94 z219 :=
  z216Ok.append z217Ok
def z220 : Cubes := z218.append 28 z219
theorem z220Ok : Solved pMidTen .small 80 122 z220 :=
  z218Ok.append z219Ok
def z221 : Cubes := (q11xInput.drop 174)
theorem z221Ok : Solved pMidTen .small 81 2 z221 :=
  (q11xDone.slice (a:=174) (m:=2) (by decide +kernel)).of_first
def z222 : Cubes := (q12xInput.drop 0)
theorem z222Ok : Solved pMidTen .small 81 1 z222 :=
  (q12xDone.slice (a:=0) (m:=1) (by decide +kernel)).of_first
def z223 : Cubes := (q17xInput.drop 20)
theorem z223Ok : Solved pMidTen .small 81 4 z223 :=
  (q17xDone.slice (a:=20) (m:=4) (by decide +kernel)).of_first
def z224 : Cubes := (q21xInput.drop 201)
theorem z224Ok : Solved pMidTen .small 81 41 z224 :=
  (q21xDone.slice (offset:=201) (m:=41) (by decide +kernel)).apply (z220Ok.routeTo (v:=(q21xLeft.drop 201)) (code:=0x000a0009000800070070006f006e006d006c0002006b0001006500640063006200610060005f0049005a00590058005700560055004600430042005000410040003f0036003500340033003200310030002f) (by decide +kernel) (by decide +kernel)) (z220Ok.routeTo (v:=(q21xRight.drop 201)) (code:=0x0019000d000c001800740073007200060071000400050003006a00690068004b00670066004a0000005e005d005c0048005b00470017005400530052005100450044003e003d003c003b003a003900380037) (by decide +kernel) (by decide +kernel))
def z225 : Cubes := (q25xInput.drop 204)
theorem z225Ok : Solved pMidTen .small 81 16 z225 :=
  (q25xDone.slice (offset:=204) (m:=16) (by decide +kernel)).apply (z220Ok.routeTo (v:=(q25xLeft.drop 204)) (code:=0x001500130011001b001a0078000e0076000b0024004e004c00230021001f001d) (by decide +kernel) (by decide +kernel)) (z220Ok.routeTo (v:=(q25xRight.drop 204)) (code:=0x0016001400120010000f00790077002c00750025004f004d001c00220020001e) (by decide +kernel) (by decide +kernel))
def z226 : Cubes := (q27xInput.drop 239)
theorem z226Ok : Solved pMidTen .small 81 4 z226 :=
  (q27xDone.slice (offset:=239) (m:=4) (by decide +kernel)).apply (z220Ok.routeTo (v:=(q27xLeft.drop 239)) (code:=0x002a00280026002d) (by decide +kernel) (by decide +kernel)) (z220Ok.routeTo (v:=(q27xRight.drop 239)) (code:=0x002b00290027002e) (by decide +kernel) (by decide +kernel))
def z227 : Cubes := z221.append 2 z222
theorem z227Ok : Solved pMidTen .small 81 3 z227 :=
  z221Ok.append z222Ok
def z228 : Cubes := z223.append 4 z224
theorem z228Ok : Solved pMidTen .small 81 45 z228 :=
  z223Ok.append z224Ok
def z229 : Cubes := z225.append 16 z226
theorem z229Ok : Solved pMidTen .small 81 20 z229 :=
  z225Ok.append z226Ok
def z230 : Cubes := z227.append 3 z228
theorem z230Ok : Solved pMidTen .small 81 48 z230 :=
  z227Ok.append z228Ok
def z231 : Cubes := z230.append 48 z229
theorem z231Ok : Solved pMidTen .small 81 68 z231 :=
  z230Ok.append z229Ok
def z232 : Cubes := (q12xInput.drop 1)
theorem z232Ok : Solved pMidTen .small 82 1 z232 :=
  (q12xDone.slice (a:=1) (m:=1) (by decide +kernel)).of_first
def z233 : Cubes := (q14xInput.drop 77)
theorem z233Ok : Solved pMidTen .small 82 1 z233 :=
  (q14xDone.slice (a:=77) (m:=1) (by decide +kernel)).of_first
def z234 : Cubes := (q17xInput.drop 24)
theorem z234Ok : Solved pMidTen .small 82 2 z234 :=
  (q17xDone.slice (a:=24) (m:=2) (by decide +kernel)).of_first
def z235 : Cubes := (q21xInput.drop 242)
theorem z235Ok : Solved pMidTen .small 82 11 z235 :=
  (q21xDone.slice (offset:=242) (m:=11) (by decide +kernel)).apply (z231Ok.routeTo (v:=(q21xLeft.drop 242)) (code:=0x0005003e0003003c003b003800370033003200310030) (by decide +kernel) (by decide +kernel)) (z231Ok.routeTo (v:=(q21xRight.drop 242)) (code:=0x0006003f0004003d0002003a00390036003500340040) (by decide +kernel) (by decide +kernel))
def z236 : Cubes := (q25xInput.drop 220)
theorem z236Ok : Solved pMidTen .small 82 19 z236 :=
  (q25xDone.slice (offset:=220) (m:=19) (by decide +kernel)).apply (z231Ok.routeTo (v:=(q25xLeft.drop 220)) (code:=0x0000002e002c002a00280025002400220020001e001c001a00180043001500130011000f0041) (by decide +kernel) (by decide +kernel)) (z231Ok.routeTo (v:=(q25xRight.drop 220)) (code:=0x0001002f002d002b00290027002600230021001f001d001b0019001700160014001200100042) (by decide +kernel) (by decide +kernel))
def z237 : Cubes := (q27xInput.drop 243)
theorem z237Ok : Solved pMidTen .small 82 4 z237 :=
  (q27xDone.slice (offset:=243) (m:=4) (by decide +kernel)).apply (z231Ok.routeTo (v:=(q27xLeft.drop 243)) (code:=0x000d000b00090007) (by decide +kernel) (by decide +kernel)) (z231Ok.routeTo (v:=(q27xRight.drop 243)) (code:=0x000e000c000a0008) (by decide +kernel) (by decide +kernel))
def z238 : Cubes := z232.append 1 z233
theorem z238Ok : Solved pMidTen .small 82 2 z238 :=
  z232Ok.append z233Ok
def z239 : Cubes := z234.append 2 z235
theorem z239Ok : Solved pMidTen .small 82 13 z239 :=
  z234Ok.append z235Ok
def z240 : Cubes := z236.append 19 z237
theorem z240Ok : Solved pMidTen .small 82 23 z240 :=
  z236Ok.append z237Ok
def z241 : Cubes := z238.append 2 z239
theorem z241Ok : Solved pMidTen .small 82 15 z241 :=
  z238Ok.append z239Ok
def z242 : Cubes := z241.append 15 z240
theorem z242Ok : Solved pMidTen .small 82 38 z242 :=
  z241Ok.append z240Ok
def z243 : Cubes := (q12xInput.drop 2)
theorem z243Ok : Solved pMidTen .small 83 1 z243 :=
  (q12xDone.slice (a:=2) (m:=1) (by decide +kernel)).of_first
def z244 : Cubes := (q17xInput.drop 26)
theorem z244Ok : Solved pMidTen .small 83 4 z244 :=
  (q17xDone.slice (a:=26) (m:=4) (by decide +kernel)).of_first
def z245 : Cubes := (q21xInput.drop 253)
theorem z245Ok : Solved pMidTen .small 83 2 z245 :=
  (q21xDone.slice (offset:=253) (m:=2) (by decide +kernel)).apply (z242Ok.routeTo (v:=(q21xLeft.drop 253)) (code:=0x0010000f) (by decide +kernel) (by decide +kernel)) (z242Ok.routeTo (v:=(q21xRight.drop 253)) (code:=0x00140013) (by decide +kernel) (by decide +kernel))
def z246 : Cubes := (q25xInput.drop 239)
theorem z246Ok : Solved pMidTen .small 83 4 z246 :=
  (q25xDone.slice (offset:=239) (m:=4) (by decide +kernel)).apply (z242Ok.routeTo (v:=(q25xLeft.drop 239)) (code:=0x0024002200060004) (by decide +kernel) (by decide +kernel)) (z242Ok.routeTo (v:=(q25xRight.drop 239)) (code:=0x0025002300070005) (by decide +kernel) (by decide +kernel))
def z247 : Cubes := (q27xInput.drop 247)
theorem z247Ok : Solved pMidTen .small 83 9 z247 :=
  (q27xDone.slice (offset:=247) (m:=9) (by decide +kernel)).apply (z242Ok.routeTo (v:=(q27xLeft.drop 247)) (code:=0x00210008001f001d001b0019001700150011) (by decide +kernel) (by decide +kernel)) (z242Ok.routeTo (v:=(q27xRight.drop 247)) (code:=0x000000090020001e001c001a001800160012) (by decide +kernel) (by decide +kernel))
def z248 : Cubes := (q28xInput.drop 0)
theorem z248Ok : Solved pMidTen .small 83 4 z248 :=
  (q28xDone.slice (offset:=0) (m:=4) (by decide +kernel)).apply (z242Ok.routeTo (v:=(q28xLeft.drop 0)) (code:=0x00010002000c000a) (by decide +kernel) (by decide +kernel)) (z242Ok.routeTo (v:=(q28xRight.drop 0)) (code:=0x0003000e000d000b) (by decide +kernel) (by decide +kernel))
def z249 : Cubes := z243.append 1 z244
theorem z249Ok : Solved pMidTen .small 83 5 z249 :=
  z243Ok.append z244Ok
def z250 : Cubes := z245.append 2 z246
theorem z250Ok : Solved pMidTen .small 83 6 z250 :=
  z245Ok.append z246Ok
def z251 : Cubes := z247.append 9 z248
theorem z251Ok : Solved pMidTen .small 83 13 z251 :=
  z247Ok.append z248Ok
def z252 : Cubes := z249.append 5 z250
theorem z252Ok : Solved pMidTen .small 83 11 z252 :=
  z249Ok.append z250Ok
def z253 : Cubes := z252.append 11 z251
theorem z253Ok : Solved pMidTen .small 83 24 z253 :=
  z252Ok.append z251Ok
def z254 : Cubes := (q21xInput.drop 255)
theorem z254Ok : Solved pMidTen .small 84 1 z254 :=
  (q21xDone.slice (offset:=255) (m:=1) (by decide +kernel)).apply (z253Ok.routeTo (v:=(q21xLeft.drop 255)) (code:=0x0007) (by decide +kernel) (by decide +kernel)) (z253Ok.routeTo (v:=(q21xRight.drop 255)) (code:=0x0009) (by decide +kernel) (by decide +kernel))
def z255 : Cubes := (q22xInput.drop 0)
theorem z255Ok : Solved pMidTen .small 84 4 z255 :=
  (q22xDone.slice (offset:=0) (m:=4) (by decide +kernel)).apply (z253Ok.routeTo (v:=(q22xLeft.drop 0)) (code:=0x000e000d000b0008) (by decide +kernel) (by decide +kernel)) (z253Ok.routeTo (v:=(q22xRight.drop 0)) (code:=0x0010000f000c000a) (by decide +kernel) (by decide +kernel))
def z256 : Cubes := (q25xInput.drop 243)
theorem z256Ok : Solved pMidTen .small 84 6 z256 :=
  (q25xDone.slice (offset:=243) (m:=6) (by decide +kernel)).apply (z253Ok.routeTo (v:=(q25xLeft.drop 243)) (code:=0x000300020001000000130011) (by decide +kernel) (by decide +kernel)) (z253Ok.routeTo (v:=(q25xRight.drop 243)) (code:=0x000400170016001500140012) (by decide +kernel) (by decide +kernel))
def z257 : Cubes := (q28xInput.drop 4)
theorem z257Ok : Solved pMidTen .small 84 1 z257 :=
  (q28xDone.slice (offset:=4) (m:=1) (by decide +kernel)).apply (z253Ok.routeTo (v:=(q28xLeft.drop 4)) (code:=0x0005) (by decide +kernel) (by decide +kernel)) (z253Ok.routeTo (v:=(q28xRight.drop 4)) (code:=0x0006) (by decide +kernel) (by decide +kernel))
def z258 : Cubes := z254.append 1 z255
theorem z258Ok : Solved pMidTen .small 84 5 z258 :=
  z254Ok.append z255Ok
def z259 : Cubes := z256.append 6 z257
theorem z259Ok : Solved pMidTen .small 84 7 z259 :=
  z256Ok.append z257Ok
def z260 : Cubes := z258.append 5 z259
theorem z260Ok : Solved pMidTen .small 84 12 z260 :=
  z258Ok.append z259Ok
def z261 : Cubes := (q12xInput.drop 3)
theorem z261Ok : Solved pMidTen .small 85 1 z261 :=
  (q12xDone.slice (a:=3) (m:=1) (by decide +kernel)).of_first
def z262 : Cubes := (q17xInput.drop 30)
theorem z262Ok : Solved pMidTen .small 85 1 z262 :=
  (q17xDone.slice (a:=30) (m:=1) (by decide +kernel)).of_first
def z263 : Cubes := (q22xInput.drop 4)
theorem z263Ok : Solved pMidTen .small 85 3 z263 :=
  (q22xDone.slice (offset:=4) (m:=3) (by decide +kernel)).apply (z260Ok.routeTo (v:=(q22xLeft.drop 4)) (code:=0x000900070005) (by decide +kernel) (by decide +kernel)) (z260Ok.routeTo (v:=(q22xRight.drop 4)) (code:=0x000a00080006) (by decide +kernel) (by decide +kernel))
def z264 : Cubes := (q25xInput.drop 249)
theorem z264Ok : Solved pMidTen .small 85 3 z264 :=
  (q25xDone.slice (offset:=249) (m:=3) (by decide +kernel)).apply (z260Ok.routeTo (v:=(q25xLeft.drop 249)) (code:=0x0003000b0000) (by decide +kernel) (by decide +kernel)) (z260Ok.routeTo (v:=(q25xRight.drop 249)) (code:=0x000400020001) (by decide +kernel) (by decide +kernel))
def z265 : Cubes := z261.append 1 z262
theorem z265Ok : Solved pMidTen .small 85 2 z265 :=
  z261Ok.append z262Ok
def z266 : Cubes := z263.append 3 z264
theorem z266Ok : Solved pMidTen .small 85 6 z266 :=
  z263Ok.append z264Ok
def z267 : Cubes := z265.append 2 z266
theorem z267Ok : Solved pMidTen .small 85 8 z267 :=
  z265Ok.append z266Ok
def z268 : Cubes := (q22xInput.drop 7)
theorem z268Ok : Solved pMidTen .small 86 4 z268 :=
  (q22xDone.slice (offset:=7) (m:=4) (by decide +kernel)).apply (z267Ok.routeTo (v:=(q22xLeft.drop 7)) (code:=0x0000000300070005) (by decide +kernel) (by decide +kernel)) (z267Ok.routeTo (v:=(q22xRight.drop 7)) (code:=0x0001000400020006) (by decide +kernel) (by decide +kernel))
def z269 : Cubes := (q17xInput.drop 31)
theorem z269Ok : Solved pMidTen .small 87 2 z269 :=
  (q17xDone.slice (a:=31) (m:=2) (by decide +kernel)).of_first
def z270 : Cubes := (q22xInput.drop 11)
theorem z270Ok : Solved pMidTen .small 87 2 z270 :=
  (q22xDone.slice (offset:=11) (m:=2) (by decide +kernel)).apply (z268Ok.routeTo (v:=(q22xLeft.drop 11)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z268Ok.routeTo (v:=(q22xRight.drop 11)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z271 : Cubes := z269.append 2 z270
theorem z271Ok : Solved pMidTen .small 87 4 z271 :=
  z269Ok.append z270Ok
def z272 : Cubes := (q22xInput.drop 13)
theorem z272Ok : Solved pMidTen .small 88 2 z272 :=
  (q22xDone.slice (offset:=13) (m:=2) (by decide +kernel)).apply (z271Ok.routeTo (v:=(q22xLeft.drop 13)) (code:=0x00000002) (by decide +kernel) (by decide +kernel)) (z271Ok.routeTo (v:=(q22xRight.drop 13)) (code:=0x00010003) (by decide +kernel) (by decide +kernel))
def z273 : Cubes := (q17xInput.drop 33)
theorem z273Ok : Solved pMidTen .small 89 1 z273 :=
  (q17xDone.slice (a:=33) (m:=1) (by decide +kernel)).of_first
def z274 : Cubes := (q22xInput.drop 15)
theorem z274Ok : Solved pMidTen .small 89 1 z274 :=
  (q22xDone.slice (offset:=15) (m:=1) (by decide +kernel)).apply (z272Ok.routeTo (v:=(q22xLeft.drop 15)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z272Ok.routeTo (v:=(q22xRight.drop 15)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z275 : Cubes := z273.append 1 z274
theorem z275Ok : Solved pMidTen .small 89 2 z275 :=
  z273Ok.append z274Ok
def z276 : Cubes := (q22xInput.drop 16)
theorem z276Ok : Solved pMidTen .small 90 1 z276 :=
  (q22xDone.slice (offset:=16) (m:=1) (by decide +kernel)).apply (z275Ok.routeTo (v:=(q22xLeft.drop 16)) (code:=0x0001) (by decide +kernel) (by decide +kernel)) (z275Ok.routeTo (v:=(q22xRight.drop 16)) (code:=0x0000) (by decide +kernel) (by decide +kernel))
theorem complete : search make pMidTen .small (start pMidTen .small) 90 = none :=
  z276Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenMidTenSmall
