import FreeOrder.FullInfo.EightSmall.B0001
import FreeOrder.FullInfo.EightSmall.B0002
import FreeOrder.FullInfo.EightSmall.B0003
import FreeOrder.FullInfo.EightSmall.B0004
import FreeOrder.FullInfo.EightSmall.B0005
import FreeOrder.FullInfo.EightSmall.B0006
import FreeOrder.FullInfo.EightSmall.B0007
import FreeOrder.FullInfo.EightSmall.B0008
import FreeOrder.FullInfo.EightSmall.B0009
import FreeOrder.FullInfo.EightSmall.B0010
import FreeOrder.FullInfo.EightSmall.B0011
import FreeOrder.FullInfo.EightSmall.B0012
import FreeOrder.FullInfo.EightSmall.B0013
import FreeOrder.FullInfo.EightSmall.B0014
import FreeOrder.FullInfo.EightSmall.B0015
import FreeOrder.FullInfo.EightSmall.B0016
import FreeOrder.FullInfo.EightSmall.B0017
import FreeOrder.FullInfo.EightSmall.B0018
import FreeOrder.FullInfo.EightSmall.B0019
import FreeOrder.FullInfo.EightSmall.B0020
import FreeOrder.FullInfo.EightSmall.B0021
import FreeOrder.FullInfo.EightSmall.B0022
import FreeOrder.FullInfo.EightSmall.B0023
import FreeOrder.FullInfo.EightSmall.B0024
import FreeOrder.FullInfo.EightSmall.B0025
import FreeOrder.FullInfo.EightSmall.B0026
import FreeOrder.FullInfo.EightSmall.B0027
import FreeOrder.FullInfo.EightSmall.B0028
import FreeOrder.FullInfo.EightSmall.B0029
import FreeOrder.FullInfo.EightSmall.B0030
import FreeOrder.FullInfo.EightSmall.B0031
import FreeOrder.FullInfo.EightSmall.B0032
import FreeOrder.FullInfo.EightSmall.B0033
import FreeOrder.FullInfo.EightSmall.B0034
import FreeOrder.FullInfo.EightSmall.B0035
import FreeOrder.FullInfo.EightSmall.B0036
import FreeOrder.FullInfo.EightSmall.B0037
import FreeOrder.FullInfo.EightSmall.B0038
import FreeOrder.FullInfo.EightSmall.B0039
import FreeOrder.FullInfo.EightSmall.B0040
import FreeOrder.FullInfo.EightSmall.B0041
import FreeOrder.FullInfo.EightSmall.B0042
import FreeOrder.FullInfo.EightSmall.B0043
import FreeOrder.FullInfo.EightSmall.B0044
import FreeOrder.FullInfo.EightSmall.B0045
import FreeOrder.FullInfo.EightSmall.B0046
import FreeOrder.FullInfo.EightSmall.B0047
import FreeOrder.FullInfo.EightSmall.B0048
import FreeOrder.FullInfo.EightSmall.B0049
import FreeOrder.FullInfo.EightSmall.B0050
import FreeOrder.FullInfo.EightSmall.B0051
import FreeOrder.FullInfo.EightSmall.B0052
import FreeOrder.FullInfo.EightSmall.B0053
import FreeOrder.FullInfo.EightSmall.B0054
import FreeOrder.FullInfo.EightSmall.B0055
import FreeOrder.FullInfo.EightSmall.B0056
import FreeOrder.FullInfo.EightSmall.B0057
import FreeOrder.FullInfo.EightSmall.B0058
import FreeOrder.FullInfo.EightSmall.B0059
import FreeOrder.FullInfo.EightSmall.B0060
import FreeOrder.FullInfo.EightSmall.B0061
import FreeOrder.FullInfo.EightSmall.B0062
import FreeOrder.FullInfo.EightSmall.B0063
import FreeOrder.FullInfo.EightSmall.B0064
import FreeOrder.FullInfo.EightSmall.B0065
import FreeOrder.FullInfo.EightSmall.B0066
import FreeOrder.FullInfo.EightSmall.B0067
import FreeOrder.FullInfo.EightSmall.B0068
import FreeOrder.FullInfo.EightSmall.B0069
import FreeOrder.FullInfo.EightSmall.B0070
import FreeOrder.FullInfo.EightSmall.B0071
import FreeOrder.FullInfo.EightSmall.B0072
import FreeOrder.FullInfo.EightSmall.B0073
import FreeOrder.FullInfo.EightSmall.B0074
import FreeOrder.FullInfo.EightSmall.B0075
import FreeOrder.FullInfo.EightSmall.B0076
import FreeOrder.FullInfo.EightSmall.B0077
import FreeOrder.FullInfo.EightSmall.B0078
import FreeOrder.FullInfo.EightSmall.B0079
import FreeOrder.FullInfo.EightSmall.B0080
import FreeOrder.FullInfo.EightSmall.B0081
import FreeOrder.FullInfo.EightSmall.B0082
import FreeOrder.FullInfo.EightSmall.B0083
import FreeOrder.FullInfo.EightSmall.B0084
import FreeOrder.FullInfo.EightSmall.Raw000
import FreeOrder.FullInfo.EightSmall.Raw001
import FreeOrder.FullInfo.MidEightPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenEightSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q30xInput.drop 0)
theorem z1Ok : Cover pMidEight .small 2 z1 :=
  (q30xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z2 : Cubes := (q82xInput.drop 0)
theorem z2Ok : Cover pMidEight .small 1 z2 :=
  (q82xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z3 : Cubes := (q111xInput.drop 0)
theorem z3Ok : Cover pMidEight .small 1 z3 :=
  (q111xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z1Ok.routeTo (v:=(q111xLeft.drop 0)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z1Ok.routeTo (v:=(q111xRight.drop 0)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z4 : Cubes := z2.append 1 z3
theorem z4Ok : Cover pMidEight .small 2 z4 :=
  z2Ok.append z3Ok
def z5 : Cubes := (q82xInput.drop 1)
theorem z5Ok : Cover pMidEight .small 1 z5 :=
  (q82xDone.slice (a:=1) (m:=1) (by decide +kernel)).cover
def z6 : Cubes := (q111xInput.drop 1)
theorem z6Ok : Cover pMidEight .small 1 z6 :=
  (q111xDone.slice (offset:=1) (m:=1) (by decide +kernel)).apply (z4Ok.routeTo (v:=(q111xLeft.drop 1)) (code:=0x0001) (by decide +kernel) (by decide +kernel)) (z4Ok.routeTo (v:=(q111xRight.drop 1)) (code:=0x0000) (by decide +kernel) (by decide +kernel))
def z7 : Cubes := z5.append 1 z6
theorem z7Ok : Cover pMidEight .small 2 z7 :=
  z5Ok.append z6Ok
def z8 : Cubes := (q74xInput.drop 0)
theorem z8Ok : Cover pMidEight .small 1 z8 :=
  (q74xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z9 : Cubes := (q111xInput.drop 2)
theorem z9Ok : Cover pMidEight .small 1 z9 :=
  (q111xDone.slice (offset:=2) (m:=1) (by decide +kernel)).apply (z7Ok.routeTo (v:=(q111xLeft.drop 2)) (code:=0x0001) (by decide +kernel) (by decide +kernel)) (z7Ok.routeTo (v:=(q111xRight.drop 2)) (code:=0x0000) (by decide +kernel) (by decide +kernel))
def z10 : Cubes := z8.append 1 z9
theorem z10Ok : Cover pMidEight .small 2 z10 :=
  z8Ok.append z9Ok
def z11 : Cubes := (q30xInput.drop 2)
theorem z11Ok : Cover pMidEight .small 2 z11 :=
  (q30xDone.slice (a:=2) (m:=2) (by decide +kernel)).cover
def z12 : Cubes := (q82xInput.drop 2)
theorem z12Ok : Cover pMidEight .small 1 z12 :=
  (q82xDone.slice (a:=2) (m:=1) (by decide +kernel)).cover
def z13 : Cubes := (q104xInput.drop 0)
theorem z13Ok : Cover pMidEight .small 1 z13 :=
  (q104xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z10Ok.routeTo (v:=(q104xLeft.drop 0)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z10Ok.routeTo (v:=(q104xRight.drop 0)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z14 : Cubes := z11.append 2 z12
theorem z14Ok : Cover pMidEight .small 3 z14 :=
  z11Ok.append z12Ok
def z15 : Cubes := z14.append 3 z13
theorem z15Ok : Cover pMidEight .small 4 z15 :=
  z14Ok.append z13Ok
def z16 : Cubes := (q30xInput.drop 4)
theorem z16Ok : Cover pMidEight .small 2 z16 :=
  (q30xDone.slice (a:=4) (m:=2) (by decide +kernel)).cover
def z17 : Cubes := (q82xInput.drop 3)
theorem z17Ok : Cover pMidEight .small 2 z17 :=
  (q82xDone.slice (a:=3) (m:=2) (by decide +kernel)).cover
def z18 : Cubes := (q96xInput.drop 0)
theorem z18Ok : Cover pMidEight .small 1 z18 :=
  (q96xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z15Ok.routeTo (v:=(q96xLeft.drop 0)) (code:=0x0003) (by decide +kernel) (by decide +kernel)) (z15Ok.routeTo (v:=(q96xRight.drop 0)) (code:=0x0000) (by decide +kernel) (by decide +kernel))
def z19 : Cubes := (q111xInput.drop 3)
theorem z19Ok : Cover pMidEight .small 1 z19 :=
  (q111xDone.slice (offset:=3) (m:=1) (by decide +kernel)).apply (z15Ok.routeTo (v:=(q111xLeft.drop 3)) (code:=0x0001) (by decide +kernel) (by decide +kernel)) (z15Ok.routeTo (v:=(q111xRight.drop 3)) (code:=0x0002) (by decide +kernel) (by decide +kernel))
def z20 : Cubes := z16.append 2 z17
theorem z20Ok : Cover pMidEight .small 4 z20 :=
  z16Ok.append z17Ok
def z21 : Cubes := z18.append 1 z19
theorem z21Ok : Cover pMidEight .small 2 z21 :=
  z18Ok.append z19Ok
def z22 : Cubes := z20.append 4 z21
theorem z22Ok : Cover pMidEight .small 6 z22 :=
  z20Ok.append z21Ok
def z23 : Cubes := (q1xInput.drop 0)
theorem z23Ok : Cover pMidEight .small 6 z23 :=
  (q1xDone.slice (a:=0) (m:=6) (by decide +kernel)).cover
def z24 : Cubes := (q30xInput.drop 6)
theorem z24Ok : Cover pMidEight .small 15 z24 :=
  (q30xDone.slice (a:=6) (m:=15) (by decide +kernel)).cover
def z25 : Cubes := (q74xInput.drop 1)
theorem z25Ok : Cover pMidEight .small 8 z25 :=
  (q74xDone.slice (a:=1) (m:=8) (by decide +kernel)).cover
def z26 : Cubes := (q85xInput.drop 0)
theorem z26Ok : Cover pMidEight .small 2 z26 :=
  (q85xDone.slice (offset:=0) (m:=2) (by decide +kernel)).apply (z22Ok.routeTo (v:=(q85xLeft.drop 0)) (code:=0x00030002) (by decide +kernel) (by decide +kernel)) (z22Ok.routeTo (v:=(q85xRight.drop 0)) (code:=0x00050004) (by decide +kernel) (by decide +kernel))
def z27 : Cubes := (q96xInput.drop 1)
theorem z27Ok : Cover pMidEight .small 1 z27 :=
  (q96xDone.slice (offset:=1) (m:=1) (by decide +kernel)).apply (z22Ok.routeTo (v:=(q96xLeft.drop 1)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z22Ok.routeTo (v:=(q96xRight.drop 1)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z28 : Cubes := z23.append 6 z24
theorem z28Ok : Cover pMidEight .small 21 z28 :=
  z23Ok.append z24Ok
def z29 : Cubes := z25.append 8 z26
theorem z29Ok : Cover pMidEight .small 10 z29 :=
  z25Ok.append z26Ok
def z30 : Cubes := z28.append 21 z29
theorem z30Ok : Cover pMidEight .small 31 z30 :=
  z28Ok.append z29Ok
def z31 : Cubes := z30.append 31 z27
theorem z31Ok : Cover pMidEight .small 32 z31 :=
  z30Ok.append z27Ok
def z32 : Cubes := (q1xInput.drop 6)
theorem z32Ok : Cover pMidEight .small 8 z32 :=
  (q1xDone.slice (a:=6) (m:=8) (by decide +kernel)).cover
def z33 : Cubes := (q30xInput.drop 21)
theorem z33Ok : Cover pMidEight .small 123 z33 :=
  (q30xDone.slice (a:=21) (m:=123) (by decide +kernel)).cover
def z34 : Cubes := (q56xInput.drop 0)
theorem z34Ok : Cover pMidEight .small 2 z34 :=
  (q56xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z35 : Cubes := (q74xInput.drop 9)
theorem z35Ok : Cover pMidEight .small 27 z35 :=
  (q74xDone.slice (a:=9) (m:=27) (by decide +kernel)).cover
def z36 : Cubes := (q81xInput.drop 0)
theorem z36Ok : Cover pMidEight .small 1 z36 :=
  (q81xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z37 : Cubes := (q82xInput.drop 5)
theorem z37Ok : Cover pMidEight .small 1 z37 :=
  (q82xDone.slice (a:=5) (m:=1) (by decide +kernel)).cover
def z38 : Cubes := (q85xInput.drop 2)
theorem z38Ok : Cover pMidEight .small 5 z38 :=
  (q85xDone.slice (offset:=2) (m:=5) (by decide +kernel)).apply (z31Ok.routeTo (v:=(q85xLeft.drop 2)) (code:=0x00140003000900070016) (by decide +kernel) (by decide +kernel)) (z31Ok.routeTo (v:=(q85xRight.drop 2)) (code:=0x00050004000a00080006) (by decide +kernel) (by decide +kernel))
def z39 : Cubes := (q96xInput.drop 2)
theorem z39Ok : Cover pMidEight .small 6 z39 :=
  (q96xDone.slice (offset:=2) (m:=6) (by decide +kernel)).apply (z31Ok.routeTo (v:=(q96xLeft.drop 2)) (code:=0x001f000f000e000d000c000b) (by decide +kernel) (by decide +kernel)) (z31Ok.routeTo (v:=(q96xRight.drop 2)) (code:=0x0010001c001b001a00190018) (by decide +kernel) (by decide +kernel))
def z40 : Cubes := (q104xInput.drop 1)
theorem z40Ok : Cover pMidEight .small 5 z40 :=
  (q104xDone.slice (offset:=1) (m:=5) (by decide +kernel)).apply (z31Ok.routeTo (v:=(q104xLeft.drop 1)) (code:=0x001300120011001e001d) (by decide +kernel) (by decide +kernel)) (z31Ok.routeTo (v:=(q104xRight.drop 1)) (code:=0x00020001000000170015) (by decide +kernel) (by decide +kernel))
def z41 : Cubes := z32.append 8 z33
theorem z41Ok : Cover pMidEight .small 131 z41 :=
  z32Ok.append z33Ok
def z42 : Cubes := z34.append 2 z35
theorem z42Ok : Cover pMidEight .small 29 z42 :=
  z34Ok.append z35Ok
def z43 : Cubes := z36.append 1 z37
theorem z43Ok : Cover pMidEight .small 2 z43 :=
  z36Ok.append z37Ok
def z44 : Cubes := z38.append 5 z39
theorem z44Ok : Cover pMidEight .small 11 z44 :=
  z38Ok.append z39Ok
def z45 : Cubes := z41.append 131 z42
theorem z45Ok : Cover pMidEight .small 160 z45 :=
  z41Ok.append z42Ok
def z46 : Cubes := z43.append 2 z44
theorem z46Ok : Cover pMidEight .small 13 z46 :=
  z43Ok.append z44Ok
def z47 : Cubes := z45.append 160 z46
theorem z47Ok : Cover pMidEight .small 173 z47 :=
  z45Ok.append z46Ok
def z48 : Cubes := z47.append 173 z40
theorem z48Ok : Cover pMidEight .small 178 z48 :=
  z47Ok.append z40Ok
def z49 : Cubes := (q1xInput.drop 14)
theorem z49Ok : Cover pMidEight .small 66 z49 :=
  (q1xDone.slice (a:=14) (m:=66) (by decide +kernel)).cover
def z50 : Cubes := (q30xInput.drop 144)
theorem z50Ok : Cover pMidEight .small 32 z50 :=
  (q30xDone.slice (a:=144) (m:=32) (by decide +kernel)).cover
def z51 : Cubes := q31xInput
theorem z51Ok : Cover pMidEight .small 176 z51 :=
  q31xDone.cover
def z52 : Cubes := (q32xInput.drop 0)
theorem z52Ok : Cover pMidEight .small 79 z52 :=
  (q32xDone.slice (a:=0) (m:=79) (by decide +kernel)).cover
def z53 : Cubes := (q56xInput.drop 2)
theorem z53Ok : Cover pMidEight .small 5 z53 :=
  (q56xDone.slice (a:=2) (m:=5) (by decide +kernel)).cover
def z54 : Cubes := (q74xInput.drop 36)
theorem z54Ok : Cover pMidEight .small 35 z54 :=
  (q74xDone.slice (a:=36) (m:=35) (by decide +kernel)).cover
def z55 : Cubes := (q79xInput.drop 0)
theorem z55Ok : Cover pMidEight .small 4 z55 :=
  (q79xDone.slice (a:=0) (m:=4) (by decide +kernel)).cover
def z56 : Cubes := (q81xInput.drop 1)
theorem z56Ok : Cover pMidEight .small 2 z56 :=
  (q81xDone.slice (a:=1) (m:=2) (by decide +kernel)).cover
def z57 : Cubes := (q82xInput.drop 6)
theorem z57Ok : Cover pMidEight .small 4 z57 :=
  (q82xDone.slice (a:=6) (m:=4) (by decide +kernel)).cover
def z58 : Cubes := (q85xInput.drop 7)
theorem z58Ok : Cover pMidEight .small 62 z58 :=
  (q85xDone.slice (offset:=7) (m:=62) (by decide +kernel)).apply (z48Ok.routeTo (v:=(q85xLeft.drop 7)) (code:=0x000600820003007c009a0097009500940093007400aa0092006d006b00680091009000630061005f005e005c008f00580056005400520050004e004b004900460044008d0041003f003d008c003900370034008b0031002d002b00290027008a0024002200200087001d001b0019001700150011000f000d00a10085) (by decide +kernel) (by decide +kernel)) (z48Ok.routeTo (v:=(q85xRight.drop 7)) (code:=0x000700050004007d007b007900780077007600750072006f006e00a900690066006500640062006000a800a7005a00590057005500530051004f004c004a00470045004300420040003e003c003a0038003500330032002e002c002a00280026002500230021001f001e001c001a00180016001200a3000e000c000a) (by decide +kernel) (by decide +kernel))
def z59 : Cubes := (q96xInput.drop 8)
theorem z59Ok : Cover pMidEight .small 10 z59 :=
  (q96xDone.slice (offset:=8) (m:=10) (by decide +kernel)).apply (z48Ok.routeTo (v:=(q96xLeft.drop 8)) (code:=0x00a6000200b0007e007a00ab002f0088000900ad) (by decide +kernel) (by decide +kernel)) (z48Ok.routeTo (v:=(q96xRight.drop 8)) (code:=0x008400a500b1007f009800960030008900a20008) (by decide +kernel) (by decide +kernel))
def z60 : Cubes := (q104xInput.drop 6)
theorem z60Ok : Cover pMidEight .small 3 z60 :=
  (q104xDone.slice (offset:=6) (m:=3) (by decide +kernel)).apply (z48Ok.routeTo (v:=(q104xLeft.drop 6)) (code:=0x008000ac0086) (by decide +kernel) (by decide +kernel)) (z48Ok.routeTo (v:=(q104xRight.drop 6)) (code:=0x00af009900ae) (by decide +kernel) (by decide +kernel))
def z61 : Cubes := (q111xInput.drop 4)
theorem z61Ok : Cover pMidEight .small 14 z61 :=
  (q111xDone.slice (offset:=4) (m:=14) (by decide +kernel)).apply (z48Ok.routeTo (v:=(q111xLeft.drop 4)) (code:=0x008100010083000000a0006c006a0067005b0048003b00a40010000b) (by decide +kernel) (by decide +kernel)) (z48Ok.routeTo (v:=(q111xRight.drop 4)) (code:=0x009f009e009d009c009b007300710070005d008e004d003600140013) (by decide +kernel) (by decide +kernel))
def z62 : Cubes := z49.append 66 z50
theorem z62Ok : Cover pMidEight .small 98 z62 :=
  z49Ok.append z50Ok
def z63 : Cubes := z51.append 176 z52
theorem z63Ok : Cover pMidEight .small 255 z63 :=
  z51Ok.append z52Ok
def z64 : Cubes := z53.append 5 z54
theorem z64Ok : Cover pMidEight .small 40 z64 :=
  z53Ok.append z54Ok
def z65 : Cubes := z55.append 4 z56
theorem z65Ok : Cover pMidEight .small 6 z65 :=
  z55Ok.append z56Ok
def z66 : Cubes := z57.append 4 z58
theorem z66Ok : Cover pMidEight .small 66 z66 :=
  z57Ok.append z58Ok
def z67 : Cubes := z59.append 10 z60
theorem z67Ok : Cover pMidEight .small 13 z67 :=
  z59Ok.append z60Ok
def z68 : Cubes := z62.append 98 z63
theorem z68Ok : Cover pMidEight .small 353 z68 :=
  z62Ok.append z63Ok
def z69 : Cubes := z64.append 40 z65
theorem z69Ok : Cover pMidEight .small 46 z69 :=
  z64Ok.append z65Ok
def z70 : Cubes := z66.append 66 z67
theorem z70Ok : Cover pMidEight .small 79 z70 :=
  z66Ok.append z67Ok
def z71 : Cubes := z68.append 353 z69
theorem z71Ok : Cover pMidEight .small 399 z71 :=
  z68Ok.append z69Ok
def z72 : Cubes := z70.append 79 z61
theorem z72Ok : Cover pMidEight .small 93 z72 :=
  z70Ok.append z61Ok
def z73 : Cubes := z71.append 399 z72
theorem z73Ok : Cover pMidEight .small 492 z73 :=
  z71Ok.append z72Ok
def z74 : Cubes := (q1xInput.drop 80)
theorem z74Ok : Cover pMidEight .small 96 z74 :=
  (q1xDone.slice (a:=80) (m:=96) (by decide +kernel)).cover
def z75 : Cubes := q2xInput
theorem z75Ok : Cover pMidEight .small 176 z75 :=
  q2xDone.cover
def z76 : Cubes := q3xInput
theorem z76Ok : Cover pMidEight .small 176 z76 :=
  q3xDone.cover
def z77 : Cubes := q4xInput
theorem z77Ok : Cover pMidEight .small 176 z77 :=
  q4xDone.cover
def z78 : Cubes := q5xInput
theorem z78Ok : Cover pMidEight .small 176 z78 :=
  q5xDone.cover
def z79 : Cubes := (q6xInput.drop 0)
theorem z79Ok : Cover pMidEight .small 52 z79 :=
  (q6xDone.slice (a:=0) (m:=52) (by decide +kernel)).cover
def z80 : Cubes := (q32xInput.drop 79)
theorem z80Ok : Cover pMidEight .small 97 z80 :=
  (q32xDone.slice (a:=79) (m:=97) (by decide +kernel)).cover
def z81 : Cubes := q33xInput
theorem z81Ok : Cover pMidEight .small 176 z81 :=
  q33xDone.cover
def z82 : Cubes := q34xInput
theorem z82Ok : Cover pMidEight .small 176 z82 :=
  q34xDone.cover
def z83 : Cubes := (q35xInput.drop 0)
theorem z83Ok : Cover pMidEight .small 55 z83 :=
  (q35xDone.slice (a:=0) (m:=55) (by decide +kernel)).cover
def z84 : Cubes := (q56xInput.drop 7)
theorem z84Ok : Cover pMidEight .small 169 z84 :=
  (q56xDone.slice (a:=7) (m:=169) (by decide +kernel)).cover
def z85 : Cubes := q57xInput
theorem z85Ok : Cover pMidEight .small 176 z85 :=
  q57xDone.cover
def z86 : Cubes := q58xInput
theorem z86Ok : Cover pMidEight .small 176 z86 :=
  q58xDone.cover
def z87 : Cubes := (q59xInput.drop 0)
theorem z87Ok : Cover pMidEight .small 135 z87 :=
  (q59xDone.slice (a:=0) (m:=135) (by decide +kernel)).cover
def z88 : Cubes := (q74xInput.drop 71)
theorem z88Ok : Cover pMidEight .small 59 z88 :=
  (q74xDone.slice (a:=71) (m:=59) (by decide +kernel)).cover
def z89 : Cubes := (q79xInput.drop 4)
theorem z89Ok : Cover pMidEight .small 5 z89 :=
  (q79xDone.slice (a:=4) (m:=5) (by decide +kernel)).cover
def z90 : Cubes := (q81xInput.drop 3)
theorem z90Ok : Cover pMidEight .small 2 z90 :=
  (q81xDone.slice (a:=3) (m:=2) (by decide +kernel)).cover
def z91 : Cubes := (q82xInput.drop 10)
theorem z91Ok : Cover pMidEight .small 2 z91 :=
  (q82xDone.slice (a:=10) (m:=2) (by decide +kernel)).cover
def z92 : Cubes := (q85xInput.drop 69)
theorem z92Ok : Cover pMidEight .small 161 z92 :=
  (q85xDone.slice (offset:=69) (m:=161) (by decide +kernel)).apply (z73Ok.routeTo (v:=(q85xLeft.drop 69)) (code:=0x016001cf0161003e015e015d01890155003c003a003800360034014b01490146014401420140013d013b013900320030002e002c002a00280026002400220020001e001c001a001800160131012f012b01290127012301220120011c001400120010000e000c000a000800060004011601c4011401120111010d010b0108010601040000010200fc00fa00f901be017101bd00f400f100f000ee01b700ea01b500e800e500e300e100df00d901b301e201b100d600d500d300d000ce00cc01ae00c900c700c100bf01ab00bb00b900b701e100b400b000ae00ac01a700a900a700a501d400a1009e009c016b016a009a01e0019e009400920090008e008c019a0087008400820081007e007b00790077007500730071006f006d00690067006500630192005e005c005a00560054005200500166004d004b0049019001db0045018f) (by decide +kernel) (by decide +kernel)) (z73Ok.routeTo (v:=(q85xRight.drop 69)) (code:=0x01d000410040003f015f01da018a015a003d003b003900370035014c014a0147014501430141013e013c013a00330031002f002d002b00290027002500230021001f001d001b0019001701320130012c012a0128012401c70121011d001500130011000f000d000b000900070005011b011a01e601130119010e010c01e4010701050001010300fd00fb01bf00f800f700f600f500f201b900ef01b800eb01b600e900e600e400e200e000de00dd01b200d800d700dc00d400d100cf00cd00cb00ca00c800c200c001ac00bc00ba00b800b600b500b100af00ad01a801a600a800a600a400a2009f009d01a301a2009b00980096009500930091008f008d00890088008600830085007f007c007a00780076007400720070006e006a0068006600640060005f005d005b0057005500530051004f004e004c004a00470195004601d1) (by decide +kernel) (by decide +kernel))
def z93 : Cubes := (q96xInput.drop 18)
theorem z93Ok : Cover pMidEight .small 47 z93 :=
  (q96xDone.slice (offset:=18) (m:=47) (by decide +kernel)).apply (z73Ok.routeTo (v:=(q96xLeft.drop 18)) (code:=0x0164016201eb01ea01d7018e015401cc015201d6014d0182013f01ca01370135013401330126017c011e01c50115010a010901c101c0010100ff00fe00f300ec00e701b401b001af00c600c301a1019f019d019c007d0167005801df0044) (by decide +kernel) (by decide +kernel)) (z73Ok.routeTo (v:=(q96xRight.drop 18)) (code:=0x01650163015901dd015701e701cd01860153018401cb01830181018001c90136017f017e01c8017d011f017a017901c201760175017401730100017201ba00ed016f016e00d2016d016c00c4009901d30169008b019801680059004801de) (by decide +kernel) (by decide +kernel))
def z94 : Cubes := (q104xInput.drop 9)
theorem z94Ok : Cover pMidEight .small 23 z94 :=
  (q104xDone.slice (offset:=9) (m:=23) (by decide +kernel)).apply (z73Ok.routeTo (v:=(q104xLeft.drop 9)) (code:=0x01580156018c018b01dc012d011701c6010f01c301e5000201e300c500bd00b200a00097008a0080006b00430042) (by decide +kernel) (by decide +kernel)) (z73Ok.routeTo (v:=(q104xRight.drop 9)) (code:=0x01d801e901e8018d0185012e0118017b0110017801770003017001ad00be01aa01a501a0019b0199006c019301d2) (by decide +kernel) (by decide +kernel))
def z95 : Cubes := (q111xInput.drop 18)
theorem z95Ok : Cover pMidEight .small 15 z95 :=
  (q111xDone.slice (offset:=18) (m:=15) (by decide +kernel)).apply (z73Ok.routeTo (v:=(q111xLeft.drop 18)) (code:=0x01ce015b01d9014e01d50148012501bb00b301a900a301a4019701960194) (by decide +kernel) (by decide +kernel)) (z73Ok.routeTo (v:=(q111xRight.drop 18)) (code:=0x0188015c018701510150014f013801bc00db00da00ab00aa006200610191) (by decide +kernel) (by decide +kernel))
def z96 : Cubes := z74.append 96 z75
theorem z96Ok : Cover pMidEight .small 272 z96 :=
  z74Ok.append z75Ok
def z97 : Cubes := z76.append 176 z77
theorem z97Ok : Cover pMidEight .small 352 z97 :=
  z76Ok.append z77Ok
def z98 : Cubes := z78.append 176 z79
theorem z98Ok : Cover pMidEight .small 228 z98 :=
  z78Ok.append z79Ok
def z99 : Cubes := z80.append 97 z81
theorem z99Ok : Cover pMidEight .small 273 z99 :=
  z80Ok.append z81Ok
def z100 : Cubes := z82.append 176 z83
theorem z100Ok : Cover pMidEight .small 231 z100 :=
  z82Ok.append z83Ok
def z101 : Cubes := z84.append 169 z85
theorem z101Ok : Cover pMidEight .small 345 z101 :=
  z84Ok.append z85Ok
def z102 : Cubes := z86.append 176 z87
theorem z102Ok : Cover pMidEight .small 311 z102 :=
  z86Ok.append z87Ok
def z103 : Cubes := z88.append 59 z89
theorem z103Ok : Cover pMidEight .small 64 z103 :=
  z88Ok.append z89Ok
def z104 : Cubes := z90.append 2 z91
theorem z104Ok : Cover pMidEight .small 4 z104 :=
  z90Ok.append z91Ok
def z105 : Cubes := z92.append 161 z93
theorem z105Ok : Cover pMidEight .small 208 z105 :=
  z92Ok.append z93Ok
def z106 : Cubes := z94.append 23 z95
theorem z106Ok : Cover pMidEight .small 38 z106 :=
  z94Ok.append z95Ok
def z107 : Cubes := z96.append 272 z97
theorem z107Ok : Cover pMidEight .small 624 z107 :=
  z96Ok.append z97Ok
def z108 : Cubes := z98.append 228 z99
theorem z108Ok : Cover pMidEight .small 501 z108 :=
  z98Ok.append z99Ok
def z109 : Cubes := z100.append 231 z101
theorem z109Ok : Cover pMidEight .small 576 z109 :=
  z100Ok.append z101Ok
def z110 : Cubes := z102.append 311 z103
theorem z110Ok : Cover pMidEight .small 375 z110 :=
  z102Ok.append z103Ok
def z111 : Cubes := z104.append 4 z105
theorem z111Ok : Cover pMidEight .small 212 z111 :=
  z104Ok.append z105Ok
def z112 : Cubes := z107.append 624 z108
theorem z112Ok : Cover pMidEight .small 1125 z112 :=
  z107Ok.append z108Ok
def z113 : Cubes := z109.append 576 z110
theorem z113Ok : Cover pMidEight .small 951 z113 :=
  z109Ok.append z110Ok
def z114 : Cubes := z111.append 212 z106
theorem z114Ok : Cover pMidEight .small 250 z114 :=
  z111Ok.append z106Ok
def z115 : Cubes := z112.append 1125 z113
theorem z115Ok : Cover pMidEight .small 2076 z115 :=
  z112Ok.append z113Ok
def z116 : Cubes := z115.append 2076 z114
theorem z116Ok : Cover pMidEight .small 2326 z116 :=
  z115Ok.append z114Ok
def z117 : Cubes := (q6xInput.drop 52)
theorem z117Ok : Cover pMidEight .small 124 z117 :=
  (q6xDone.slice (a:=52) (m:=124) (by decide +kernel)).cover
def z118 : Cubes := q7xInput
theorem z118Ok : Cover pMidEight .small 176 z118 :=
  q7xDone.cover
def z119 : Cubes := q8xInput
theorem z119Ok : Cover pMidEight .small 176 z119 :=
  q8xDone.cover
def z120 : Cubes := q9xInput
theorem z120Ok : Cover pMidEight .small 176 z120 :=
  q9xDone.cover
def z121 : Cubes := q10xInput
theorem z121Ok : Cover pMidEight .small 176 z121 :=
  q10xDone.cover
def z122 : Cubes := (q11xInput.drop 0)
theorem z122Ok : Cover pMidEight .small 89 z122 :=
  (q11xDone.slice (a:=0) (m:=89) (by decide +kernel)).cover
def z123 : Cubes := (q35xInput.drop 55)
theorem z123Ok : Cover pMidEight .small 121 z123 :=
  (q35xDone.slice (a:=55) (m:=121) (by decide +kernel)).cover
def z124 : Cubes := q36xInput
theorem z124Ok : Cover pMidEight .small 176 z124 :=
  q36xDone.cover
def z125 : Cubes := q37xInput
theorem z125Ok : Cover pMidEight .small 176 z125 :=
  q37xDone.cover
def z126 : Cubes := q38xInput
theorem z126Ok : Cover pMidEight .small 176 z126 :=
  q38xDone.cover
def z127 : Cubes := (q39xInput.drop 0)
theorem z127Ok : Cover pMidEight .small 25 z127 :=
  (q39xDone.slice (a:=0) (m:=25) (by decide +kernel)).cover
def z128 : Cubes := (q59xInput.drop 135)
theorem z128Ok : Cover pMidEight .small 41 z128 :=
  (q59xDone.slice (a:=135) (m:=41) (by decide +kernel)).cover
def z129 : Cubes := q60xInput
theorem z129Ok : Cover pMidEight .small 176 z129 :=
  q60xDone.cover
def z130 : Cubes := q61xInput
theorem z130Ok : Cover pMidEight .small 176 z130 :=
  q61xDone.cover
def z131 : Cubes := q62xInput
theorem z131Ok : Cover pMidEight .small 176 z131 :=
  q62xDone.cover
def z132 : Cubes := q63xInput
theorem z132Ok : Cover pMidEight .small 176 z132 :=
  q63xDone.cover
def z133 : Cubes := q64xInput
theorem z133Ok : Cover pMidEight .small 176 z133 :=
  q64xDone.cover
def z134 : Cubes := q65xInput
theorem z134Ok : Cover pMidEight .small 176 z134 :=
  q65xDone.cover
def z135 : Cubes := q66xInput
theorem z135Ok : Cover pMidEight .small 176 z135 :=
  q66xDone.cover
def z136 : Cubes := (q67xInput.drop 0)
theorem z136Ok : Cover pMidEight .small 137 z136 :=
  (q67xDone.slice (a:=0) (m:=137) (by decide +kernel)).cover
def z137 : Cubes := (q74xInput.drop 130)
theorem z137Ok : Cover pMidEight .small 46 z137 :=
  (q74xDone.slice (a:=130) (m:=46) (by decide +kernel)).cover
def z138 : Cubes := (q75xInput.drop 0)
theorem z138Ok : Cover pMidEight .small 35 z138 :=
  (q75xDone.slice (a:=0) (m:=35) (by decide +kernel)).cover
def z139 : Cubes := (q79xInput.drop 9)
theorem z139Ok : Cover pMidEight .small 8 z139 :=
  (q79xDone.slice (a:=9) (m:=8) (by decide +kernel)).cover
def z140 : Cubes := (q81xInput.drop 5)
theorem z140Ok : Cover pMidEight .small 3 z140 :=
  (q81xDone.slice (a:=5) (m:=3) (by decide +kernel)).cover
def z141 : Cubes := (q82xInput.drop 12)
theorem z141Ok : Cover pMidEight .small 3 z141 :=
  (q82xDone.slice (a:=12) (m:=3) (by decide +kernel)).cover
def z142 : Cubes := (q83xInput.drop 0)
theorem z142Ok : Cover pMidEight .small 1 z142 :=
  (q83xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z143 : Cubes := (q85xInput.drop 230)
theorem z143Ok : Cover pMidEight .small 282 z143 :=
  (q85xDone.slice (offset:=230) (m:=282) (by decide +kernel)).apply (z116Ok.routeTo (v:=(q85xLeft.drop 230)) (code:=0x01420140013e013c013a013801360134013201300523012c05220123011e05200110010e010c010a0106010400fb00f800f6051e00f000eb00e500e300db00d500d300d100cf00cd051c00ca00c800c600c400c200c000be00b900b708180817050f050d050b050705050503050104ff04f904f704f504f304ef04ed04ea04e804e204e004dd04db04d604d404ce04cc04cb00ab04ca04c904c800a400a200a0009e009c009a00980096009400920090008e00860082008000740071006f006d006b0069006700650060005e005c005a00580055005304bd04bc080904bb04b904b704b504b308e004b0090104a904a704a504a304a1049b049904950490048c048a04850481004c004a00480480047f0041047d003e003c003800350033088b088a002f002d002900270022001a001800160477046f046c07ff046808fc04660461045f045d045b04590457045504540010000e000a00040002000007fd044e044b04450441043f043c07fb07fa0436043404320430042a04280426042407f5041f041d0418041407f304130411040d04090403040103ff07f0086e03f803f603f203ec03e503e303e103df03dd03db08cc08cb08ca08f8090d090c03d103cc03ca07e803c5090a03c103bf03bd03b103af03ad03aa03a807e20837039d039b039a039903970395083203920390038e038c038a083103860382037c037b037a03780376037403720370036e082e036b07e1082c0369036707e0082a08250362081e082309070360035e035c035a035803570355) (by decide +kernel) (by decide +kernel)) (z116Ok.routeTo (v:=(q85xRight.drop 230)) (code:=0x01430141013f013d013b013901370135013301310179012d01270178017701140111010f010d010b01070105017100f900f700f300f100ec00e600e400dc00d600d400d200d000ce00cc00cb00c900c700c500c300c100bf00ba00b80819081a0510050e050c0508050605040502050004fa04f804f604f404f004ee04eb04e904e304e104de04dc04d704d504cf04cd00b000ac00aa00a700a600a500a300a1009f009d009b00990097009500930091008f008700830081007500720070006e006c006a006800660061005f005d005b00590056005404da04d908e304d804ba04b804b604b404b204b104ab04aa04a804a604a404a2049c049a04960491048d048b0486004e004d004b00490047004600420040003f003d003900360034003200310030002e002a00280023001b00190017048f0470046d046b04690884046704620460045e0880045a04580456001300120011000b0005000300010450044f044c044604420440043d043a04390437043504330431042b04290427042504220420041e04190415041a08fa0412040e040a04040402040003fc086f03f903f703f303f1086503e403e203e003de03dc08cd085f08f903d5085708f703d203cd03cb03c9084e08f603c203c003be03b203b003ae083d03a903a503a00834039c08f2083303980396039403930391038f038d038b038903870383037d0385038403790377037503730371036f036d036c082d036a08c30368082b03660364036308c2090808210361035f035d035b035908c10356) (by decide +kernel) (by decide +kernel))
def z144 : Cubes := (q86xInput.drop 0)
theorem z144Ok : Cover pMidEight .small 426 z144 :=
  (q86xDone.slice (offset:=0) (m:=426) (by decide +kernel)).apply (z116Ok.routeTo (v:=(q86xLeft.drop 0)) (code:=0x07db0351034f07d907d7034d07d507d307d207d007ce07cc07ca07c807c607c507c4034807c107bf07bd07bb07b907b607b407b207b107af07ad07ab07a907a707a50344079b07930791078f078e078d078b0789078807870784078207810780077e077c077b077907770341033f0773076d076b07690767076507630761075f075d075b075a075907550751074a0339033607420740073e073c073a07380736073407320730072e072c072a0728072607240723072107200332071e071c071a07180716071407120710070e070a07070706032e032c032a03280326032406fc06f906f306f106ef06ed06eb06e906e706e506e306e206e006de06dc06d906d706d506d406d206cb06c906c206c003170313030f030d06b806b606b206b006ae06ac06aa06a806a606a506a406a206a106a0069e069c069b0699069806960694069206900301030002fe02fc02fa02f702f3068002f1067e067d067c02ee02ec02ea02e802e306730671066f066c066b02df02dd02da02d80667066506630661065e065c065a06590657065502d1063f02ce02cc063c02cb06390637063606320631062e062d062b0629062706250624062202c402c2061b02c006170615061302be02bd02bb02b902b702b402b202b002ae02ac02aa02a802a602a3029e029c029b029902920290028e028c028a02880286028402820280027e027c027a0278027502720609060705f205eb05e905dd05da05d805d6026b05d405d105cf05cd05cb05ca026805c802650261025e025c025a02580256025402520250024e024c024802450242054a023e023b0238023502330231022f05c0022a022502240222021e05b4021c021a05ae02150212021005ac020d020b020902060204091505a1059e01fe05470586054601f601f4054501f0058001ef057b01ee01eb01ea05780576057401e901e501e101df01dd01da01d601d401d201d001ce081501cd01cc01ca01c801c601c301c2054401bd01ba01b6056501b301b101af0564056201a801a601a501a301a108ed090608ec0541019b0540019801960193018e018b053f0183017c017a01750172090308ba081308120811053605320530052e016f016e052b016b0168016701660164016201610160015d015b052905270526052401580156015401520150014e014c014a014801460144) (by decide +kernel) (by decide +kernel)) (z116Ok.routeTo (v:=(q86xRight.drop 0)) (code:=0x03530352035007da07d8034e07d607d4034c07d107cf07cd07cb07c907c7034b034a034907c207c007be07bc07ba07b707b507b3034607b007ae07ac07aa07a807a603450347079407a4079007a307a2078c078a07a107a007850783079f079e077f077d079d077a077803430342033e076e076c076a07680766076407620760075e075c033c033b07560752074b033a033707430741073f073d073b07390737073507330731072f072d072b0729072707250335072203340333071f071d071b07190717071507130711070f070b03310330032f032d032b03290327032506fd06fa06f406f206f006ee06ec06ea06e806e606e4031e06e106df06dd06da06d806d6031c06d306cc06ca06c306c1031803140310030e06fb031f06f806b106af06ad06ab06a906d106d006cf06a306ce06cd069f069d031b069a03050697069506930691030206bc030a02fd02fb030902f4030802f2067f02f0030702ef02ed02eb02e902e4067406720670066d02e202e002de02db02d9066806660664066202d6065d065b02d5065806560675064002cf02cd063d063b063a063802ca02c902e1062f02c8062c062a0628062602c7062302c502c3061c02c106180616061402bf02dc02bc02ba02d702b502b302b102af02ad02ab02a9061102a4029f029d060f029a02930291028f028d028b02890287028502830281027f027d027b027902760273060a060805f305ec05ea05de05db05d905d7026c05d505d205d005ce05cc026a026905c902660262025f025d025b02590257025502530251024f024d0249024602430241023f023c0239023602340232023005c1022b022605bc05b8021f05b5021d05b2021802160213021105ad020e020c020a02070205020205e5059f01ff0548026701f901f701f501f201f10581057e057c021701ec057a057905770575057301e601e201e001de01db01d701d501d301d101cf0914056c056b01cb01c901c701c4056901c001be01bb01b7056601b401b201b0020f056301a901a7056101a401a2091301a0019f08eb019c019a019901970194018f018c018a0184017d017b01760173081d0814053b053a08b9053705330531052f01c501b9016c01ae016901ad01ac0165016301ab01aa015e015c052a0528015a052501590157015501530151014f014d014b014901470145) (by decide +kernel) (by decide +kernel))
def z145 : Cubes := (q96xInput.drop 65)
theorem z145Ok : Cover pMidEight .small 157 z145 :=
  (q96xDone.slice (offset:=65) (m:=157) (by decide +kernel)).apply (z116Ok.routeTo (v:=(q96xLeft.drop 65)) (code:=0x033d0338031a06c4030c06840678063402c6061d0294026302600223020105420904019d01910188018701850181017e08e7012e012a01280121011f011c011b01190103010208b608b500ff00fc00f400ee00e700e200de00d900d700bc051b051a05190518051108b3091104f208b004d108aa00a808a808a700880084007d007b00790078007708df04ae08de089b08980497080404920895048900510892089100440043003a088c002b00250020001e001c0014047a04780474088904710883045c000f000d044d04470443043808d4042e042c041b040b040804070405087203fa08cf086d03f403f003ef03ed086b03e807ec0863086203d703d607ea085a085903cf03ce07e60851085003c603c403c3084908f50846084403b903b7084208f4083f083e03a608f3083c083a0838039e083503880826) (by decide +kernel) (by decide +kernel)) (z116Ok.routeTo (v:=(q96xRight.drop 65)) (code:=0x076f074606c606c506bd068506790635061f061e02950264054b05bb08bd05430905019e01920189053e01860182017f0538012f012b012901220120011d0521011a08b808b7051f0101010000fd00f500ef00e8051d00df00da00d800bd00b600b500b400b3080c08e4080b08b204e504d200ad00a904c7008a0089008504c5007c007a08a508a4080704af080604ad049f08970805049308dc08940484048300500045047e003b0037002c00260021001f001d0015047b08020475047308d9046508d708fb045307fc0448044407f907f7042f08d2041c040c07f208d0040603fd087007ef08ce03f5086c07ee03ee03eb03e907ed086403da085e085d07eb085b03d40855085407e7085203c8090b084d084c084a03ba08470845084303b808c703b503ac03ab03a703a403a308c40839039f083608300827) (by decide +kernel) (by decide +kernel))
def z146 : Cubes := (q104xInput.drop 32)
theorem z146Ok : Cover pMidEight .small 105 z146 :=
  (q104xDone.slice (offset:=32) (m:=105) (by decide +kernel)).apply (z116Ok.routeTo (v:=(q104xLeft.drop 32)) (code:=0x08c008bf08be054908bc08bb081b053c08e908e809020534052c0125011701150112010800e900e000bb08e608e5050904e704e604e404df08ac04d0008c008b007f007e08a308a10073089e00630062005708e208e104ac04a008dd089604880487004f088f088d08da04720886046e08fd0463088108d6000c0009000800060449043e08d5042d087c087b042108780417090e0410040f0874087303fb03ea086803e703e603d903d8085c03d303d0085303c7084b03bc03bb08c803b603b403b303a203a1037f0365090908f108f00820) (by decide +kernel) (by decide +kernel)) (z116Ok.routeTo (v:=(q104xRight.drop 32)) (code:=0x08ef08ee020305ab05aa05a908ea053d05390810080f0535052d0126011801160113010900ea00e108b4080e080d050a091008b108af08ae08ad08ab008d08a908a604c6007608a208a0089f0064089d089c080a0808089a08990803090f08db089304820890088e0801088808870885080008d8088207fe087f045204510007044a087e07f808d3087d07f6087a0879087707f408d10876087507f10871086a0869086708660861086007e90858085607e5084f07e408c9084807e308c60841084008c5083b0380082807df07de07dd07dc) (by decide +kernel) (by decide +kernel))
def z147 : Cubes := (q111xInput.drop 33)
theorem z147Ok : Cover pMidEight .small 193 z147 :=
  (q111xDone.slice (offset:=33) (m:=193) (by decide +kernel)).apply (z116Ok.routeTo (v:=(q111xLeft.drop 33)) (code:=0x07b80786034007760775077407720771077007490748074707450744070d070c0709070807010700031d06db0319031603150312031106bf06be030b06bb06ba06b902ff0683068202f902f802f602f50681067b067a067702e7067602e602e5066e066a066902d0063e0633063006210620061a061902b8061202b602a702a5061002a202a102a0060e060d0298029702960277060c027405dc05d305c705c605c5024b024a024702440240023d05c4023a023705c305c2022e022d05bf05be022c05bd02290228022705ba05b9022105b7022005b605b3021b05b105b0021905af021402080585058401f8058301f30582057f057d01ed01e801e7057201e401e30571057001dc056f01d901d8056e056d056a056801c1056701bf01bc01b801b501950190018d056001800174081c0551016d0550016a015f0124054f00fe054e00fa054d00f200ed054c00dd04fe04fd04fc04fb04f104ec04d300af00ae04be049e049d04980494048e0024047608fe046a0464042303fe0829082408220354) (by decide +kernel) (by decide +kernel)) (z116Ok.routeTo (v:=(q111xRight.drop 33)) (code:=0x07c3079c079a07990798079707960795079207580757074e07540753074d074c0750074f07050704070307020323032206ff06fe032106c806c7032006f706f606f506b706b506b4030606b30304068f06a7068b068a0689068e068d0303068c0688068706860660065f0646064506440643064206410654065302d4065206510650064f02d3064e064d064c02d2064b064a064906480647060b05e20606060506040603060206010271060005ff05fe05fd05fc05fb05fa05f9027005f805f705f605f5026f026e05f405e105f105f005ef05ee05ed05e0026d05e805e705e605df05e405e305a805a705a605a505a405a305a2058705a00200059d059c059b01fd059a059905980597059601fc05950594059305920591059001fb058f058e01fa058d058c058b058a058905880816055f055e055d055c055b055a055901700558055705560555055405530552051705160515051405130512091200b200b104c404c304c204c104c004bf0052047c090008ff0479043b04160381037e082f081f) (by decide +kernel) (by decide +kernel))
def z148 : Cubes := z117.append 124 z118
theorem z148Ok : Cover pMidEight .small 300 z148 :=
  z117Ok.append z118Ok
def z149 : Cubes := z119.append 176 z120
theorem z149Ok : Cover pMidEight .small 352 z149 :=
  z119Ok.append z120Ok
def z150 : Cubes := z121.append 176 z122
theorem z150Ok : Cover pMidEight .small 265 z150 :=
  z121Ok.append z122Ok
def z151 : Cubes := z123.append 121 z124
theorem z151Ok : Cover pMidEight .small 297 z151 :=
  z123Ok.append z124Ok
def z152 : Cubes := z125.append 176 z126
theorem z152Ok : Cover pMidEight .small 352 z152 :=
  z125Ok.append z126Ok
def z153 : Cubes := z127.append 25 z128
theorem z153Ok : Cover pMidEight .small 66 z153 :=
  z127Ok.append z128Ok
def z154 : Cubes := z129.append 176 z130
theorem z154Ok : Cover pMidEight .small 352 z154 :=
  z129Ok.append z130Ok
def z155 : Cubes := z131.append 176 z132
theorem z155Ok : Cover pMidEight .small 352 z155 :=
  z131Ok.append z132Ok
def z156 : Cubes := z133.append 176 z134
theorem z156Ok : Cover pMidEight .small 352 z156 :=
  z133Ok.append z134Ok
def z157 : Cubes := z135.append 176 z136
theorem z157Ok : Cover pMidEight .small 313 z157 :=
  z135Ok.append z136Ok
def z158 : Cubes := z137.append 46 z138
theorem z158Ok : Cover pMidEight .small 81 z158 :=
  z137Ok.append z138Ok
def z159 : Cubes := z139.append 8 z140
theorem z159Ok : Cover pMidEight .small 11 z159 :=
  z139Ok.append z140Ok
def z160 : Cubes := z141.append 3 z142
theorem z160Ok : Cover pMidEight .small 4 z160 :=
  z141Ok.append z142Ok
def z161 : Cubes := z143.append 282 z144
theorem z161Ok : Cover pMidEight .small 708 z161 :=
  z143Ok.append z144Ok
def z162 : Cubes := z145.append 157 z146
theorem z162Ok : Cover pMidEight .small 262 z162 :=
  z145Ok.append z146Ok
def z163 : Cubes := z148.append 300 z149
theorem z163Ok : Cover pMidEight .small 652 z163 :=
  z148Ok.append z149Ok
def z164 : Cubes := z150.append 265 z151
theorem z164Ok : Cover pMidEight .small 562 z164 :=
  z150Ok.append z151Ok
def z165 : Cubes := z152.append 352 z153
theorem z165Ok : Cover pMidEight .small 418 z165 :=
  z152Ok.append z153Ok
def z166 : Cubes := z154.append 352 z155
theorem z166Ok : Cover pMidEight .small 704 z166 :=
  z154Ok.append z155Ok
def z167 : Cubes := z156.append 352 z157
theorem z167Ok : Cover pMidEight .small 665 z167 :=
  z156Ok.append z157Ok
def z168 : Cubes := z158.append 81 z159
theorem z168Ok : Cover pMidEight .small 92 z168 :=
  z158Ok.append z159Ok
def z169 : Cubes := z160.append 4 z161
theorem z169Ok : Cover pMidEight .small 712 z169 :=
  z160Ok.append z161Ok
def z170 : Cubes := z162.append 262 z147
theorem z170Ok : Cover pMidEight .small 455 z170 :=
  z162Ok.append z147Ok
def z171 : Cubes := z163.append 652 z164
theorem z171Ok : Cover pMidEight .small 1214 z171 :=
  z163Ok.append z164Ok
def z172 : Cubes := z165.append 418 z166
theorem z172Ok : Cover pMidEight .small 1122 z172 :=
  z165Ok.append z166Ok
def z173 : Cubes := z167.append 665 z168
theorem z173Ok : Cover pMidEight .small 757 z173 :=
  z167Ok.append z168Ok
def z174 : Cubes := z169.append 712 z170
theorem z174Ok : Cover pMidEight .small 1167 z174 :=
  z169Ok.append z170Ok
def z175 : Cubes := z171.append 1214 z172
theorem z175Ok : Cover pMidEight .small 2336 z175 :=
  z171Ok.append z172Ok
def z176 : Cubes := z173.append 757 z174
theorem z176Ok : Cover pMidEight .small 1924 z176 :=
  z173Ok.append z174Ok
def z177 : Cubes := z175.append 2336 z176
theorem z177Ok : Cover pMidEight .small 4260 z177 :=
  z175Ok.append z176Ok
def z178 : Cubes := (q11xInput.drop 89)
theorem z178Ok : Cover pMidEight .small 87 z178 :=
  (q11xDone.slice (a:=89) (m:=87) (by decide +kernel)).cover
def z179 : Cubes := q12xInput
theorem z179Ok : Cover pMidEight .small 176 z179 :=
  q12xDone.cover
def z180 : Cubes := q13xInput
theorem z180Ok : Cover pMidEight .small 176 z180 :=
  q13xDone.cover
def z181 : Cubes := q14xInput
theorem z181Ok : Cover pMidEight .small 176 z181 :=
  q14xDone.cover
def z182 : Cubes := q15xInput
theorem z182Ok : Cover pMidEight .small 176 z182 :=
  q15xDone.cover
def z183 : Cubes := (q16xInput.drop 0)
theorem z183Ok : Cover pMidEight .small 1 z183 :=
  (q16xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z184 : Cubes := (q39xInput.drop 25)
theorem z184Ok : Cover pMidEight .small 151 z184 :=
  (q39xDone.slice (a:=25) (m:=151) (by decide +kernel)).cover
def z185 : Cubes := q40xInput
theorem z185Ok : Cover pMidEight .small 176 z185 :=
  q40xDone.cover
def z186 : Cubes := q41xInput
theorem z186Ok : Cover pMidEight .small 176 z186 :=
  q41xDone.cover
def z187 : Cubes := q42xInput
theorem z187Ok : Cover pMidEight .small 176 z187 :=
  q42xDone.cover
def z188 : Cubes := q43xInput
theorem z188Ok : Cover pMidEight .small 176 z188 :=
  q43xDone.cover
def z189 : Cubes := (q44xInput.drop 0)
theorem z189Ok : Cover pMidEight .small 32 z189 :=
  (q44xDone.slice (a:=0) (m:=32) (by decide +kernel)).cover
def z190 : Cubes := (q67xInput.drop 137)
theorem z190Ok : Cover pMidEight .small 39 z190 :=
  (q67xDone.slice (a:=137) (m:=39) (by decide +kernel)).cover
def z191 : Cubes := q68xInput
theorem z191Ok : Cover pMidEight .small 176 z191 :=
  q68xDone.cover
def z192 : Cubes := q69xInput
theorem z192Ok : Cover pMidEight .small 176 z192 :=
  q69xDone.cover
def z193 : Cubes := q70xInput
theorem z193Ok : Cover pMidEight .small 176 z193 :=
  q70xDone.cover
def z194 : Cubes := (q71xInput.drop 0)
theorem z194Ok : Cover pMidEight .small 71 z194 :=
  (q71xDone.slice (a:=0) (m:=71) (by decide +kernel)).cover
def z195 : Cubes := (q75xInput.drop 35)
theorem z195Ok : Cover pMidEight .small 79 z195 :=
  (q75xDone.slice (a:=35) (m:=79) (by decide +kernel)).cover
def z196 : Cubes := (q79xInput.drop 17)
theorem z196Ok : Cover pMidEight .small 12 z196 :=
  (q79xDone.slice (a:=17) (m:=12) (by decide +kernel)).cover
def z197 : Cubes := (q81xInput.drop 8)
theorem z197Ok : Cover pMidEight .small 10 z197 :=
  (q81xDone.slice (a:=8) (m:=10) (by decide +kernel)).cover
def z198 : Cubes := (q82xInput.drop 15)
theorem z198Ok : Cover pMidEight .small 2 z198 :=
  (q82xDone.slice (a:=15) (m:=2) (by decide +kernel)).cover
def z199 : Cubes := (q86xInput.drop 426)
theorem z199Ok : Cover pMidEight .small 86 z199 :=
  (q86xDone.slice (offset:=426) (m:=86) (by decide +kernel)).apply (z177Ok.routeTo (v:=(q86xLeft.drop 426)) (code:=0x000d000b048a0008000404870be0047d047b04760472046e0f110c7804680bdd045a04530451044f00020bdc0f99044c044a0c6d044504410bda0bd80433042f042b04280bd604210eff04190efb0414040c040a04080c510403040103fe0bc903fb03f503f20f850eeb03ec0bc80ee803e803e50ee30f8003db03d903d703d403d203ce03cc03ca03c703c203c003b903b803b503b203af03ae03ac03aa03a8039c0f7c0f7b0c170c160c15) (by decide +kernel) (by decide +kernel)) (z177Ok.routeTo (v:=(q86xRight.drop 426)) (code:=0x000e000c000a0009000504880f12047e047c04770473046f0c79046a0469045e045b045404520450000304810480044d044b0f9b044604420fe7043604340430042c04290f03042a0c5e041a0efc0415040d040b04090c520404040203ff03fd03fc03f603f30eee0eec03ed0ee90f8403e903e60ee40f8103e203da03d803d503d303cf03cd03cb03c803c303c103c40c3d0c350c370c3603bb03ad03ab0c2b039d0c19039b0f7a0fe30395) (by decide +kernel) (by decide +kernel))
def z200 : Cubes := q87xInput
theorem z200Ok : Cover pMidEight .small 512 z200 :=
  q87xDone.apply (z177Ok.routeTo (v:=q87xLeft) (code:=0x090b0902090008fe08fa08f008ed08eb08e308d908d308d008cc08c908c508ba08b408b008af08a0089708950893088f088608830881087f0877086d086a08680f7402a402a2108206361080107e029d107c0298107b085e1079029502910290028c028a02890288028602820280027e1078107610740856107310710279027602730e23026b02660264081f08190817080f080a07fe07f807f607f407f207f007ef07e9026007e707df07dd07db07d307d107cd07cb07c507c3025e07ba07b507b307b107af07ab07a1079b079907980796079407920e1a0e170259106f0635106e106d063407760771076e076d0633076b106b0f7007691069024f0dfd024c024a02480dfa0df9106710660df60df502420df4023f023d0df20df01063106210600dee0ded02370236105e105c0f6f02320de8022e022c022b0de50de3022702250ddf0221021f0ddd021b105910580219021602140761075f02110759020f0757074b0746073307310730072e07220720071e071b071607140711070d070b0dd90dd606f506f30dd4105606ed0dcc0206105510530630062f10511050104f0dba01fb062d0db8104c104b06e9104410421041103f0daf01f201f1103e0dad103b103901ee103801e901e701e301e106d706d501d606d401d301cc01bf01bd06c606bd06bb06b706b40fe20fe1062706a901b0069801ac069201aa061c01a80d93102a061a10290d9110280d8f0619068f0d8c0d8a10261025102401a3019f019b0199061506130610060c01970d7a01900687068606840682018e0678018c0675018901860183018106720670066d017f06680666017a01770175060a0f6a0d65016d016c06080167016501630d5e015e015c015a0158014f0c03060105f505f305f10fda05ef05ed05eb05e705e20f6105df05db05d705d205ce05cb05c805c505c405c205c005bc05b805b605b305af0d410d4005a905a705a505a3059e059c0647013d013b013a013801370132012e012c012b0598012501230120011e011b0119011501130109010601040597010005930591058f058d0589058600fd00ed00eb058100e300de0d0700d500d300d10c0a0bfc0576057405720570056e056c0f46056a05680567056505630559055605540ff90f440ff80552055000cb0ff400c900c7053d00c400c20bf9053b0536052f00b8052e00b200ad00a200980096009400920090008a0088007b007900770075007005220520051f0fb805190517051605140ff1050905040f2f050104ff0bf204f004ee04ec04e80f250ca4005f04e60fed04e5005900570f1f0053005104e204e004db04d904d500490048004700420040003e003c003a0035003300300bef04cf04cc04bc04ba04b804b7002f0bea0029001c001a04ae04ab04a504a2049c049a0493001900140010048d) (by decide +kernel) (by decide +kernel)) (z177Ok.routeTo (v:=q87xRight) (code:=0x09ba09b9090108ff09b108f108ee08ec08e408da08d4098c08cd098b08c608bb096908b109680965096408960894095e08870884088208800878086e02a608690f75086302a310860e371081107f02bb107d02991083085f107a02b1029202b0028d028b02af02ae028702830281027f0f731077107508570e271072027a027702740e24026c026702650820081a08180810080b07ff07f907f707f507f307f1026207ea026107e807e007de07dc07d407d207ce07cc07c607c4025f07bb07b607b407b207b007ac07a2079c079a025d0797079507930e1b0e180e16107007840f720e0c077907770772076f0e07076c0e04106c0f71076a106a02500dfe024d026a02490dfb024710680df802450244024302410240023e0df3106510640def1061023a023902380dec105f105d105b02330230022f022d0de70de60de402280226022302220220021d021c105a0ddc021a02170215021307600212075a02100758074c074707340732020e072f07230721071f071c071707150712070e070c0dda0dd706f60dd510570dd00dce0dcd0dc80f6e105406310f6d10520dbc01fe01fd01fc0db9104e104d0db70db1104510430db0104001f501f30dae0f6c103d103c103a01ef0dab01ea01e801e401e201d806d601d701d501d401cd01c001be0725020d06bc01b6070a06b301b306280d9c01b1069901ad0dc9069101e00da910351034069010330da80da701df01a60d8e0d8d0d8b102710320da601a401da019c019a06160614061101980d7e0d7b019101d006cb06850683018f0d6e01ce018b018a01870184018206730671066e0180017e0d6b017b017801760d680d670d6601ba01b9016b0168016601b70160015f015d015b015901500603062405f605f405f205f0061705ee061205e805e305e105e005dc05d805d305cf05cc05c905c6060d05c305c105bd05b905b705b405b005ac05ab05aa05a805a605a4059f059d0667013e013c0644013906420133012f012d063e0129012601240121011f011c011a01160114010a0107010506040101059405920590058e058a058700fe00ee00ec0ffe00e400df00dd00d600d400d20c0405790577057505730571056f056d0fcc056b05690d0205660564055a055705550ffa0f450f430553055100cc0ff500ca00c800c600c500c300c1053c05370cdd00b90fc100b300ae00a300990097009500930091008b0089007c007a00780076007105230cef05460cee051a05180cc205150ff2050a050505030502050004fb04f104ef0fb10ca60faf0ca500600c9e0f23005e005a005800550054005204e304e104dc04da04d6004a006f006e00430041003f003d003b0036003400310f1d04f804cd04e704bb04b90050004f002e004e001d001b04af04ac04a604a3049d049b0494003200150011000f) (by decide +kernel) (by decide +kernel))
def z201 : Cubes := (q88xInput.drop 0)
theorem z201Ok : Cover pMidEight .small 143 z201 :=
  (q88xDone.slice (offset:=0) (m:=143) (by decide +kernel)).apply (z177Ok.routeTo (v:=(q88xLeft.drop 0)) (code:=0x038c0b9b0b9903890b9503830b90037d037903750b730b6e036903670b6303620b5f0b58035d03540351034a0b380b370b330b130b110b0f0b0d0b080b070b000af7033b0af40339033610a0033303320330032e032c032a109e0323031f0f790aec0ae8031603130ade0adb03110ad90ac20aac0aa60a960a940a8a0a800a760a6e0a6c0a6803081099030002fe0f7810960a640a4702fa02f80a3a0a381094109202f302ef0a2d0a1b0a190a1502eb02e502e30e7002dd0a1309f109eb109009dc09da09d809d609c809c609b709b509b309a90998108e09930991098e098d0989098109630961096002cb0f76095d0e55108b02c902c81089108702c602c302be02bc02b8108402b309590954092a02ab09250e4a091809170912090d) (by decide +kernel) (by decide +kernel)) (z177Ok.routeTo (v:=(q88xRight.drop 0)) (code:=0x038d038b0b9a038a038703840b91037e037a03760b740371036a036810a3036303610b59035e03550352034b0b390b6c0b34033f0b120b100b0e0ebc0eb710a20b54033c033a0350033710a1034e034d0331034c032d032b109f03240320109b0ea30ea0031703140adf0adc03120ada0ac30aad0aa70a970a95030f0a810a770a6f0a6d0a690309109a0a6702ff109810970a650a4802fb02f902f60a391095109302f402f00a2e0a1c0a1a0a1602ec02e602e40e7102de0a1409f209ec109109dd09db09d909d709c909c709b809b609b409aa0999108f0e5e099202d102d0098a098202ce096202cd02cc0f770e57108d108c02ca0e54108a108802c702c402bf02bd02b9108502b409ea095502d502ac0e4d0e4b09bf09be091309bc) (by decide +kernel) (by decide +kernel))
def z202 : Cubes := (q96xInput.drop 222)
theorem z202Ok : Cover pMidEight .small 290 z202 :=
  (q96xDone.slice (offset:=222) (m:=290) (by decide +kernel)).apply (z177Ok.routeTo (v:=(q96xLeft.drop 222)) (code:=0x00e100e000dc0d0600da00d900d70c100c0b057a05600d000cff055e055d055b0cfb0ffb0cf90cf70cf50cf4054e054d0fc90fc8054b054a05490ced05430fc60cec054000c005390f3f0ce705340ce60ce40ce30ce10cdf00be00bd05300cdb0cda0fc30cd90cd800bb00ba0f390f380fbf00b70cd500b500b40cd20cd000b000af052b00ac05280fbd0fbb0cce0ccc00aa00a700a60cc900a400a0009f009d009b008e008c0086008500830081007f007d00730ff3051c051b0f320cbd0cbb050f0cb9050d050c050b0507050604fc0fb40cb304f704f20f2b0cb00caf0cad006b0cac0f280f27006a0ca80ca7006900670ca20064006200610c9f005d005b0f210f2000560c9a04de04dd04d7004d004b00450044003800370c9904ca0fec0fad0fac04c804c704c60faa0fea0c9504c204c004bf04be0fa80c8f0c8d04bd0c8b0c8a002d0c890fa6002b002a002700250024002300210020001f001e0c8404b00c830f1504a904a70c8204a0049f049604920c7e001700160012048e048b00060c7d0485048404830482047f0c7b0478047404700f9f0f9e0467046604650c7404620461045f045d04580456045500000c6e04480f97044704430f950c68043f043d043b043904370c650c630c620bd40f020426042404220f930f920420041f041c0c5c0f8f04170c5804160f8d0f8c0c5504130412040e04070f8a0f890f880c4d03f703f40f8603ee0f8203ea0c4a03e303e10c4703de0c4603d003c90c420c400c3b0c3903bc03b603b40c3303b00c310c2f0c2d0c2003a00c1b039a03980396) (by decide +kernel) (by decide +kernel)) (z177Ok.routeTo (v:=(q96xRight.drop 222)) (code:=0x0d090d080f4b0fce00db0d0500d80c110c0c057e05610d010fcb055f0cfe055c05580ffc0cfa0cf80cf60ff7054f0cf30fca0f42054c0cf20cf1054505440ff60fc50ceb0ce9053a0ce80538053505330ce505320ce20ce000bf0cde05310cdc00bc0fc40f3c0f3b0cd70fc20f3a052d0fc00cd60fbe00b60cd40cd30cd100b10ccf052c052a052905270fbc00ab0ccd0ccb00a80cca0fba0cc800a10526009e009c008f008d00870525008400820080007e00740521051d0cc30f330fb70cbc0cba050e0cb70cb60ff005080cb504fd0fb50fee0cb20cb104ed04eb006d0cae006c04ea0cab04e90caa0ca90fb00f2600680ca30ca100630ca00f240c9d005c0f2204e40c9c0c9b04df0bf004d804d4004c004604d3003904d204ce04cb0bed0f1b0f1a04c90c980fab0bec0c9604c30c9204c10c910c900f180fa70c8e0c8c04b604b504b40f170f16002c0c880028002604b30c8700220c860c8504b20be604b10be50be404aa04a804a404a10fa204970c7f0fa1001804900013048f048c00070be304860be20c7c0be10bdf047a0479047504710f100f0f0c770c760c75046404630c7204600c7104590c700f9a00010bdb0c6c0f980c6b04440f0c0c690c67043e043c043a04380f070c6404310bd504270c61042504230f010f000f910f900c5d041b0efd0f8e0c590c570efa0ef80c560c540f8b040f0c530ef50ef30bcb03f903f80c4c0f8703ef0f8303eb0c4b03e40bc70c4803df0bc403d10bc00c430c410c3c0c3a03bd03b70bbf0c3403b10c320c300c2e0fe40c1f0c1c0c1803990397) (by decide +kernel) (by decide +kernel))
def z203 : Cubes := (q97xInput.drop 0)
theorem z203Ok : Cover pMidEight .small 275 z203 :=
  (q97xDone.slice (offset:=0) (m:=275) (by decide +kernel)).apply (z177Ok.routeTo (v:=(q97xLeft.drop 0)) (code:=0x0bb703920bb3038f0bac0b9c0b920ecb0b880b770b6f0b680b650ec10b5e0b550b430b410b350b320b290b220b1a0eb40af3031d031b0ae30e9c0ad70ad40acf0acc0a930a6a030503030e900e8c0e850e7f0e7d0e7c0e760a0c09e709e309de09cc09a60e6b0e670e640e6102c202c10e5109360e4f0e4e09200e460e4302a0029f0e36028502840271026f026902680e20083e0e1e0790078e0e11077b02540246023b0234022a02290224021e0dd80dc60dc40dc302020dc002010dbe0dbd01ff01fa0db501f801f70db3062a1049104701f601f001e601e5103601dd01db01c901c801c601c401c201c101bb0da001b8062906250fde0d9d06a806221030102f0d9701a90d96061d102c102b0d94068e0d8801a5102210210d85101e0d840d8301a101a0019e019d101b0d7d101a0d78101810170d760d750d74101301960195019301920172016e0d64016901640d601011016201610f660f650d5c0f6301570d5b01550154015201510d5806020d550d5405e905e405de0fd805d505d00d5005c70d4e0d4d100a100910080d4a0d480d460d440d430143014205ba05ad0d3f05a00d3d0d3c0d3a0d3901400d36013f0d340d3301300d2f0d2d0d2b0d2a0110010e010d010b0f600d270f5e0fd50d250f5c010301020f5a0fd40fd30d230d220d2000ff0d1e0d1d00fb00f900f700f500f410040f5300f30d1b00f100f00f520d1910000f510d170f5000ea00e90fcf0f4e0d140f4c00e80d1100e50d0f0d0d00e20d0a) (by decide +kernel) (by decide +kernel)) (z177Ok.routeTo (v:=(q97xRight.drop 0)) (code:=0x0bb80bb40edc0bb10bad0b9d0ed803740b890b780b7003660b660b610ebe0b560b440b420b360eba0eb90b230b1b0b030ea7031e031c0ae40ae20e980ad50ad00acd0e970a6b030603040a5e0a530a4a0a450a440a430a360a0d0e6d0e6c09df09cd02d409a5099b099709950e530e5209380e500935092d0e4c08c408c002a10e3808610e2d0e2c027202700e220e21083f0e1f08300e1c0e19077f0e0d0e030df7023c0dea0de20de10de00dde070002040dc502030dc20dc1062e0dbf02000dbb0db6104a01f90db4062c062b0db2104810460dac0daa103706e60da501dc01ca0da30da201c501c30da101bc10310d9f0c0806260fdf06ac0d9b0d9a06210d98102e0620061f061e102d0d95061b0d8910230d870d8606181020101f101d101c01a20d820d810d80060f068d0d79060b10190d771016101510140d730d720d7101940d70066206090f68016a0d6110120f670d5f10100d5d06050f64100f100e0f6201560d5a01530d59100d0c010c020c0005ea05e50bfd05dd0fd705d105ca0d4f014505bf100b0d4c0d4b05be0d490d470d45100701440d4205bb05ae05a20d3e0649059b0d3b01410d380d37059a0d3505990d30012a0d2e0d2c01120111010f0d29010c0d2805950f5f0d2610060f5d0d240f5b058c0f59058b05850fd20d210d1f0fd100fc058400fa00f800f60f54100510030d1c100200f20d1a0583058210010d180fff0fd00d160d150f4f05800ffd0f4d0d130d1200e60d100d0e0d0c0d0b) (by decide +kernel) (by decide +kernel))
def z204 : Cubes := (q104xInput.drop 137)
theorem z204Ok : Cover pMidEight .small 234 z204 :=
  (q104xDone.slice (offset:=137) (m:=234) (by decide +kernel)).apply (z177Ok.routeTo (v:=(q104xLeft.drop 137)) (code:=0x0bb50bb2038e0ba20b9603810b8f037f037b0b850b7a0b750ec80b640b5b0b5a035b0b500b3f0b3d0b270b240b1e0b090b060b050afd0eac0afb0afa0af5109d109c0aee0aed0aea0ea10ae70ad20ac60ac00abd0a840a7e0a7c0a740a720e9603020e940e930a610e910a5c0a570e8d0a520e8a0a310a2b0a290a230a210a1f0a1702ed0e7302e802e009ae098709850983097f097d0974096f08d108ca08b208ad08a808a20e3a029e029b0e32028f0e2b027c026d0e1d0e140e130e020df10deb023106f80dc70da40d9e06b20d7f0664066301700f690d630d620d560d530fd905d90d520d5105b10f570f550c0f0c0e0f490f470c0d0d030fcd0cfc0548054705420cea0f400f3d0f360fb90cc60cc5051e051305120cbf0f35051105100fb60f310f3004fe04fa04f90f2d04f604f504f40f2900650fae04c504c40c930f190fa90fa50fa40fa3049e0499049804950fa0046c046b0fe80f9c045704490c6a04400f0a0f090f9404350f060432042d041e041d04180c5a0efe0ef9041104100ef404050c500c4f0ef10ef00eef040003f103f00c490ee70ee603e00ee20ee103dd03dc03d60c4403c603c503bf03be03a90c2a03a703a603a50c2603a403a30edd03a203a10c230bbb0bba039f039e0c1a) (by decide +kernel) (by decide +kernel)) (z177Ok.routeTo (v:=(q104xRight.drop 137)) (code:=0x0bb60edb0bab0ba30b970b930ed00b8e0ecc0b860b7b0b760b670ec60b5c0ebd0ebb0b510b400b3e0b280b250b1f0b0a033d0eb50afe0afc0eab0eaa0af6032203210aef0ea40aeb0ae90e9d0ad30ac70ac10abe0a850a7f0a7d0a750a7303070e950a660a620e920a5f0a5d0a580a560e8b0a500a320a2c0a2a0a240a220a200a1802ee02e90e720e6e09af0988098609840980097e0975097008d208cb08b308ae08a908a308620e350e34085d0e2e027d0e2a026e07c2078307800768063202350de906f9020506db0fe001b20c05017401730171016f06070606100c0bff0bfe05da05d605cd05b20f580f560c140c130f4a0f480d040c120bfb0cfd0fc70cf00f41053e0bfa0f3e0f370bf80cc70bf70cc40cc10cc00bf60bf50cbe0f340cb80bf40bf30fef0f2e0cb40bf10f2c0fb30fb20f2a00660bee0feb0c970c940beb0fe90be90be80be70f140c810f130c800bde046d0c7a0f9d0c730f0e0c6f0f0d0f960f0b0bd90c660f080bd70f050f040c600c5f0c5b0bd30bd20bd10ef70ef60bd00ef20bcf0bce0bcd0bcc0bca0c4e0eed0eea03e70bc60bc50ee50bc30bc20c450ee00edf0bc10c3f0c3e0c380ede0c2c0bbe0c290c280c270bbd0c250fe60bbc0c240fe50f7d0c220c210c1e0c1d0bb9) (by decide +kernel) (by decide +kernel))
def z205 : Cubes := (q111xInput.drop 226)
theorem z205Ok : Cover pMidEight .small 286 z205 :=
  (q111xDone.slice (offset:=226) (m:=286) (by decide +kernel)).apply (z177Ok.routeTo (v:=(q111xLeft.drop 226)) (code:=0x086508640e39029c029a0e3308600e310e300e2f085c0297085b0296085a085902940293028e085808550e2908540e280e260e2508530852027b085108500278027507e607e507e407e307e207e107da07d907d807d707d607d507d007cf07ca07c907c807c707c107c007bf07be07bd07bc07b907b807b707ae07ad07aa07a907a807a707a607a507a407a307a0079f079e079d07850e15078207810e120e100e0f077e0e0e077d0258077c025702560255077a077807750e0b0e0a0e090e080774077307700e060e0507670e010e0007660253025202510dff076507640dfc024e024b076307620ddb0218075e075d075c075b071d071a0719071807130710070f06f706f406f206f10dd30dd20dd1020706f006ef06ee0dcf0dcb0dca06ec06eb06ea01f406e801ed01ec06e701eb01de06e506e406e306e206e106e001d906df06de06dd06dc06da06d906d806d306d201d206d101d106d006cf06ce06cd06cc06ca01cf01cb01c70f6b06b10fdd06b006af0d990d920d9001a7060e068c0d7c068b068a0689068806810680067f0d6f067e067d067c018d067b067a06790d6d0677067601880d6c06740185066f066c066b066a06690d6a017d06650d69017c0179014e0fdc0d5705f705ec05e605d40fd6064c064b05b505a1064a0648064606450643064106400d320d310136063f013501340131063d063c063b063a012801270122011d01180117063901080596058800ef00e7057805620541053f00a900a50637009a007204f30f1c04ad0491045c042e03fa03b30f7e) (by decide +kernel) (by decide +kernel)) (z177Ok.routeTo (v:=(q111xRight.drop 226)) (code:=0x093a0939093702a5086709340933093209310930092f092e092c092b0929092802ad0927092602aa0924092309220921091f091e091d091c091b091a0919086602a9084f084e084d084c084b082908280827082608250824082308220821081e081d081c081b081608150814081308120811080e080d080c080908080807080608050804080308020801080007fd07fc07fb07fa084a07910849084808470846084508440843084208410840025c078f083d083c083b083a083908380837083608350834083308320831078d078c082f082e0263082d025b082c082b082a078b078a025a078907880787078607ee07ed07ec07eb074d074a0749074807450744074307560709070807550754075307520707070607510750074f07050704074e07030702070106ff020c06fe06fd06fc020b074207410740073f073e073d073c073b073a07390738073707360735072d072c072b072a06fb06fa07290728072707260724020a020902080c0906b601b406b501b506ae06ad06ab06aa062306a706a606a506c906c806c706c506c406c306c206c106a406a306a206c006bf06be06a106a0069f069e069d069c01af06ba069b069a06b906b80697069606950694069301ae01ab0c070c06060005ff05fe05fd0fdb0661066005fc05fb05fa065f065e065d065c065b065a0659065806570656014d06550654014c0653065206510650064f014b014a0149064e064d014805f905f801470146057f057d057c057b00d000cf063800ce00cd05240f1e04d104d00489044e040603ba0f7f) (by decide +kernel) (by decide +kernel))
def z206 : Cubes := (q112xInput.drop 0)
theorem z206Ok : Cover pMidEight .small 304 z206 :=
  (q112xDone.slice (offset:=0) (m:=304) (by decide +kernel)).apply (z177Ok.routeTo (v:=(q112xLeft.drop 0)) (code:=0x0391039003820eda0ed90ed70ed60ed50ed40ed30ed20ed10ecf0ece03800ecd0b8d0b8c037c037803770eca0ec90ec70ec50ec40ec30ec20b6203650ec00ebf0b60036403600b5d035f0b57035c035a03590358035703560353034f034903480eb80eb60b040eb30eb20eb10b020b010eb00eaf0aff0eae0ead0af90ea90ea80af80338033503340af2032f0ea6032903280ea503270af103260af00325031a0ea20e9f0e9e0ae60ae50e9b0e9a0ae10e990ae00319031803150add03010a630a600e8f0e8e0a5b0a5a0a590a550a540a510e890e880a4f0a4e0a4d0e870e860a4c0a4b0e840e830e820e810a4902fd0e8002fc0a460e7e0e7b0e7a0a420a410e790e780a400a3f02f70a3e0e770a3d0a3c0a3b02f50a370e750a350a340e740a3302f202f10a300a2f0a280a270a260a250a1e0a1d02ea02e70e6f02e202e102df02dc02db02da09ad09ac09ab09a809a709a409a30e6a09a209a109a00e69099f0e68099e099d099c0e660e65099a0e630e6209960e600e5f099402d30e5d0e5c0e5b0e5a099002d2098f02cf097c097b097a097909780e5909770976097309720971096e0e58096d096c096b096a09670966095f0e56095c02c502c0095b02ba02b7095a02b602b502b208cf0e4908ce08c808c70e480e470e450e4408c308c208c10e4208bf0e4108be02a80e400e3f08bd08bc08b908b808b708b60e3e0e3d08b508ac08ab08aa08a708a608a508a408a1089f089e089d089c089b089a08990898089208910890088e088d088c088b0e3c088a088908880885087e087d087c087b087a08790876087508740873087208710870086f086c0e3b02a7086b) (by decide +kernel) (by decide +kernel)) (z177Ok.routeTo (v:=(q112xRight.drop 0)) (code:=0x039403930bb00baf0bae0baa0ba90ba80ba70ba60ba50ba40ba10ba00b9f0b9e0b940b980388038603850b8b0b8a0b870b840b830b820b810b8003730b7f0b7e0b7d0b7c03720b790b720b710b6d0b6b0370036f036e036d0b6a036c0b69036b0b530b520b4f0b4e0b4d0b4c0b4b0b4a0b490b480b470b460b450b3c0b3b0b3a0b0c03470b3103460b3003450b2f0b2e03440b2d0b2c0b2b03430b2a034203410b260b210b200b1d0b1c0b190b180b170b160b1503400b14033e0b0b0ad80ad60ad10ace0acb0aca0ac90ac80ac50ac40abf0abc0abb0aba0ab90ab80ab70ab60ab50ab40ab30ab20ab10ab00aaf0aae0aab0aaa0aa90aa80aa50aa40aa30aa20aa10aa00a9f0a9e0a9d0a9c0a9b0a9a0a990a980a920a910a900a8f0a8e0a8d0a8c03100a8b0a830a820a7b0a7a0a790a780a710a70030e0a890a880a87030d030c030b030a0a860a120a110a100a0f0a0e0a0b0a0a0a090a080a070a060a050a040a030a020a010a0009ff09fe09fd09fc09fb09fa09f909f809f709f609f509f409f309f009ef09ee09ed02d909d509d409d309d209d109d009cf09ce09cb09ca09b009c509c409c309c209c109c009bd09bb09b209e909e809e602d809e509e409e209e102d709e002d60958095709560953095209510950094f094e094d094c094b094a0949094809470946094509440943094209410940093f093e093d093c093b09160915091409110910090f090e090c090a090909080907090609050904090308fd08fc08fb08f908f808f708f608f508f408f308f208ef08ea08e908e808e708e608e508e208e108e008df08de08dd08dc08db08d808d708d608d5) (by decide +kernel) (by decide +kernel))
def z207 : Cubes := z178.append 87 z179
theorem z207Ok : Cover pMidEight .small 263 z207 :=
  z178Ok.append z179Ok
def z208 : Cubes := z180.append 176 z181
theorem z208Ok : Cover pMidEight .small 352 z208 :=
  z180Ok.append z181Ok
def z209 : Cubes := z182.append 176 z183
theorem z209Ok : Cover pMidEight .small 177 z209 :=
  z182Ok.append z183Ok
def z210 : Cubes := z184.append 151 z185
theorem z210Ok : Cover pMidEight .small 327 z210 :=
  z184Ok.append z185Ok
def z211 : Cubes := z186.append 176 z187
theorem z211Ok : Cover pMidEight .small 352 z211 :=
  z186Ok.append z187Ok
def z212 : Cubes := z188.append 176 z189
theorem z212Ok : Cover pMidEight .small 208 z212 :=
  z188Ok.append z189Ok
def z213 : Cubes := z190.append 39 z191
theorem z213Ok : Cover pMidEight .small 215 z213 :=
  z190Ok.append z191Ok
def z214 : Cubes := z192.append 176 z193
theorem z214Ok : Cover pMidEight .small 352 z214 :=
  z192Ok.append z193Ok
def z215 : Cubes := z194.append 71 z195
theorem z215Ok : Cover pMidEight .small 150 z215 :=
  z194Ok.append z195Ok
def z216 : Cubes := z196.append 12 z197
theorem z216Ok : Cover pMidEight .small 22 z216 :=
  z196Ok.append z197Ok
def z217 : Cubes := z198.append 2 z199
theorem z217Ok : Cover pMidEight .small 88 z217 :=
  z198Ok.append z199Ok
def z218 : Cubes := z200.append 512 z201
theorem z218Ok : Cover pMidEight .small 655 z218 :=
  z200Ok.append z201Ok
def z219 : Cubes := z202.append 290 z203
theorem z219Ok : Cover pMidEight .small 565 z219 :=
  z202Ok.append z203Ok
def z220 : Cubes := z204.append 234 z205
theorem z220Ok : Cover pMidEight .small 520 z220 :=
  z204Ok.append z205Ok
def z221 : Cubes := z207.append 263 z208
theorem z221Ok : Cover pMidEight .small 615 z221 :=
  z207Ok.append z208Ok
def z222 : Cubes := z209.append 177 z210
theorem z222Ok : Cover pMidEight .small 504 z222 :=
  z209Ok.append z210Ok
def z223 : Cubes := z211.append 352 z212
theorem z223Ok : Cover pMidEight .small 560 z223 :=
  z211Ok.append z212Ok
def z224 : Cubes := z213.append 215 z214
theorem z224Ok : Cover pMidEight .small 567 z224 :=
  z213Ok.append z214Ok
def z225 : Cubes := z215.append 150 z216
theorem z225Ok : Cover pMidEight .small 172 z225 :=
  z215Ok.append z216Ok
def z226 : Cubes := z217.append 88 z218
theorem z226Ok : Cover pMidEight .small 743 z226 :=
  z217Ok.append z218Ok
def z227 : Cubes := z219.append 565 z220
theorem z227Ok : Cover pMidEight .small 1085 z227 :=
  z219Ok.append z220Ok
def z228 : Cubes := z221.append 615 z222
theorem z228Ok : Cover pMidEight .small 1119 z228 :=
  z221Ok.append z222Ok
def z229 : Cubes := z223.append 560 z224
theorem z229Ok : Cover pMidEight .small 1127 z229 :=
  z223Ok.append z224Ok
def z230 : Cubes := z225.append 172 z226
theorem z230Ok : Cover pMidEight .small 915 z230 :=
  z225Ok.append z226Ok
def z231 : Cubes := z227.append 1085 z206
theorem z231Ok : Cover pMidEight .small 1389 z231 :=
  z227Ok.append z206Ok
def z232 : Cubes := z228.append 1119 z229
theorem z232Ok : Cover pMidEight .small 2246 z232 :=
  z228Ok.append z229Ok
def z233 : Cubes := z230.append 915 z231
theorem z233Ok : Cover pMidEight .small 2304 z233 :=
  z230Ok.append z231Ok
def z234 : Cubes := z232.append 2246 z233
theorem z234Ok : Cover pMidEight .small 4550 z234 :=
  z232Ok.append z233Ok
def z235 : Cubes := (q16xInput.drop 1)
theorem z235Ok : Cover pMidEight .small 175 z235 :=
  (q16xDone.slice (a:=1) (m:=175) (by decide +kernel)).cover
def z236 : Cubes := q17xInput
theorem z236Ok : Cover pMidEight .small 176 z236 :=
  q17xDone.cover
def z237 : Cubes := q18xInput
theorem z237Ok : Cover pMidEight .small 176 z237 :=
  q18xDone.cover
def z238 : Cubes := q19xInput
theorem z238Ok : Cover pMidEight .small 176 z238 :=
  q19xDone.cover
def z239 : Cubes := (q20xInput.drop 0)
theorem z239Ok : Cover pMidEight .small 21 z239 :=
  (q20xDone.slice (a:=0) (m:=21) (by decide +kernel)).cover
def z240 : Cubes := (q44xInput.drop 32)
theorem z240Ok : Cover pMidEight .small 144 z240 :=
  (q44xDone.slice (a:=32) (m:=144) (by decide +kernel)).cover
def z241 : Cubes := q45xInput
theorem z241Ok : Cover pMidEight .small 176 z241 :=
  q45xDone.cover
def z242 : Cubes := q46xInput
theorem z242Ok : Cover pMidEight .small 176 z242 :=
  q46xDone.cover
def z243 : Cubes := q47xInput
theorem z243Ok : Cover pMidEight .small 176 z243 :=
  q47xDone.cover
def z244 : Cubes := (q48xInput.drop 0)
theorem z244Ok : Cover pMidEight .small 107 z244 :=
  (q48xDone.slice (a:=0) (m:=107) (by decide +kernel)).cover
def z245 : Cubes := (q71xInput.drop 71)
theorem z245Ok : Cover pMidEight .small 105 z245 :=
  (q71xDone.slice (a:=71) (m:=105) (by decide +kernel)).cover
def z246 : Cubes := (q72xInput.drop 0)
theorem z246Ok : Cover pMidEight .small 165 z246 :=
  (q72xDone.slice (a:=0) (m:=165) (by decide +kernel)).cover
def z247 : Cubes := (q75xInput.drop 114)
theorem z247Ok : Cover pMidEight .small 62 z247 :=
  (q75xDone.slice (a:=114) (m:=62) (by decide +kernel)).cover
def z248 : Cubes := (q76xInput.drop 0)
theorem z248Ok : Cover pMidEight .small 31 z248 :=
  (q76xDone.slice (a:=0) (m:=31) (by decide +kernel)).cover
def z249 : Cubes := (q79xInput.drop 29)
theorem z249Ok : Cover pMidEight .small 17 z249 :=
  (q79xDone.slice (a:=29) (m:=17) (by decide +kernel)).cover
def z250 : Cubes := (q81xInput.drop 18)
theorem z250Ok : Cover pMidEight .small 11 z250 :=
  (q81xDone.slice (a:=18) (m:=11) (by decide +kernel)).cover
def z251 : Cubes := (q82xInput.drop 17)
theorem z251Ok : Cover pMidEight .small 7 z251 :=
  (q82xDone.slice (a:=17) (m:=7) (by decide +kernel)).cover
def z252 : Cubes := (q83xInput.drop 1)
theorem z252Ok : Cover pMidEight .small 2 z252 :=
  (q83xDone.slice (a:=1) (m:=2) (by decide +kernel)).cover
def z253 : Cubes := (q88xInput.drop 143)
theorem z253Ok : Cover pMidEight .small 369 z253 :=
  (q88xDone.slice (offset:=143) (m:=369) (by decide +kernel)).apply (z234Ok.routeTo (v:=(q88xLeft.drop 143)) (code:=0x0d650a2b0d610d5f053a053705350f86052f052d052b052a05290a240a22052605250d550521051f051e0d510d4f0d4d051d0d4a0ef30d470d450d430d420d400d3e0a1d00780d3c0d3a007500730d300f840516051405120510050e050c050a050805010500006b04ff00690d2c0d2a00680a18006304fe0060005a0058005600540d2800500d260d240d220a13004d0a12004a0a1104fa04f804f604f404f00d1f0a090eec0eea0ee80d1d0d1c0d1b0d1a0ee50a0504ee04ed0a040d130ee10d10094104e304e004dd04db04da04d90d0e0edd0d0d0d0c0d0b0d0a04d70d070d050d040d030cff00420cfd04d504d304d10cfb09f40cf90cf7003c04ca04c904c804c304c20cf604be04bc04ba04b9003b0cf504b604b404b209ec04aa04a90cf30cf204a704a6003a0039003804a504a400340032002f0cf009e7002b002904a204a1049f049e0cee09e2002600240022001f049b0edb0ce90ce70cdd0cdb0493048e048d09d8048c0cd80cd60cd40cd2048b001d001b048a09d504880486047e047c0cc904790cc804730471046f09d309d20466045f045d09ce045a0f7d04540453001404510cbe0450000f044f000c09c6044d0cb7093a044604440cb5043c043a0438043604340cb409c10cb209bf0cae0cad04270f7c042409b7041c041604150000041209b2041009b10c9e04080c960403040103ff03fd09a903f503f403ef03ed03eb03e9092d0c920c8e03e40c8c0c8b03e103db03d90c8409a20c810c800eb703d303d103cf09a103cd03ca03c80c7d03c60eb10922099b03c20c7903be03ba0c770997099609950ead0c7503af099103aa03a503a30eaa0ea90c6e098b039d091e09850ea20ea1038b091909830ea00e9f0c6603850380037d037b0379037703760374037209140c5f036c036a03680366036509130e9a0f780e930973035c0e8f035903550353034f034d0e8e034b03490347034503430341033f033d033c033a033803340330032e032c032a03280326032403220320031e0972) (by decide +kernel) (by decide +kernel)) (z234Ok.routeTo (v:=(q88xRight.drop 143)) (code:=0x0d660a2c0d620d60053b053805360d590530052e052c0a2a0a260a25052805270d570d56052205200d530d520d500d4e0d4c0d4b0d490d480d460d440ef20d410d3f007a00790d3d0d3b007600740d3100720517051505130511050f050d050b0509006d0a1b006c006a0f830d2d0d2b0f820065006400620061005b0059005700550d2900510d270d250d23004f004e004c004b004904fb04f904f704f504f10d5d0a0a0eed0eeb0ee90d5b0ef60d5a0f870d1605330532053104ea0ee40d120d110a23051904e10d3804dc05180d370d360d350d340d330d320f850d090d080d060d2f0d2e006f006e0cfe04d604d404d20cfc09f50cfa0cf8003d04cb050505040503050204bf04fd04bd04bb005d005c04b804b704b504b304ac04ab0a100d210f8104a809eb0a0f00480047003700360035003300460cf109e8002c002a04a3002804a009e40cef09e30027002500230020049c049a0cea0ce80cde0cdc049409db09da09d90cda0cd90cd70cd50cd30ed50cd1001c0ccc09d604890487047f047d047b047a0f7e047404720470046b046804670460045e045c045b045709cd0016001504520cbf0cbc09cb0cbb000d000b0cb8044b044a044704450442043d043b043904370435043109c20cb3042e0caf09bb0428042604250420041d0417000200010433043204110ca509b80421040504040402040003fe03f609b6041b03f003ee03ec03ea0ec103e803e603e50c8d09a603e209a403da03d803d70c8203d60eb803d403d203d00c7e03ce03cb03c9099f03c70eb203c503c403c30f7a03bf03bb03b903b80c760eae03b703b603b003ac03ab03a603a40eab03b203b103a803a70c6b03920390038f038c038a098403890388038703860391037e037c037a03780f7903750373097e036e0384036b03690367038303640e9b0e970e94035e035d0e90035a035603540350034e0c5c034c034a03480346034403420340033e0382033b033903350331032f032d032b03290327032503230321031f0c59) (by decide +kernel) (by decide +kernel))
def z254 : Cubes := q89xInput
theorem z254Ok : Cover pMidEight .small 512 z254 :=
  q89xDone.apply (z234Ok.routeTo (v:=q89xLeft) (code:=0x01d80670066f066e107a1078107501d20e4801cb01c901c701c401c207ec07dc07da07d807cf066d07cb066c107007c8066a07c6066907c4106d106b106907c007be106707bb106510631060105e07b5066807b3066707b0105a1058105610541050104e104c07aa07a207960791078f078d078b07870785078301b601b301b101ab078107801040103e103c01a80660065f065e102b102401a5019f019d019c065c065b0194018e018701840182101c077a017c017a0176076e07680766076407540752074e074c065a0749065807471018074510150742073c073a07380736073407320730072c072a0726072407220720071c0171071006570656070f100c070e06520e330e31064c064b0e2e0e2b0e29064910010fff01670e210ae201630ffb0ff90ff5070d0ff20ff10fef015d01580feb0fe9015501520150014e070b0adc0e1c0fe101460e1a0e180adb01430141013e070506f3064506f106ef06ed06eb06ea06e906e706e606e406e206e006df06dd06db06d906d706d506d20138013706cf06cd06cb06c906c3064106c0063d063b063a0639063706350633063106bd06bc062f062d062b06290627062506220e0e0e0d0e0c0620061f0e090e070e06061b06190fd80e040e030abb0e010dff0dfd0dfb01310df90ab806150613060e060c060a060706050603060105ff0ab50fd705fa05f805f605f40fd605f10df50df30df10def0ded0deb0ab105f006ba06b90fd305ee06b80fd106b60fcf0fcc0fc906b50fc60fc306b3012a0129012706b0012501230fc201210fbf011d011b06ae06ad0fbc0fba06aa0118011601140fb70fb40111010e0f0c0de90de805ed0a950a940de601060de40de2010100fe00fd00fa05ec00f800f700f50de00dde0ddc0dda0dd900f20dd70fb300ee09700fb20fb105e805e605e405e205e000ec00ea05de05db05d905d805d60fb005d305d105cf05cd05ca05c805c605c405c105bf05bd05bb05af05ad0a8805aa05a605a50dd00fad0dce0a76059f059d059b0fab0599059805970dc80dc60dc40dc20dc00a6d05920590058e058c058a058805840583057e0dba0db80db6057c057a05790db30699069806970fa40577057500e900e8057400e600e5069200e300e100df00dd00db00d900d700d500d300d100d000ce00cc00ca00c800c600c400c20a630fa10f9d0a6200bd0db20a610a6000b90f990f970a5e0f9400b60daf0f900f8f0dac0daa0f8e00b100ad00ab00a900a70f8d0da80da60da40da2009a0a4f0a4d056e0d9f0d9c0d9a0d980f010d920d900d8e0f8b009200900d8c0d8a0d880d8605690d840d820d800d7f008d0d7d0d7b0d790d770d750d7400860a430083007f0965096409630960095f095e0566056405620561055d055b05590efa05490a360d6e0d6c054305410a2f0d67) (by decide +kernel) (by decide +kernel)) (z234Ok.routeTo (v:=q89xRight) (code:=0x01d901d710820b8e107b107901d30b890e4901cc01ca01c801c501c307ed07dd07db07d907d007ce07cc07ca107107c9066b07c707c5106f106e106c106a07c107bf106807bc106610641061105f01bc07b4105d07b1105c105b1059105710551051104f104d01ba07a3079707920790078e078c07880786078401b701b401b201ac104910481041103f103d01a90661077f077e102c0b4a0b4901a0019e0e3c0f1810220195018f018801850183101d017e017d017b0177076f07690767076507550753074f074d074a101b0659101a1019101710160743073d073b07390737073507330731072d072b0727072507230173071d017210140b0710131012100d100b06530e340e32064d0e300e2f0e2c0e2a064a016e100001680e22016501640ffc0ffa0ff60ff40ff30f130ff0015e01590fec0fea015601530151014f014d014a0e1d014801470e1b0e19014501440142013f075c06f40e1407440b0a06ee071b071a07190718071706e506e306e1071606de0715071406d806d606d3013906d106d006ce06cc06ca06c40e1306c1063e063c065506540638063606340632100610050630062e062c062a062806260e270e260e250e2406210e0b0e0a0e080e20061c061a0ffd0e1f0e1e01620e020e000dfe0dfc01610dfa012f06160614060f060d060b0608060606040602060005fc0df805fb05f905f705f50df70fd40df60df40df20df00dee0dec012e06460fe80fe70fe605ef0fd20fe50aae0fd00fe40fe30fc80fc70fc4070a014c014b012806b1012601240fe201490aa7011e011c0aa40fbe0fbd0fbb06ab0119011701150fb80a9e0112010f0f0d0e170e160a960de701080e15013d0de50de3010200ff013c00fb00f90a8f0a8e00f60de10ddf0ddd0ddb00f400f30dd800f000ef0971096f095705e905e705e505e305e106a300eb05df061205da060905d705d505d405d205d005ce05cb05c905c705c505c205c005be05bc05b005ae05ac05ab0a800dd105a40dcf0a7d05a105a0059e059c0dcb059a0faa0dca0dc90dc70dc50dc30dc10a6e05930591058f058d058b058905850dbd0fa70dbb0db90db7057d057b0db50db4069a0fa60a680fa50578057606960a6500e706950694069300e400e200e000de00dc00da00d800d600d400d2069000cf00cd00cb00c900c700c500c30fa30fa20f9e00bf00be0f9a00bc00bb00ba0db10f980f960f950a5b0db00f910dae0dad0dab0a5500b200ae00ac00aa00a80a520da90da70da50da3009b0a500a4e0da10da00d9d0d9b0d990f020d930d910d8f0096009300910d8d0d8b0d890d87056a0d850d830d810f8a008e0d7e0d7c0d7a0d780d76008800870085008400800d730f000eff0efb0a4009690567056505630d71055e055c055a0554054a0a370d6f0d6d054405420d690d68) (by decide +kernel) (by decide +kernel))
def z255 : Cubes := (q90xInput.drop 0)
theorem z255Ok : Cover pMidEight .small 168 z255 :=
  (q90xDone.slice (offset:=0) (m:=168) (by decide +kernel)).apply (z234Ok.routeTo (v:=(q90xLeft.drop 0)) (code:=0x0316030b03030c560c550c5402f302e711b611b502e002de0c5002d30c4e0c4d02cc02c9068e11a20c4711a00c4602c3119c119a02bf02bc02ba02b602b4090102ae0c4011880c361184029c1182117a0f570e731171116a028a028608e8027f027c08e308da026d0e69116008c408bf08be1140113a1133025f1131025c112f112d112b08b408b0025702530251112a024c0244024211241122023e08ab08960683088d06811111088811000239088510fd10fb10f910f710f510f210ee087d087a02320877022e08750223021f021d021710e310e2020d02090859067d0849067c067b067a067910cf10cb06780676083e083a067410c110bf10bc10ba10b810b610b4083410b110ad10a9082f082c01fe01fa01f80824082208200673081d0672081b10a610a410a210a0109e109a08141098109601f4080f01f21092108a108401ec0b9901e801e501e201dd01da) (by decide +kernel) (by decide +kernel)) (z234Ok.routeTo (v:=(q90xRight.drop 0)) (code:=0x0317030c03040c57030f02f6090b02e811b70c5102e102df02da02d4090602d002cd02ca090411a3090211a102c502c4119d119b02c002bd02bb02b702b502b002af08fd119f029f1198029d1183117b0f580e741172116b028b028702ad0280027d08e402a1026e0e6a116108c5115d114b1141113b113402601132027e1130112e112c08b5025a0258025402520250024d0245024302411123023f08ac089708920e5c088c1112110b1101023a088610fe10fc10fa10f810f610f310ef087e023602330230022f087602240220021e021810e40212020e020a085a088e111d084808870844084210ff10cc0841067710ca083b083910ed10c010ec10bb10b910b710b5087910eb10ae10aa022c082d01ff01fb01f9082508230821081f081e081c10a810a710a510a310a1109f109b08151099109701f5081001f3021410e01085020c01e9020b01e60b95020501db) (by decide +kernel) (by decide +kernel))
def z256 : Cubes := (q97xInput.drop 275)
theorem z256Ok : Cover pMidEight .small 237 z256 :=
  (q97xDone.slice (offset:=275) (m:=237) (by decide +kernel)).apply (z234Ok.routeTo (v:=(q97xLeft.drop 275)) (code:=0x100e0b0210070b010afb0af60af40af20af00aee0aed0aec0ae90ae7016c016901660ff7015a0fed014006f5064306c706c50fe00ad20fde0fdb0acc06230ac80fd90ac30ac10abe0abc0132013006100ab20fcd0fca0fc00fb90fb50110010c010a01090f0a010701050103010000fc00f105ea0a8b05cc0a8a05b705b505b305b10a860a850f060f050f040dcd0a790f030dbe0a6f0f9f00a1009f009d009c056d009900970a47008f008c008b008909660efe0efd0efc09620961095d0a3f055f0a3e05550551054f0a3a054c0a390ef90d6a0ef7007c0a280a270a20007b0a1e007700700506005300520a0e09440ee70a060a020a010ede04e204de09fd004400430041003f04cf09f809f709f604c604c404af0021049d0ced0cec0f7f0ed904970ed80ed6048f0ed3001900170484048209d404770475046e046c0cc409d009cf0ed00ecf04550013001109c7000909c40007000604480440043e093709be0ecb0eca09b9041e09b50418000409b409b3040e040c09b00c9d09ae0ec60ec309ab03fa0c8f0ebd092a03dd03dc0eba0c860eb90eb60eb50eb30eb0099903c00c78099803b40c74099003a90ea70ea5039f039e039b098909880393038d09810c63036f097b03570977097503360332031c031a095c0318) (by decide +kernel) (by decide +kernel)) (z234Ok.routeTo (v:=(q97xRight.drop 275)) (code:=0x100f0b03100806500afc0af70af50af30af10aef100306470aea1002016d0ae40ae30ff80add0fee0ada06f6064406c806c60f1206420e120acd06bb06240ac90ac50ac40ac20abf0abd0aba0ab906110fd50fce0fcb0fc10a9f0fb60a9c010d0a980a970f0b0a930a9201040a910a900a8d0a8c05dd0dd505ba05b805b605b405b205a905a80a7f0a7e0a7c0a7b0fac0a720a710a700fa0056f00a0009e0a510a4b0a4a009805680a460a450a44008a0967007e007d096d096c096b0968095005600557055605520550054e054d054b0d6b0a320ef805390a290ef4051c0a1f051b0a1c007105070a150a1404f209450d190ee604e904e80edf09fe04df04d80edc0d0009f9004004d004ce04cd04cc04c704c504b009e1094009df09de0ceb0eda04980ce30ed704900ed4001a001804850483048004780476093b046d09d1046204610ed10cc2045609cc0012044e09c50cb90008044c04490441043f0938042c0caa0ca90423041f041a0419000504140413040f040d0ca109af040a0ec70ec403fc03fb03e70ebe092b03de09280ebb0c870c830c7c0c7b0eb40c7a099a03c103bd03bc03b509920eac0c710ea80ea6098d098c039c0ea30c6c0394038e0982097f0370097c03580978097603370333031d031b03190974) (by decide +kernel) (by decide +kernel))
def z257 : Cubes := (q98xInput.drop 0)
theorem z257Ok : Cover pMidEight .small 185 z257 :=
  (q98xDone.slice (offset:=0) (m:=185) (by decide +kernel)).apply (z234Ok.routeTo (v:=(q98xLeft.drop 0)) (code:=0x030902f2090911bc11b30c4c0c4a0c4902c802be0c4402b802b3119611941193118e0c3202980c30118002960293029211770c2a028d02890288027b027808dd08d808d711670c130c120c0f1166116508c21159114e114c02660265113c026408bb11380c071135025b08b70c010f340c000bfe1127024e1125024b024902460e61089311210e5b111c110e0bed110711061104023b0be30bdf0bde0bdc02270225021902160bd710e50213020708690868085f0bbd10dc10db10d510d00837083610ab082a109510940f240ba701ee0ba60ba30ba20f220ba0108f0f21108d108b1088108601ea108301e70b9701e301e001dc0b900f1e1080107e107c0b8b0b8701d001ce01cd10741062105201af01ad104b0b5c0b5b0f1b104710441042103b103a1036103410330b51102f102d0b4b102710250b480b460b440b3f01a10b3c0b3a0b380b360b340b330f160b2f019a0b2d0b2b01970196019301910190018d018b0b220b210186101e01740b051010) (by decide +kernel) (by decide +kernel)) (z234Ok.routeTo (v:=(q98xRight.drop 0)) (code:=0x030a090a02f10c5211b402cb090311a40c480c45119902b90c4311970f5f08ee118f02990c31029711810c2f117d11791178028e117611690c250c220c1d0c1c08d90c180f4708ce026b068a08cb08ca0687115a114f114d0c0d0c0c113d0c0b0c0a11391137113608b80c040f360f3511290bff112811260f330bfd024a024708aa06840891088b088a110f110911080bec11050bea022a0be010e90bdd0228022610e70bd8021510e60bd602080bc90bc80bc408460bbc084310d610d10bb60bb510ac0bb101f1080e0ba801f0067110930ba40f230ba1109110900b9e108e108c108910870b9a0f200b9801e40b9601e10b920f1f0b8f1081107f107d10770f1d0b8601cf0b8507cd0f1c105301b001ae06660665104a0b5a0f1a104510430b570b56103710350b550b521030102e10291028102601a40b470b450b400b3e10230b3b0b390b370b350f170b310b300b2e01980b2c0b2a0b290b2701920b260b24018c0b2310210b1f101f01750b061011) (by decide +kernel) (by decide +kernel))
def z258 : Cubes := (q104xInput.drop 371)
theorem z258Ok : Cover pMidEight .small 141 z258 :=
  (q104xDone.slice (offset:=371) (m:=141) (by decide +kernel)).apply (z234Ok.routeTo (v:=(q104xLeft.drop 371)) (code:=0x0eee0a0b04ef0a070d1704ec04eb0a030ee30ee204e704e604e504e4004509fb0d0109f2003e04c104c004b104ae04ad00310030002e002d09e004990ce50ce40ce10cdf04960495049109d70ccf0ccd0ccb0481046a046904650464046304590458001009c9000e000a044309c30430042f042d0ecd0ecc09bd042b042a04290ca70ca60ec90ca4042200030ec80ca0040b0ec504090c990407040609ad0ec20c950c9403f909aa03f803f703f303f109a70c9003e309a503e003df0ebc0c8509a303d503cc099e099c0eaf03b3099303ae03ad03a20c6f0c6d03a103a0039a03990398039603950c6a0c690c680c67037f09800c6403710c610c60036d036303620e9d03610e9903600e96035f0e920e910c5e035b03510c5a) (by decide +kernel) (by decide +kernel)) (z234Ok.routeTo (v:=(q104xRight.drop 371)) (code:=0x0eef09460d1e0a080d180d150d1409430a0009420ee00f800d0f09ff0d0209fc09fa09f309f109f009ef09ee09ed0cf409ea09e909e609e5093f0ce6093e093d0ce20ce009dd09dc0492001e0cd00cce093c0cca0cc70cc60cc50cc30ed20cc10cc00cbd09ca09c80cba0cb6093909c00cb10cb00ece0936093509bc0cac0cab0ca809ba093409330ca30ca2093209310c9f0c9c0c9b0c9a0c980c97093009ac092f092e0ec00c930f7b0ebf09a803f2092c0c910c8a09290c890c880927092609250c7f09a00924099d0923099409210c730c720c700920091f098f098e0ea4098a098703970986091d091c091b091a0c65091809170c6209160915097d0e9e097a09120e9c09110e9809100e95090f090e090d0c5d09790c5b) (by decide +kernel) (by decide +kernel))
def z259 : Cubes := (q105xInput.drop 0)
theorem z259Ok : Cover pMidEight .small 397 z259 :=
  (q105xDone.slice (offset:=0) (m:=397) (by decide +kernel)).apply (z234Ok.routeTo (v:=(q105xLeft.drop 0)) (code:=0x0313030e030511c311c111bf11bd11ba11b802db02d811b10c4f0e8611af11ae11ac11aa11a811a711a50f67119e02ac08f702a508f508f302a208f111950c3a11921190118d118b1189118602a00c3302950294117e117c11750c27117308ea1170116e116c028c028508e602820e6e08df0c1e027508dc08d508d408d20c140f460c1008cc0f431164116208c808c6115f115e08c0115b115711550e66115211500268114a0e6411491147114611441142113e0c08026108ba08b308b2025908a908a808a0089b089a023d0895111f088f111e067f111a111811171115111311100e59110c110a023c11020238088010f00235087802310be110ea02210bda021b021a0e56021102100bd30bd2020402030bcd0bcb0866086508640bc30bc2085508540852084f084d0f2a10df10dd0f2910d90e5010d70e4f10d210cd0bba10c810c610c4083d0f2810c20f2610bd0833083210b2083110af0bb00baf0818109c081701f7081308110e4e0e4c01ed01eb0e4a01df01de01d501d40b880e460b84080308020b8107fd0b7f07f907f707f607f407f207f007ee07ea07e807e607e407d507d301bf07d201bd10720b710b6f07b807b70b6b07af0b680b6507ac07a901b907a807a707a501b807a0079f079d079b06630782104610380b5310310b4e0f1901a701a60b4301a301a20b3d0e3b0e390b280b25018a01890181077c017f077b01780b190b180772075b0759075807570b120b110b0f07460f15100910040aff0afe0f140e350afa0170016f0e280e23016b016a0160070c015c015b0700013b06fd0fdf0640063f013506be01330e0f0acb0aca0ac70fda0f1005fe05fd0ab40ab306b70fc5012d06b4012b0120011f011a01130a9b0a9a0a990f090dd60dd405b90f080a870a840a8305a70a820f070a810dcc05a305a205960a740595059405870586058205810580057f00c100c000b800b700b50a5800b400b300b000af05730572057105700f8c0d9e0d960d9400950094008200810d72055805530a3b0a380a3505480547054605450540053f0a2e0a2d053e053d053c05340ef50d5805240523051a00670066005f005e0ef10d200a0c0ef0) (by decide +kernel) (by decide +kernel)) (z234Ok.routeTo (v:=(q105xRight.drop 0)) (code:=0x031411c511c402e411c211c011be11bb11b902dc11b202d602d502d211b00e8111ad11ab11a90e8011a602c202c10c410e770c3f0c3e0c3d0c3c068d0c3b08ef0e7611910c39118c118a11870c38029a0c2e0c2d117f0c2c0c2808eb11740e720e71116f116d0c260c2411680c2308e20c1f068c0c1b0c1a0c170e6b0c16026c026a0269068b08c90e6811630689068808c308c10686115c115811561154115311510c0e0e6508bd0e63114808bc11451143113f0e620c060c050c030f370c020bfb0bfa0bf40bf20bf10bf00685112006820bef0680111b11190889111611140e5a0bee110d0e580beb11030be910f410f10be60be50be4067e02290222021c10e80bd90e5710e10bd4087208710bd10bd0086d086a0bc70bc60bc5085808570bc10bc00bbf0850084e08470bbe10de084510da0bbb10d810d410d310ce084010c910c710c50675083c10c3083810be0bb40bb310b30bb210b0081a08190bad109d0bac0bab0baa081201ef0ba50b9c0b9b0e4b0b940b9310760b8a01d10e4708040b830b8207ff0b8007fa0b7e0b7d0b7c07f507f307f107ef07eb07e907e707e50b7b0b7a0b790b780b77107307bd07b90b6e0b6d07b20b6907ae07ad0b640b630b620b610b6007a607a407a10b5f079e079c066406620e4010390b541032065d077d102a0b4c0e3d0b420b41019b0b320e3a0e380e3710200b200b1e0b1d0b1c0b1b0b1a077707740b170b160b150b140b130751075007480b0d0711100a06510b00064f064e0afd0e2d0af90af806480ae80ffe0ae50ae10ae00adf0ade0ad90ad80ad706c20fdd0fdc0ad00acf0ace0959061e061d0618061709580ab70ab605f305f20aaf0aab0aaa0aa90aa80aa60aa50aa00a9d0f0f0f0e0dea096e095609550a89095409530faf0dd30fae0dd2095209510a7a0a780a770a750dbf0a730fa90a6c0a6b0fa80dbc0a6a0a690f9c0f9b0a5c0f930f920a590a570a560a540a5300a500a400a300a20a4c056c0d970d950a490a480a420a41096a0f890a3d0a3c094f094e0a340a330f880d700a310a30094d094c0d640d630d5e0d5c094b094a0a210d540d390a1a0a190a170a16094909480a0d0947) (by decide +kernel) (by decide +kernel))
def z260 : Cubes := (q112xInput.drop 304)
theorem z260Ok : Cover pMidEight .small 208 z260 :=
  (q112xDone.slice (offset:=304) (m:=208) (by decide +kernel)).apply (z234Ok.routeTo (v:=(q112xLeft.drop 304)) (code:=0x0c2b0c2908ed0f560f550f5408ec0f530f5208e9028408e7028302810c150f4808cf08cd0c110f450f440f4208c70f410f400e670f3f0f3e02670c09026302620f3d08b9025e025d0f3c0f3b0f3a0f390f3808b608b10256025508af024f0248024008940f3208900be80f310f300f2f0be70f2e0f2d08840883088208810f2c0f2b087f087c087b02370234022d0be20bdb0bd5020f0206085d084c083f0bb90bb80bb70f270f2508350830082e0200082b01fd01fc08290828082708260bae081601f60ba90e4d0b9f0b9d0b910b8d01d60b8c01c60b760b7507c30b740b7307c20b7207ba0b700b6c07b601bb0b6a0b670b6607ab079a07990798079507940793078a07890b590e3f0b5801aa0b500b4f0e3e0b4d01990180077901790b10074b0b0e0b0c0b0b07410740073f073e072f072e072907280721071f071e07120b040aeb0ae6015f0157015406f00ad506ec06e806dc06da06d40ad40ad30f110ac60ac00e050ab00aad0aac012c06b2012206af0aa30aa20aa106ac06a9010b00ed06a206a105c30a670a660a6406910a5f0a5d0a5a068f00a6056b04f30352) (by decide +kernel) (by decide +kernel)) (z234Ok.routeTo (v:=(q112xRight.drop 304)) (code:=0x08fa0e7908f908f80f630f6202a60e780f6108f602a408f402a308f208e50c21027a02790e700e6f0f510e6d08e108e00f500c200f4f0f4e08de0e6c027702760f4d08db027102700f4c0f4b0c190f4a0f4908d608d308d1026f08d002740273027208ae0bfc08ad08a60e5e0bf80bf708a50bf60bf508a408a308a208a10e5d0bf3089f089e089d089c089908980bf90e600e5f08a7022b087408730870086e086c086b0bcc0bca0867086308620861086002020201085e084a085c085b0856085308510e550e540e530e520bcf0e51086f0bce084b080d080c080b080a080908080807080608050801080001c007fe07fc07fb07f807e307e207e107e007df07de07d707d60e450e440e4201c10e430b5e0e410b5d01b507d407d101be07760775077307710770076d076c076b076a0763076207610760075f075e075d07780b090e360b08075a07130756070907080707070607040703070206f2013a0ad60e110ad10e10070106ff06fe013606fc013406fb06fa06bf06f906f806f7095a095b06a606a505eb06a806a0069f06a7069e069d069c06a4069b05dc04fc0381) (by decide +kernel) (by decide +kernel))
def z261 : Cubes := (q113xInput.drop 0)
theorem z261Ok : Cover pMidEight .small 58 z261 :=
  (q113xDone.slice (offset:=0) (m:=58) (by decide +kernel)).apply (z234Ok.routeTo (v:=(q113xLeft.drop 0)) (code:=0x0e8b030d0308030703060f760e8a0c5302f002ef02ee02ed02ec02eb02ea02e902e602e50f720e8702e302e20f710f7002dd0f6f02d902d70c4b0e820f6b0f6a0e7f0f690f6802c70e7e02c602b202b10f6008f00f5e0f5d0f5c0f5b0f5a11850f590c37029e0c350c34029b0e7502910290028f) (by decide +kernel) (by decide +kernel)) (z234Ok.routeTo (v:=(q113xRight.drop 0)) (code:=0x0e8d03150312031103100f770e8c03020301030002ff02fe02fd02fc02fb02fa02f902f80e890f750c5802f70f740e88090c0f7302f502f4090809070e850f6e0f6d0e840f6c02d10e83090502cf02ce090008ff0f660e7d0e7c0f650f640c420e7b08fe02ab08fc08fb02aa0e7a02a902a802a7) (by decide +kernel) (by decide +kernel))
def z262 : Cubes := z235.append 175 z236
theorem z262Ok : Cover pMidEight .small 351 z262 :=
  z235Ok.append z236Ok
def z263 : Cubes := z237.append 176 z238
theorem z263Ok : Cover pMidEight .small 352 z263 :=
  z237Ok.append z238Ok
def z264 : Cubes := z239.append 21 z240
theorem z264Ok : Cover pMidEight .small 165 z264 :=
  z239Ok.append z240Ok
def z265 : Cubes := z241.append 176 z242
theorem z265Ok : Cover pMidEight .small 352 z265 :=
  z241Ok.append z242Ok
def z266 : Cubes := z243.append 176 z244
theorem z266Ok : Cover pMidEight .small 283 z266 :=
  z243Ok.append z244Ok
def z267 : Cubes := z245.append 105 z246
theorem z267Ok : Cover pMidEight .small 270 z267 :=
  z245Ok.append z246Ok
def z268 : Cubes := z247.append 62 z248
theorem z268Ok : Cover pMidEight .small 93 z268 :=
  z247Ok.append z248Ok
def z269 : Cubes := z249.append 17 z250
theorem z269Ok : Cover pMidEight .small 28 z269 :=
  z249Ok.append z250Ok
def z270 : Cubes := z251.append 7 z252
theorem z270Ok : Cover pMidEight .small 9 z270 :=
  z251Ok.append z252Ok
def z271 : Cubes := z253.append 369 z254
theorem z271Ok : Cover pMidEight .small 881 z271 :=
  z253Ok.append z254Ok
def z272 : Cubes := z255.append 168 z256
theorem z272Ok : Cover pMidEight .small 405 z272 :=
  z255Ok.append z256Ok
def z273 : Cubes := z257.append 185 z258
theorem z273Ok : Cover pMidEight .small 326 z273 :=
  z257Ok.append z258Ok
def z274 : Cubes := z259.append 397 z260
theorem z274Ok : Cover pMidEight .small 605 z274 :=
  z259Ok.append z260Ok
def z275 : Cubes := z262.append 351 z263
theorem z275Ok : Cover pMidEight .small 703 z275 :=
  z262Ok.append z263Ok
def z276 : Cubes := z264.append 165 z265
theorem z276Ok : Cover pMidEight .small 517 z276 :=
  z264Ok.append z265Ok
def z277 : Cubes := z266.append 283 z267
theorem z277Ok : Cover pMidEight .small 553 z277 :=
  z266Ok.append z267Ok
def z278 : Cubes := z268.append 93 z269
theorem z278Ok : Cover pMidEight .small 121 z278 :=
  z268Ok.append z269Ok
def z279 : Cubes := z270.append 9 z271
theorem z279Ok : Cover pMidEight .small 890 z279 :=
  z270Ok.append z271Ok
def z280 : Cubes := z272.append 405 z273
theorem z280Ok : Cover pMidEight .small 731 z280 :=
  z272Ok.append z273Ok
def z281 : Cubes := z274.append 605 z261
theorem z281Ok : Cover pMidEight .small 663 z281 :=
  z274Ok.append z261Ok
def z282 : Cubes := z275.append 703 z276
theorem z282Ok : Cover pMidEight .small 1220 z282 :=
  z275Ok.append z276Ok
def z283 : Cubes := z277.append 553 z278
theorem z283Ok : Cover pMidEight .small 674 z283 :=
  z277Ok.append z278Ok
def z284 : Cubes := z279.append 890 z280
theorem z284Ok : Cover pMidEight .small 1621 z284 :=
  z279Ok.append z280Ok
def z285 : Cubes := z282.append 1220 z283
theorem z285Ok : Cover pMidEight .small 1894 z285 :=
  z282Ok.append z283Ok
def z286 : Cubes := z284.append 1621 z281
theorem z286Ok : Cover pMidEight .small 2284 z286 :=
  z284Ok.append z281Ok
def z287 : Cubes := z285.append 1894 z286
theorem z287Ok : Cover pMidEight .small 4178 z287 :=
  z285Ok.append z286Ok
def z288 : Cubes := (q20xInput.drop 21)
theorem z288Ok : Cover pMidEight .small 155 z288 :=
  (q20xDone.slice (a:=21) (m:=155) (by decide +kernel)).cover
def z289 : Cubes := q21xInput
theorem z289Ok : Cover pMidEight .small 176 z289 :=
  q21xDone.cover
def z290 : Cubes := q22xInput
theorem z290Ok : Cover pMidEight .small 176 z290 :=
  q22xDone.cover
def z291 : Cubes := (q23xInput.drop 0)
theorem z291Ok : Cover pMidEight .small 125 z291 :=
  (q23xDone.slice (a:=0) (m:=125) (by decide +kernel)).cover
def z292 : Cubes := (q48xInput.drop 107)
theorem z292Ok : Cover pMidEight .small 69 z292 :=
  (q48xDone.slice (a:=107) (m:=69) (by decide +kernel)).cover
def z293 : Cubes := q49xInput
theorem z293Ok : Cover pMidEight .small 176 z293 :=
  q49xDone.cover
def z294 : Cubes := q50xInput
theorem z294Ok : Cover pMidEight .small 176 z294 :=
  q50xDone.cover
def z295 : Cubes := q51xInput
theorem z295Ok : Cover pMidEight .small 176 z295 :=
  q51xDone.cover
def z296 : Cubes := (q52xInput.drop 0)
theorem z296Ok : Cover pMidEight .small 93 z296 :=
  (q52xDone.slice (a:=0) (m:=93) (by decide +kernel)).cover
def z297 : Cubes := (q72xInput.drop 165)
theorem z297Ok : Cover pMidEight .small 11 z297 :=
  (q72xDone.slice (a:=165) (m:=11) (by decide +kernel)).cover
def z298 : Cubes := (q73xInput.drop 0)
theorem z298Ok : Cover pMidEight .small 134 z298 :=
  (q73xDone.slice (a:=0) (m:=134) (by decide +kernel)).cover
def z299 : Cubes := (q76xInput.drop 31)
theorem z299Ok : Cover pMidEight .small 81 z299 :=
  (q76xDone.slice (a:=31) (m:=81) (by decide +kernel)).cover
def z300 : Cubes := (q79xInput.drop 46)
theorem z300Ok : Cover pMidEight .small 41 z300 :=
  (q79xDone.slice (a:=46) (m:=41) (by decide +kernel)).cover
def z301 : Cubes := (q81xInput.drop 29)
theorem z301Ok : Cover pMidEight .small 7 z301 :=
  (q81xDone.slice (a:=29) (m:=7) (by decide +kernel)).cover
def z302 : Cubes := (q82xInput.drop 24)
theorem z302Ok : Cover pMidEight .small 2 z302 :=
  (q82xDone.slice (a:=24) (m:=2) (by decide +kernel)).cover
def z303 : Cubes := (q83xInput.drop 3)
theorem z303Ok : Cover pMidEight .small 1 z303 :=
  (q83xDone.slice (a:=3) (m:=1) (by decide +kernel)).cover
def z304 : Cubes := (q90xInput.drop 168)
theorem z304Ok : Cover pMidEight .small 344 z304 :=
  (q90xDone.slice (offset:=168) (m:=344) (by decide +kernel)).apply (z287Ok.routeTo (v:=(q90xLeft.drop 168)) (code:=0x05060504050204ff04fd04f904f304f004ee04ec04ea04e404e200d400d300cc00ca00c800c600c404de00c204d7098904d20c360c340e0304c90c300c2e0c2d0dfa0df80df60c2b0df40df20df004c404c204b604b000bc00b100ad0dee0dec0dea0de600a3009c009a00980097009600950093009104a2049c049b0c26008f07370c240f4a0dde0087008400820080007d007a0079076304990497049504930491048d048c048a0488048608eb0c120c100c0e0dd50dd40dd20dd00c0b0dce0dca0c0a047c0c0700740dc4006a0472047000680066005e005c046504630461045f045a0dc100550053004f004c00480041072f04520450044f072e044504430441072c043f043e0bfe0db80bfb08860db40bf90db10bf80dae07250dad0439043504330dac0bf3003c042c0bed0861042904250da60421041f041d041a04180413003704110bea0da3040c002d002a00290027002504050021001f040404030402040003fe03fc03fa03f807220be607210be40be10d990d9703f003ee03ed08250d930bdd071a0d920bdb0bda03e503e00bd803d803d40d8f03d103ce0bd50d8c0bd30bd10d8a03c503c303c003bd03bb03b900150d8903b700100bcc000b03b303b103af03ad03ab07170bc9080308020bc603a60d820d7f0d7b0bc20d7903970393038f0bbe0d750385000303830382037c0bb90d740d730d72070e0d710d6f0d6d0371036e036c0bb20d670d6503660364036103600000070703560350034f0bb10bb003490d5d0bad07d2070407cd034203400703033b0338033403300327032506ff03220320031e0ba4031b0ba2031603140d51030e0b9e03090307030602fd0b9a06fa02fa02f902f806f902f502f306f602f106f507a702ec02ea02e402e30b920b91079602dc076e06f2079106f1079006f0078f076b076a076907680767076602d80753074e074c074a) (by decide +kernel) (by decide +kernel)) (z287Ok.routeTo (v:=(q90xRight.drop 168)) (code:=0x050705050503050004fe04fa04f404f104ef04ed04eb04e504e300d505eb05e900cb00c900c700c50c3a00c3098c098a09800c370c3509ea0dfe0c310c2f0dfc0dfb0df90df70c2c0df50df30df104c504c304b704b100bd00b200ae0def0ded0deb0de700a4009d009b009900f800f700f60094009204a3049d0c280c270090008e0de10de00ddf0088008500830081007e007b0f570997049a0498049604940492048e08ed048b048904870c140c130c110c0f08e708e60dd30dd10c0c0dcf0dcb0dc908d70c0800750dc5006b0473047100690067005f005d0466046404620460045b0dc2005600540050004d004900420454045304510485044a0446044404420f4904810dbe0c0d0dc80bfc0db60db50bfa0db20db00daf04790dc30477043604340c020bf4003d042d0bee0c01046a04260da7046904200458045704190456004b00320da50da4040d0040002b003f002800260406002200200be808920891040103ff03fd03fb03f90db30be70be50d9d0be20d9a0d9803f103ef08260bdf0d940bde03ec03ea0bdc0d91081e081c0bd903d903d50d9003d203cf0d8e0d8d0bd40bd20d8b03c603c403c103be03bc001700160bce03b800110d86000c03b403b203b003ae03ac0bcb0bca08040bc80bc703a70d830d800d7c0bc30d7a0398039403900bbf0bbd0386000403a0039f07ea0bba0d780d770d7603760bb50d700d6e0396036f036d0bb30d680d66038e038d036203840001035807e4035107db0d610d60034a0d5e0bae0d5c0baa0d5903430341033f033c033903350331032803260ba603230321031f031c07be0ba3031703150d52030f0b9f031d0308031302fe0b9b0b9907b3030d030c02f702f602f40b9602f20b9507a802ed02eb02e507a102e00d3c079702dd07930d390d380d370d360d350d34078e0d330d320d3107860b8f02d90754074f074d074b) (by decide +kernel) (by decide +kernel))
def z305 : Cubes := (q91xInput.drop 0)
theorem z305Ok : Cover pMidEight .small 262 z305 :=
  (q91xDone.slice (offset:=0) (m:=262) (by decide +kernel)).apply (z287Ok.routeTo (v:=(q91xLeft.drop 0)) (code:=0x02d11051105002cd0b81104a05de0d2b10481046104410420f43103f103e103d103c02bd0f3f103a02b902b810380f3d02b502b40b7a02aa102f0b700d220b6a0b690d20102b102a0b670298101f02960294028905da02860284100c100b027d027b0279027302710b57026e026c026706e706e606e505d40260025402530b41024f024d024a02450240023e023a0cee02300b3a0b3805d105ce02210b2305cc0cdd0b1c020706d1020101f706c701f401f106c301eb01e801e701e305c005bd0cc70cc60ae301d701d205bb01c801c006bc06af074905b805b605ae06a506a001b4069a01b00696069405ab01ab0ca505aa05a2019e0198019201910187018501830181017c017a059f059d059b05990597067f06790670066b065f065d065b058b0589058705850582057e07470a5e0574057205700171016d016906550163015b0158074601550153014f014b01490147014501430141013b0138013601340132012e0644064305670566056405620560055e055d055b05590558055605540550054d063b063a063106270549054706250623054505430541053f053e0615061406120611060f0125060b06090124012206060c5b06020600011f011c053b053a05380536053505340a0a05270c5605250523051d09ef051805120115010b050f0108010400ff00fd00fb00f300f200f000ee00ed00eb00e900e500e400e300e1050c00de00d80e080508) (by decide +kernel) (by decide +kernel)) (z287Ok.routeTo (v:=(q91xRight.drop 0)) (code:=0x02d20f4602cf02ce0d2d104f06ec0d2c1049104710451043104c0f45104b0b8502c902c8103b0b7f02c702c60d29103702b602c502b102ab103002a40b6b02a302a20d2102a0029f029d02a6029702a10295028a028802870285100d027f027e027c027a027402720270026f026d026802631007100605d502810255027502510250024e024b02460241023f023b0fe80266022d06e005d206db022206d902150cde020b020806d2020201f801f5021d01f206c4021a0219021801e40cca01de0cda0e9201d901d8020505bc01c901c101ff06b005c605b905b705af01b906a101b5069b01b10697069505ac01ac0ca60ade01a5019f0199019301bf0188018601840182017d017b05a0059e059c059a05980680067a0671066c0660065e065c058c058a058805860583057f057805770575057305710172016e016a01650164015c01590157015601540150014c014a0148014601440142013c0139013701350133012f012b012a05680596056505630561055f0593055c055a059005570555058f054e0669066806320667054a054806260624054605440542054006210616065a0613065906100126060c060a06080123017701210603060101200742057c057b05390537057a05790a0b056a0e2f05260524051e0c4d051905130162015a051001090105010000fe00fc0140013f013e00ef013d00ec013a00e60131013000e209a400df00d907650509) (by decide +kernel) (by decide +kernel))
def z306 : Cubes := (q98xInput.drop 185)
theorem z306Ok : Cover pMidEight .small 327 z306 :=
  (q98xDone.slice (offset:=185) (m:=327) (by decide +kernel)).apply (z287Ok.routeTo (v:=(q98xLeft.drop 185)) (code:=0x02520b4202470242023c0238022f022e0fe60b350ce90fdf0fdd0b2e0fdb0b2c0fd90b280fd40b27022602160eca0ec90b210ec80ec60ec30eb30b180b0a0b050b010fbe01fb0afe01f90fb90afb0af80aec0e9301e901e501e101e005c10fb50cc801df01dc0ae501db01da0e8c0e8a0e8901cb01ca0e7d0e7b0e790e770ac00abd0fa40ab50ab40e640e620e600e5e0f9b0aaa0f980aa90f950aa40aa101ad0a9f0e560e540a930e510e500a8f01a401a30e4a0194017f0a790a780f820f800a730a710f7e0a6b0f7c0a690a670f790a65058d0e340e30056c0a560e2c017501740a43016c016b014e014d05690a2f0f6e0a2b0f690e22053c052b0a0c0a090a080e1c0e1a011a01190e1909f1051f09e909e80e1509d409d309c901160e0e0102010100f90e0a09b20c4209ad00e800e709a200e000dd00dc0995050a098d04da04d80982098104d004ce097f0c380e04096f096e04ad04a70de80de40de204a0049e0ddc008a00890dda08f5075907570c1b0c1a0c190c180c17048408ea08e90dcc047b047a08d408d200720070006d006c00620dbf044008900dba088f087c043a0daa0430042f08650da8003b00390bec0beb0858085704140030085504080da10d9f001e001d08340be3071e03f503f303f2082c001c001b082203e303e1081803db0bd603d603cc080e00130d8703b5000e0009080103a307fa07f8039d039b03920391038b03890007038700020380037e037a037807e30d6b0d690368035f035e0354035207d907d403460d5f0d5a033d032f032e032b070107c3032407bf031a07b907b70312030a07b203030d4f0d4e0d4c02ff0d4a0d480d450d430d41079f079c079a0d3d02de078902da0787078407820778077602d6075102d50750077207700b8a0b890b88) (by decide +kernel) (by decide +kernel)) (z287Ok.routeTo (v:=(q98xRight.drop 185)) (code:=0x0feb0fea02480243023d02390fe70b3b0ee105cd0edd0b300fde0b2f0fdc0b2d0fda0fd60fd50fd30b2502170ecb0b2202140b200ec70ec40eb40b190fc40fc30fc20fbf0fbd0fbc0afd0fba0afc0af90fb60e9401ea01e601e20aea05c20cc905bf05be0cba0cb90ae40cb80e8d0e8b0ad80caa0ad60e7e0e7c0e7a0e7805b006aa0fa505ad06a90e650e630e610e5f0f9c0f9a0f990f970f960aa501ae0aa001aa0e570e5501a80e520a9005a10c810a8d0e4b019501800591067c0f830f8106770a720f7f0a6c0f7d0a6a0f7b0f7a0a66058e0e350e31056d056b0e2d0c650a530f720a420a410c600a36074506390a2d0a2c0f6a0e23053d052c052a052905280e1d0e1b0c4f09f4052205210520051705160e16051105fc09ca09c80e0f0c4609b30f580e0b0e0909af09ae0c3d09a509a309a1099c099b0996050b04df04db04d904d404d304d104cf0f54097c073e097004c804ae04a80de90de50de304a1049f0ddd0c1e0c1d0ddb0c1c075a07580078007700760760075f08ec048304820dcd08d608d50dc708d30073007108b808b704670dc0072d0dbd0dbb0db90bf70bf60dab0869086808660da90862003a042b042a0417041604150031041004090da20da00be908360d9e0d9c071f03f60d960be0082d0d950827082303e403e203dd03dc0bd703d703cd03c200140d8803b6000f000a03aa03a40d8407f907f4039c0bc007f0038c038a0008038807ed0381037f037b0379036b0bb40d6a036907dd07dc035503530d62034803470baf0d5b033e0d5807c707c607020ba707c00ba507bd07ba07b807b6030b0305030407b106fb0d4d03000d4b0d490d460d4407a002e2079d079b0d3e02df078a02db0788078507830779077707750752077402d4077307710b8b0d2e076f) (by decide +kernel) (by decide +kernel))
def z307 : Cubes := (q99xInput.drop 0)
theorem z307Ok : Cover pMidEight .small 39 z307 :=
  (q99xDone.slice (offset:=0) (m:=39) (by decide +kernel)).apply (z287Ok.routeTo (v:=(q99xLeft.drop 0)) (code:=0x10410f440f410f400f3b0b7702a710350f350f330b740f310b6e029e0b63101d0f200f1e0b5f028206eb10090f080f06100310010f000fff0eff0efe0efd0d0102610b4e0cff025a0ff20b470b45) (by decide +kernel) (by decide +kernel)) (z287Ok.routeTo (v:=(q99xRight.drop 0)) (code:=0x0b8010400f420d2a0f3c02a902a80b760f360f3410310f320b6f0b68101e0b620b610f1f10170b5a0b550b5410080f0710040f0105d610000b510d0505d30d020d000eef0eee0b490ff30b480fee) (by decide +kernel) (by decide +kernel))
def z308 : Cubes := (q105xInput.drop 397)
theorem z308Ok : Cover pMidEight .small 115 z308 :=
  (q105xDone.slice (offset:=397) (m:=115) (by decide +kernel)).apply (z287Ok.routeTo (v:=(q105xLeft.drop 397)) (code:=0x080f001903bf00180bcf08090bcd0012000d08050d85080003a903a803a503a203a1039e0d810bc40d7d07f5039a03990bc10395000600050bbc07ec037d07e90bb803770bb70bb60375037303720370036a0d6c036707e003650d640d630363035c035a07da034e034d07d5034b07d30bab0345034407ce033a0337033603330332032c032a03290d570ba80d560d5507c1031903180d540ba0031103100d50030203010b9c02fc02fb0b970d4707ac02f002ef02ee07a602e902e802e702e60d42079e0d3f079807940d3b0d3a0d30078c0b900f480d2f0b8e0780077e075502d70b8d0b8c) (by decide +kernel) (by decide +kernel)) (z287Ok.routeTo (v:=(q105xRight.drop 397)) (code:=0x0bd0080d080c03ba080b080a08080807080607160715071407ff07fe07fd07fc07fb07f70bc507130d7e07f607f307f2071207f107ef07ee07110bbb07eb0710070f07e8070d070c07e7037407e607e507e2070b07e1070a07df0709070807de035d035b070607d807d707d6034c07050bac07d107d007cf07cc07cb07ca07c907c8032d07c507c407000ba906fe06fd07c207bc07bb0ba10d5307b507b406fc07b007af0b9d07ae07ad0b9806f806f707ab07aa07a906f407a507a407a307a20b940d400b9307990795079206f3078d06ef078b076d06ee06ed0781077f077d077c077b077a) (by decide +kernel) (by decide +kernel))
def z309 : Cubes := q106xInput
theorem z309Ok : Cover pMidEight .small 512 z309 :=
  q106xDone.apply (z287Ok.routeTo (v:=q106xLeft) (code:=0x018e0a86018d018c018a017e0a830691068e068d068306820a7f067e0e3d0f880a7d0f870a7a0f860f850f840a740676067406730665066206570f780a640a630c760a610c740a600e380c720e370e360e330a5c0a5b0a590e320c6e0a570c6c0c6a0f760e2e0a5501760a540c64017301700a4e0a4d0a4b0a490a480a470a460f73016f016801660160015f015d0a3d01520a3a0a38015106510c5f0a340a330c5e06400a32063f063e0f710f700a300f6f063706350633062e062c0a2a0a28062a0a250a240a220a21061e061d0a1e0a1c061906170c5d0c5c0a1a0c5a0a190a180e1e05330532053105300a120a100a0f0c58052e0c570a060a040a020a000c5509fd0c5409fc0f660f6509fb09f909f709f50c4e0118051c09ed051b051a0e180e1709e609e409e20c4c09df09dd09db09d909d709d50f640f630f6209cf09ce09cc09cb011709c709c501120f5f011009c1010e010d010a05fa0f5e0f5d09bd09bc0f5b09ba09b90107010609b609b501030c4509b00c430c4100f409a90c3f0c3e00f100ea099f099d0c3c00db00da0c3b050104fb04f704f504f204e904e804e704e605f205f005ef098f05ec00d600d100d000cf00cd04dd04dc098b0987098504d50983097d0e05097a09780c330c320e020e010e000dff0dfd09770976097509730971096c096a09680966096504c70962096004c6095d095b09590957095505e4095405e209530f530f5204bd04bb04ba04b905e104b404b2094e0f51094c094a094800c100bf094600be0944094200bb094100ba00b900b700b5093d093b0939093700b300af093509340932093000ac00ab0f4f092c092b0f4e0f4d09270925092300aa00a800a700a500a200a0009f009e04a504a4091c091a0c25008d0916091409120c220910090e090c008c008b090809060c2109030901090008fe0c1f08fb08f90086007f007c08f408f308f20dd908f108f0075608ef048f0c150dd80dd70dd608e408e208e108e008de08dc04800c09047e047d08d80dc608d008ce08cc08ca08c808c708c608c40c0508c208c008be006f08bb08ba006e0476047508b30474046f046d046c046b00650063006008ae08ac08ab08aa08a808a708a508a3005b005a005800570051004e0c00089d089b0899004a0047004600440043044d044b044904470dbc088e0db7088d088b088908870884043d043c08810880087f087e043b087b0437087808760bf5087408720871086f086d086b0bf2003e042e0bef0863085f0427042404230422041e041c041b0038003500330856040f040e040b040a0850084e084c084a002f08470845002e0842002c0024083e083c083a0838002303f708320d9b0831083003f4082e082a0828001a03eb03e903e803e6081d081b03df03de03da03d303d003cb03ca03c903c803c7) (by decide +kernel) (by decide +kernel)) (z287Ok.routeTo (v:=q106xRight) (code:=0x018f0f8a0a850f890a840c7706930a820a810a8005950594068105920a7e0e3c067d0a7c0a7b0a770a760a75067b0a700a6e0a6d0666066306580584058105800a62057d0c750f770a5f0c7305760c71056f0a5d056e0a5a0c700c6f0a580c6d0c6b0c690c680c670c660f750a520a510a500a4f0c630a4c0a4a0f740c620c610a450a440a40016701610a3f015e0a3e0a3c0a3b0a390a370a350642064107440743055305520551054f063d0a31054c063c054b06360634062f062d062b0a290a270f6d0f6c0a230f6b061f0a1f061c0a1d061a06180605060405ff0f680e2405fe07400a170a160a150a140a130a11052f0a0e0a0d052d0a070a050a030a0109ff09fe0f670c530c520c510c5009fa09f809f609f309f209f009ee09ec09eb0515051409e709e509e309e109e009de09dc09da09d809d609d209d109d00c4b0c4a09cd0e130f610f6009c609c409c309c20c49010f09c009bf050e05f909be050d0f5c09bb0f5a0f5909b809b70c480c4709b400fa09b10c4409ac09ab09aa0c4009a809a709a609a0099e099a09990998073f0e0704fc04f804f60994099309920991099000d705f104e105ee05ed098e00d205ea04e000ce0f560f5504d60988098609840c39097e0e06097b0979073d073c04cd04cc04cb04ca073b073a0739073809740972096d096b096909670c2a096409630961095f095e095c095a0958095604c105e304c004bf0952095104be04bc0950094f04b804b504b304af094d04ac094b0949094700c00f50094505e0094304ab04aa0940093f00b800b6093e093c093a093800b400b009360c2909330931092f092e04a9092d04a6092a0929092809260924092200a9092100a6092000a1091f091e0f4c0f4b091d091b091909180917091509130c230911090f090d090b090a090909070905090409020c2008ff08fd08fc08fa08f808f708f607620761075e075d075c075b0c16049008ee0736073508e8073408e508e30733073208df08dd08db047f08da08d90731073008d108cf08cd08cb08c904780c0608c508c30c0408c108bf08bd08bc0c0308b908b608b508b408b208b1046e08b008af046800640061045e08ad045d045c08a9045908a608a408a208a1005908a00052089f089e0bff089c089a08980897089600450895044e044c08940893072b072a07290bfd088c088a08880885088308820728072707260724087d0438087a0879087704320875087304310870086e086c086a0bf108670bf0086408600428085e085d085c085b085a0859041200360034072308540853085208510407084f084d084b0849084808460844084308410840083f083d083b08390837083508330720071d071c082f071b082b0829082408210820081f03e707190718081a081908170816081508140813081208110810) (by decide +kernel) (by decide +kernel))
def z310 : Cubes := (q107xInput.drop 0)
theorem z310Ok : Cover pMidEight .small 312 z310 :=
  (q107xDone.slice (offset:=0) (m:=312) (by decide +kernel)).apply (z287Ok.routeTo (v:=(q107xLeft.drop 0)) (code:=0x02d3104e104d02c202bc02bb02ba10360f39103310320f370d25102e102c0d240d2310290f2a0f290f2810270f270d1d0f24102610240b6510221020101b0d1b0d1902930d170b600292101a0290028f028c028b10160d1310151013101210100f190b5d0f160b5c02830d110b5902780277026b026906e90d0b10050f050d070d0610020b520ffd0ffc0d040efa0ef80d0302620ef50ef20ef00b4d0cfc0ff90b4c025f025d025c0b4a0ff5025b0ff00b4606e40b44025706e30b4002440cf50cf30b3f0cf00cef02350b3d02330232022b0cec0fe50ee00fe40ede0edb0ed90b340ce80ed50ed40ce60ce40b320b310fe20fe00b2b0b2a0b290b26022402230fd00ce00fcf0cdc021302120cd80b1e0211020f020e020c02090fcc06d506d306ce0b170b160eb00cd30cd20b150eae0ead0cd00eaa0b130b120b110ea80fc90ea70ea50fc80b0e0fc70fc50b0c0ea00b080b060b040b030b020b000aff06ca06c80af60af50af30af10af00aef0aed06c60fb40cc40ae90cc10cc00cbe0ae80cbc0ae701dd0cb60e8e01d601d50ae001d301d10fb10cb20cb10fb00adb0faf0cae01cf01cd0cad0cac01cc01c701c501c40ad301c206bb06b906b806b40acd0fac0e710acb0ac90ac80ac70ac60ac40fab0fa90ac30ac106ad0fa70fa60abe0abb0aba0fa30ab801bb0ab60fa00f9f0f9e0ab00aaf0aad0aac01ba06a406a3069d069801b20ca40ca20e5d0ca10e5c0a9e0ca00c9f0a9c0f930a9b0f9101a90a980c9d0a970e5a0c9a0c990e580f900f8e0f8d0a950c940a940c910e530c8e01a701a60c8c0c8a0c890e4f0c860f8c0c830c820c8001a20a8c01a00c7d019d0c7a019c0a8a019a019701960a880190) (by decide +kernel) (by decide +kernel)) (z287Ok.routeTo (v:=(q107xRight.drop 0)) (code:=0x0b8702cb02ca02c30b7d0b7c103902b210340b750f380d270d260b72102d0b6d0b6c05dd05dc102805db0d1f0d1e0f260f250f23102510230f221021101c0d1c0d1a0d180f1d0f1c0d160d1502911019028d10180d140b5e05d910140f1b10110f1a100f0f170f150b5b0d12100e100a0b580d10026a0d0d0b530d0905d80d0805d70f030f020ffe0b500efc0efb0ef90ef70ffb0b4f0ef30ef10ffa0eed0cfb0cfa0ff8025e0b4b0ff70ff60ff40ff10fef0cf90fed0b430fec0cf70fe90cf60cf40cf20cf1023702360b3e02340b3c022c05d00b370ceb05cf0edf0edc0eda0ed80ed70ed60b330ce70ce50ed20ce30fe30fe10fd80fd70ecf0fd20b240fd10ce20ce10cdf0ec50b1f0cdb0cd90fce0b1d02100fcd020d0b1b0cd70fcb0b1a0fca05cb05ca0eb105c905c805c70cd10b140eac0eab0ccf0ea905c50b1005c40b0f0ea60ea405c30b0d0fc60ea20b0b0b090b070e9d0e9b0ccc0fc10fc00fbb0afa0af70fb80af40af20e970fb70aee0aeb0cc50e910cc30cc20fb30cbf0cbd0fb20cbb0ae60cb70ae20cb50ae10cb401d40adf0add0cb30adc0cb00caf0ada0fae0ad901ce0ad70e880cab0ad501c60ad40fad0ad20ad10ad00acf0ace05ba0acc0ca905b50aca05b405b305b20ac506ae0faa0fa80ac205b106ac0abf0e700abc0ca80ab90fa20fa10ab70ab30e6a0ab20ab10ca70aae0f9d0aab0aa80aa70aa60aa30aa205a90ca3074805a805a705a60a9d0e5b0c9e0f940f920a9a0a9905a505a405a30c9c0c9b0a960e590c980f8f0c970c960c950c930c920c900c8f0a920a910c8d0c8b0a8e0c880c870c850c840e4e0e4d0c7f0c7e01a10e4c0c7c0c7b0a8b0c79019b0a890f8b0c780a87) (by decide +kernel) (by decide +kernel))
def z311 : Cubes := (q113xInput.drop 58)
theorem z311Ok : Cover pMidEight .small 178 z311 :=
  (q113xDone.slice (offset:=58) (m:=178) (by decide +kernel)).apply (z287Ok.routeTo (v:=(q113xLeft.drop 58)) (code:=0x0b8602cc0b7e0f3e0b7b02b702b302b002af02ae0d280b730b7102a5029c0f210b64028e0f180f140f1302800f120f1102760d0a0f040ef60ef40cfe0cfd0eec0eeb025902580cf80eea0ee90ee80256024c023106dc0b360cea0ed30ed10ed006da0ece0ecd0ecc02270225022006d8021f021e020a02060eb20eaf0ea30ea10cce0ccd0e9f0e9e0e9c01fc0ccb01fa06c901f601f30e9a0e990e980e960e9501f006c501ef06c201ee01ed0e900e8f01d006c101c306ab0e6f0e6e0e6d0e6c0e6b0e690e680e670e6606a806a706a601b801b706a2069f069e01b6069c069901b30e490e480e470e460e45018b01890e3b0e3a06780a6f067506720a68066f066e066d066a01780664066106560e390e2b0e2a0e290e2806380a2e06300a26062906280a200127062206200a1b061b060e060d06070c590e140e120e110e1005fb011401130111010c0e0d05f80e0c00f5076405e805e705e605e505df0448035702e1) (by decide +kernel) (by decide +kernel)) (z287Ok.routeTo (v:=(q113xRight.drop 58)) (code:=0x0f4702d00b840b830b8202c402c102c002bf02be0f3a0b790b7802ad02ac0f300b66029b0f2f0f2e0f2d029a0f2c0f2b02990b560f100f0f0f0e0d0f0d0e0f0d0f0c06ea02650d0c0f0b0f0a0f0906e80264024906e20b390ced0ee70ee60ee506e10ee40ee30ee2022a022906df06de022806dd021c021b0ec20ec10ebe0ebd0cd60cd50ebc0ebb0eba06d60cd4020406d4020306d00eb90eb80eb70eb60eb506cf06cd06cc06cb01fe01fd0ec00ebf01ec06d7020006c00e870e860e850e840e830e820e810e800e7f06bf06be06bd06ba01be06b706b606b506b306b206b101bd0e760e750e740e730e7201af01bc0e430e4206920690068f068c068b068a06890688068706860685068401790e440e410e400e3f0e3e0654065306520650064f064e064d064c064b064a064906480645012c012801290e270e260e250e210647012d011e05fd011d0e2006460e1f011b074105f705f605f505f405f304550359076c) (by decide +kernel) (by decide +kernel))
def z312 : Cubes := z288.append 155 z289
theorem z312Ok : Cover pMidEight .small 331 z312 :=
  z288Ok.append z289Ok
def z313 : Cubes := z290.append 176 z291
theorem z313Ok : Cover pMidEight .small 301 z313 :=
  z290Ok.append z291Ok
def z314 : Cubes := z292.append 69 z293
theorem z314Ok : Cover pMidEight .small 245 z314 :=
  z292Ok.append z293Ok
def z315 : Cubes := z294.append 176 z295
theorem z315Ok : Cover pMidEight .small 352 z315 :=
  z294Ok.append z295Ok
def z316 : Cubes := z296.append 93 z297
theorem z316Ok : Cover pMidEight .small 104 z316 :=
  z296Ok.append z297Ok
def z317 : Cubes := z298.append 134 z299
theorem z317Ok : Cover pMidEight .small 215 z317 :=
  z298Ok.append z299Ok
def z318 : Cubes := z300.append 41 z301
theorem z318Ok : Cover pMidEight .small 48 z318 :=
  z300Ok.append z301Ok
def z319 : Cubes := z302.append 2 z303
theorem z319Ok : Cover pMidEight .small 3 z319 :=
  z302Ok.append z303Ok
def z320 : Cubes := z304.append 344 z305
theorem z320Ok : Cover pMidEight .small 606 z320 :=
  z304Ok.append z305Ok
def z321 : Cubes := z306.append 327 z307
theorem z321Ok : Cover pMidEight .small 366 z321 :=
  z306Ok.append z307Ok
def z322 : Cubes := z308.append 115 z309
theorem z322Ok : Cover pMidEight .small 627 z322 :=
  z308Ok.append z309Ok
def z323 : Cubes := z310.append 312 z311
theorem z323Ok : Cover pMidEight .small 490 z323 :=
  z310Ok.append z311Ok
def z324 : Cubes := z312.append 331 z313
theorem z324Ok : Cover pMidEight .small 632 z324 :=
  z312Ok.append z313Ok
def z325 : Cubes := z314.append 245 z315
theorem z325Ok : Cover pMidEight .small 597 z325 :=
  z314Ok.append z315Ok
def z326 : Cubes := z316.append 104 z317
theorem z326Ok : Cover pMidEight .small 319 z326 :=
  z316Ok.append z317Ok
def z327 : Cubes := z318.append 48 z319
theorem z327Ok : Cover pMidEight .small 51 z327 :=
  z318Ok.append z319Ok
def z328 : Cubes := z320.append 606 z321
theorem z328Ok : Cover pMidEight .small 972 z328 :=
  z320Ok.append z321Ok
def z329 : Cubes := z322.append 627 z323
theorem z329Ok : Cover pMidEight .small 1117 z329 :=
  z322Ok.append z323Ok
def z330 : Cubes := z324.append 632 z325
theorem z330Ok : Cover pMidEight .small 1229 z330 :=
  z324Ok.append z325Ok
def z331 : Cubes := z326.append 319 z327
theorem z331Ok : Cover pMidEight .small 370 z331 :=
  z326Ok.append z327Ok
def z332 : Cubes := z328.append 972 z329
theorem z332Ok : Cover pMidEight .small 2089 z332 :=
  z328Ok.append z329Ok
def z333 : Cubes := z330.append 1229 z331
theorem z333Ok : Cover pMidEight .small 1599 z333 :=
  z330Ok.append z331Ok
def z334 : Cubes := z333.append 1599 z332
theorem z334Ok : Cover pMidEight .small 3688 z334 :=
  z333Ok.append z332Ok
def z335 : Cubes := (q23xInput.drop 125)
theorem z335Ok : Cover pMidEight .small 51 z335 :=
  (q23xDone.slice (a:=125) (m:=51) (by decide +kernel)).cover
def z336 : Cubes := q24xInput
theorem z336Ok : Cover pMidEight .small 176 z336 :=
  q24xDone.cover
def z337 : Cubes := q25xInput
theorem z337Ok : Cover pMidEight .small 176 z337 :=
  q25xDone.cover
def z338 : Cubes := (q26xInput.drop 0)
theorem z338Ok : Cover pMidEight .small 49 z338 :=
  (q26xDone.slice (a:=0) (m:=49) (by decide +kernel)).cover
def z339 : Cubes := (q52xInput.drop 93)
theorem z339Ok : Cover pMidEight .small 83 z339 :=
  (q52xDone.slice (a:=93) (m:=83) (by decide +kernel)).cover
def z340 : Cubes := q53xInput
theorem z340Ok : Cover pMidEight .small 176 z340 :=
  q53xDone.cover
def z341 : Cubes := (q54xInput.drop 0)
theorem z341Ok : Cover pMidEight .small 104 z341 :=
  (q54xDone.slice (a:=0) (m:=104) (by decide +kernel)).cover
def z342 : Cubes := (q73xInput.drop 134)
theorem z342Ok : Cover pMidEight .small 6 z342 :=
  (q73xDone.slice (a:=134) (m:=6) (by decide +kernel)).cover
def z343 : Cubes := (q76xInput.drop 112)
theorem z343Ok : Cover pMidEight .small 64 z343 :=
  (q76xDone.slice (a:=112) (m:=64) (by decide +kernel)).cover
def z344 : Cubes := (q77xInput.drop 0)
theorem z344Ok : Cover pMidEight .small 25 z344 :=
  (q77xDone.slice (a:=0) (m:=25) (by decide +kernel)).cover
def z345 : Cubes := (q79xInput.drop 87)
theorem z345Ok : Cover pMidEight .small 32 z345 :=
  (q79xDone.slice (a:=87) (m:=32) (by decide +kernel)).cover
def z346 : Cubes := (q81xInput.drop 36)
theorem z346Ok : Cover pMidEight .small 17 z346 :=
  (q81xDone.slice (a:=36) (m:=17) (by decide +kernel)).cover
def z347 : Cubes := (q82xInput.drop 26)
theorem z347Ok : Cover pMidEight .small 1 z347 :=
  (q82xDone.slice (a:=26) (m:=1) (by decide +kernel)).cover
def z348 : Cubes := (q91xInput.drop 262)
theorem z348Ok : Cover pMidEight .small 250 z348 :=
  (q91xDone.slice (offset:=262) (m:=250) (by decide +kernel)).apply (z334Ok.routeTo (v:=(q91xLeft.drop 262)) (code:=0x0b920b9005fb00a800a6009b0096009400920090008b0088008600840080007e04560455075a075907580757007800750073075000700069092d062e09260b1f04510450044e04480442043d04330431042d0b1b0739073807370920091e0b0d005f073004230422005a00550053004f004d004b00450415041404120410040f040e040c0406040403fe03f903f703f40713091609120702003f090f090903ec03ea03e903e603de03dd03d703d200350031002f002a002803c903c003bd03ba03b003ac03aa08fe0a9505df08f908f6002208f308f103a0039c03960391038f038d038a0389001f037c0019037906b806b708e80011000f000d037803760374037306b2036f036d036b036905da000b0a73035f0a6a035a08e0035003470346034500040343033f033e033b08d70a5a032d032808d40323031f0a4f031d0319031603140312030f030e030d00020000030b03060304030308cf05cf0a47068308cc08ca02fc02f902f702f402ef08c705c802ea02e802e502e402e302e102df08c40a3602dd02db02d902d705c202d3066d066c08bd02c202bd02bc062302ba02b908bc08bb08ba02b402b2066402ac02ab02a902a702a402a202a0029a0298061f061d061b065c065a0292028e028c028a02890618061508b208ae08ad0a170a1508ac063d0a1105bb0a0d063c089d0610060c) (by decide +kernel) (by decide +kernel)) (z334Ok.routeTo (v:=(q91xRight.drop 262)) (code:=0x0b930b91077a00a900a7009c009700950093009100fc0089008700850081007f09330932079b094a0949079a0079007600740072007100db0946062f063805f90452074a044f0449044307470434043200620923073a0b180b1709210733091d0060005c0424072d072c005600540050004e004c0046044104400413041104390741040d042f040503ff03fa03f803f5071407120913004100400910090a042003eb041f03e706f60aaf03d803d3004a00320030002b002903ca03c103be03bb03b103ad03ab070d08fd08fb08fa08f7002308f408f203a1039d039700210390038e06eb0a9c0020001d001a00180a750014001300120010000e06b606b4037506b303720370036e036c036a0366000c08e703600a6b035b08e10351034800090008000503710340036803670a650a5b0359032908d5032403200a50034f034403170315031303100a4c068a00030001030c03070305069208d006870326032508cd0a4502fd02fa02f802f502f008c808c602eb02e902e6030a062a02e202e00a380a3702de02dc02da02d802d6067102cd02cc02c402c302be0625062402d202d10a320a2e0a3102cb02ca066902c102c002aa02a802bf02a302a1029b02990620061e061c08b408b30293028f028d028b061a061906160a1d0a1b027d0a180a160a1408a908a806140a0e089f089e0611060d) (by decide +kernel) (by decide +kernel))
def z349 : Cubes := (q92xInput.drop 0)
theorem z349Ok : Cover pMidEight .small 361 z349 :=
  (q92xDone.slice (offset:=0) (m:=361) (by decide +kernel)).apply (z334Ok.routeTo (v:=(q92xLeft.drop 0)) (code:=0x0274027202670265026302620e66025b025908910a090a070daf024a0a0602470246024305290a040a030dac0daa0a010a000da7023c09fe0da50e59022905280da30da10d9f0d9d0d9b0d990d9809fb09fa0d9509f90d920d900d8e0e560d8c0e53021a086a08690211020a09f5020909f40d7909f305250d770d750e4d0d740d7309f009ee052409ec0d710d6f0d6e0d6d0e4c0d6c09eb09ea0e4b0d6909e80e490d670d650e480d620d610e470d600d5f0e460e4502060e420e410d5909e2085b02000e3f01fd01fb0d580d5709e008580d550d530d4e0e3e01f209dc0d4d0520051e09d90d460d440d420d400d3f0e390e350e3409cf0e320d3601e70e300e2e05b301e309cd0d330d320d300d2e09c80d2b0d2a0e2d0d280e2c0d1f0d1d0d1b0d190e2109c009bf084705ae0e1d084401d2051509b3083d083b0cfb0cf90cf70cf50cf40e1009b009ae08390cf109ad0cee0ced0cec01c50e0f0cdd0e0d01ba01b801b405a7050f050a0508050205000e020e010e0001ae0df9082b05a20828059d059a0597059501a804fc04fb099304fa0cb20cb104f40cad0cac0cab0caa0ca90ca80ca70ca60c97098f0c890c88082201a601a501a401a30c830c820df60c8009890820019d0df20c790194081d0191018f018d081b018b018a0189018701850181017b0177017501730171016b0169016204ed04eb04e904e704e504e104dd04d4015c04cc04ca080408020979014f014a014807fa07f807f207f10141013f013d01340132012f07ea012b06070c2e04c704c504aa04a40559012801270968049e0c0c096609650963095c095a0bec0120011901120110010e010c0106010501010bbc0bbb07a307a100ec00e800e000de00da049704950493048c048a048504840481047f053f053e047804740472046a053c04680466046100cc00c800c700c500c400c300c200c100bf00bd00bb045f045d00b600b400b200b005ff09420940093e0b98077c0b96093b0b94) (by decide +kernel) (by decide +kernel)) (z334Ok.routeTo (v:=(q92xRight.drop 0)) (code:=0x0275027302710270026f026e025d025c025a08920a0a0a080db0024b0dae02480258024408810a050e5d0dad0dab0a020da90da8023d09ff0da60231022a023f0da40da20da00d9e0d9c0d9a0e5809fc0d970d960d940d930d910d8f02210d8d0d7f021b021602150212020b09f808700d8b0d8a0d7805260d890d860d850d840e5509f109ef086109ed0d720d700d830d820e540d810d8009f70d6b0d6a09e90e4a0d680d660d640d630e510e500d7e0d7d0e4f021902180e430d5b0d5a09e30202020101ff01fe02170d7c0d7b086502100d560d540d4f01f4020f09dd01ec01eb09da0e3b0d470d450d430d410e3a0d3e0e360d380e3301ea0d3701e80e310e2f01e501e40d350d3409c90d310d2f0d2d0d2c01e101df0d2901dc0d200d1e0d1c0d1a09c209c10e2001d601d5084501d401d3051609b409b2083c0cfc0cfa0cf80cf60e110cf309b109af01c80cf20cf00cef01c7083801c601c40cde01bc01bb01b901b501b10510050b0509050305010e1608430e1501ce0dfa082c05ac059f059e01ab01aa059601ca08270826082508370ceb0cea04f50ce90ce80ce70ce60ce509ac0ce40ce30ce10ce00cdf01c201c101c001bf01be01bd0c8401a20cdc0cdb083501b701b60c7a0df10195019301920190018e081c018c01b301b2018801860182017c0178017601740172016c016a016304ee04ec04ea04e804e6081504de04d5015d04cd04cb0c5708030c560150014b014907fb07f90147014601420140013e013501330130012d012c096d04c804e404df04ab04a5055a0558015b0dcc04c9049c097709760964095d095b0bed0152014c01130111010f010d01070603010207a607a507a407a2013100e900e100df012e049804960494048d048b04860bb30482048007d407d304790475047307ce0dd20469046700d500cd00c9052e00c6054e054d054c012500c000be00bc00ba045e00b700b500b300b1095e09430941093f093c077d0b9707b00b95) (by decide +kernel) (by decide +kernel))
def z350 : Cubes := (q99xInput.drop 39)
theorem z350Ok : Cover pMidEight .small 473 z350 :=
  (q99xDone.slice (offset:=39) (m:=473) (by decide +kernel)).apply (z334Ok.routeTo (v:=(q99xLeft.drop 39)) (code:=0x0bbf0bbd07a000f900f800f600f4079d00f300f100ef00ed00ea0bb80bb600e700e500e300e200dc0dbe09450600079704880540047c047a04760bb20bb00baf078e0bad0bab0ba90ba70ba504620ba30ba10dbc07820dba0b9f045b0b9e0b9d0b9b0b8e0b8c0b8b07770b8a0b880b8607740b850b830b810b8007700b7e0b7c076e0b7a0b780b760b740b720b710b70076c0b6d0b6c0b6a0b680b660b640b620b600b5e0b5c0b5a076a07690b560b550b5300aa0b500b4f0767076609360b4a0b480b4707640b440b4200a400a300a100a0075f075e0b40008a093407560b3e0b3c0b3a07540b3807530b350b34007d0b310b2f0b2d0b2b0b29007b007a0077006f074e0b26006d006c006a074b0b24092b06330454045306300b22062c044a07490b1d074404370435006500630b1a073d073b05f20b15073607350b110b0f0734091f0061005e0b0b0b0a0b080b060b040b020b000afe005d0afb0af90af70af5042804260af30919072b072807260af00aef0aed0aec0aeb09180ae80ae600580721072000510ae20ae0071f0add0049071e00470043041d041c071c071a0ad9040203fc071809150ad40ad20ad0070f0ace0acd070c0aca070a07090ac80ac707060ac40ac30ac10abf0704070300420abb0701090e090d0ab706fd0ab40ab303ee003e06f90ab003e403e203e103e00906003d003c0aad0905003a003809040aaa06f203d90aa803d5003700360aa60aa50aa30aa10aa00901003406ef003306ec002d002c03cd0a9a0a9806e90026002403c703c503bc05e606e303b703b50a9703ae05e406dd08fc06db0a930a9206d903a908f80a8f03a606d603a40a8e06d406d00a8a06cd0a86039a03990a84039806c806c606c40a810a7f0a7e03930392038b0a7d0a7c038806be03830a7a038006bd001e037d001b037a06bb0017001508eb0a7706b908e906b00a700a6f03640a6d08e40a6c0a6906a906a70a66035d06a5035703560354035208df034c08de034906a2000a0a620341033c03390337069f08da08d90a5f069c069b069a0a5c069806960a580a57032b032a06930a5406900a530321068e068d031c031a068b031103080db705cc06850a49068406800a43067e067c02fe0a4102f60a3f02f302f10a3d02ee02ed0a3a02ec02e7062805c60a39067302d4066e02cf0a330a3002c702c5066a0668066602b50a2c0a29066102b0065e02af02ad029e029c06210a260a230a220657063e0a200a1e02940290028702850617065502810db60653064806460a1308aa06440a0f02780a0b08a608a408a208a00612060f060e) (by decide +kernel) (by decide +kernel)) (z334Ok.routeTo (v:=(q99xRight.drop 39)) (code:=0x0bc00bbe0bba00fa079f00f700f5079e079c00f200f000ee00eb0bb90bb70bb500e600e4079900dd07980499060104900489047e047d047b047707920bb10790078f0bae0bac0baa0ba80ba604630ba40ba20dbd09440dbb0ba0045c0780077f0b9c0b8f0b8d0779077807760b890b87077507730b840b82077207710b7f0b7d076f0b7b0b790b770b750b73045a076d0b6f0b6e09380b6b0b690b670b650b630b610b5f0b5d0b5b0b590b580b5707680b540b520b5109370b4e0b4d0b4c0b4b0b4907650b460b450b4300a5076300a2076207600db90b41075d093505fa0b3f0b3d0b3b07550b390b370b3609310b330b320b300b2e0b2c0b2a07520b280751074f0b27092e006e074d006b074c0b25092c06340068006706390b23062d044b043f0b1e074504380436042e0064073f0b19073c05f30b160b140b130b120b100b0e042c0732091c0b0c07310b090b070b050b030b010aff0afd0afc0afa0af80af6042904270af404210af2072907270af1041e0aee072507240aea0ae90ae707230ae50ae400520ae30ae10adf0ade0adc0adb0048004405f0071d0419040b0ada040303fd03fb0ad60ad50ad30ad107100acf070e0acc0acb070b05ed070807070ac60ac507050ac20ac00abe09110abd0abc0aba07000ab806ff0ab60ab506fc06fb03e80ab20ab103e503e306f806f703df06f503dc0aae06f4003b00390aac0aab06f303da0aa903d603d103d00aa703cf0aa40aa209020a9f06f00a9e06ee06ed002e0a9d03ce0a9b0a9906ea0027002503c803c605e805e703b903b803b606e103af05e50a9605e006dc0a9406da0a9106d803a80a9003a706d703a506d508f506d10a8b0a880a87039b06cb06ca06c90a8306c706c50a820a8006c3039406c2038c06c108ed06c00385038403820381037f06bc037e001c037b0a7908ec00160a7806ba0a7608ea0a740a7106ac03650a6e08e506ab06aa0a6806a80a67035e0a64035806a403550353034e034d034b034a06a308dd0a630342033d033a03380334033203310a60069d0a5e0a5d069905d406970a590695032c06940a5605d30691068f03220a520a51068c031b03180a4d0309068905cd08ce0a4a0a480a460a440a4202ff067b067a06790a40067802f20a3e06770a3c0a3b06760675062905c708c502d50672066f02d00a34066b02c802c60a2f02bb02b702b60a2d0a2a066206600a27065d02ae029f029d062205bf0a240659065802950a210a1f0656029102880286028402830282027f0a1a0649064708ab0a1206450a1006430a0c08a708a508a308a106410640063f) (by decide +kernel) (by decide +kernel))
def z351 : Cubes := (q100xInput.drop 0)
theorem z351Ok : Cover pMidEight .small 303 z351 :=
  (q100xDone.slice (offset:=0) (m:=303) (by decide +kernel)).apply (z334Ok.routeTo (v:=(q100xLeft.drop 0)) (code:=0x0db308970895089308890245023a0238087a0236022b0877022408750874087208710d87021c08660e4e08620d5d085c085909df09de0d510d5001f101ed08510d4c0d4a0d480e3c08500d3c0e380d3909ce084d09cc09ca01e00d240d230d220e2a0d170d160d140e290d110d0f0d0e0d0c0e240e230d090d070e1c0d030e1a0d000cff0e1801cf084209b90840083f09b6083e01c90e0e0ce201c305130cd608310cd4050c05060cd20cd10cd00cce0ccc0cca0cc8082f0cc60cc50e090cc30cc10e080e070cbd0cbb0cba0cb90e030dfe0cb30994082404f704f60cae0ca40ca30ca10c9f0c9d0c9c09910c990c980c9501a7098e098d0c920c900c8e0c8c0c8a0c86098a01a101a00df40df30c7d0c7b019a01840183017f017d08190179016f016d0167016504ef081804d90c730c710c700c6e0c6c0def0dee0c6808100de40de30de20de1097a04ce080b08090de00c5f0c5d0c5c0c5a0c580c540c5209780c4f0c4d0c4b0c4909750c46015801570c430c410c400ddd0c3f0c3d08000c3a0155015301510c37014e0c350c3307f707f507f30144014307ee07ec013b013901370136057507e807e607e50c2d07e407e304bb07e004b804b407dd0c2b0c2a0c290c270c250c240c220c200c1e0c1b0c1907d507d107cf0c170c150c130dce07c607c407c30c0e0967049d07bc07ba07b80c0a0c080c060c040c0207b507b30c000bfe0bfd09610bfa0bf80bf60bf40bf20bf00bee0be90be80be60be40be20dcb0bdf0bdd0bdb0bda0dc80bd80dc60dc40bd50954011d0dc3011c011b01170bd00bce0bcc0dc20bc90bc701160bc50bc40115011401080bc1094d) (by decide +kernel) (by decide +kernel)) (z334Ok.routeTo (v:=(q100xRight.drop 0)) (code:=0x0db4089808960894088a0e5e023b0239087b0879022c02260225022302220527021e0d88086b0867086305b70d5e085d09e1085708560d520855085301ee052305210d4b0d490e3d051f0d3d0d3b0d3a051d051c084c09cb084b051a05190e2b0d210d1805180d150d130d120d100e280d0d0e250d0b0d0a0d080d040e1b0d020d010e190cfe0e1201cc01cb084109b809b709b5083a051409ab08360832051205110cd5083005070cd3050505040ccf0ccd0ccb0cc904fd0cc70e0b0e0a0cc40cc20cc00cbf0cbe0cbc0e060e050e040dff0cb4099504f904f8060a04f30ca504f20ca20ca00c9e09920c9b0c9a09900c960c94082304f10c930c910c8f0c8d0c8b0c870c8508210c810df50c7f0c7e0c7c0df009880c780180017e081a017a0170016e0168016604f0060904da04d60c7204d20c6f0c6d0c6b0c6a0c690de60de50c630c620c6104cf0608080c080a0c6008080c5e08070c5b0c590c550c530c510c500c4e0c4c0c4a0c480c4708010c450c440c420ddf0dde0ddc0c3e0c3c0c3b07fe07fd0c390c3807fc0c360c340c3207f607f4014507f007ef07ed013c013a013807eb07e904c604c304c204c104c004bf04bc07e104b904b507de0c2c04b007dc0c280c260ddb0c230c210c1f0c1c0c1a07d607d207d00c180c160c140dcf07c707c50dcd0c0f049f060507bd07bb07b90c0b0c090c070c050c0307b607b40c010bff09620bfc0bfb0bf90bf70bf50bf307b10bef0bea09590be70be50be30be10be00bde0bdc0dca0dc90bd90dc70bd70bd60bd40bd30bd207ad0bd1011807ac0bcf0bcd0bcb0bca0bc807aa0bc60dc007a907a807a70bc2094e) (by decide +kernel) (by decide +kernel))
def z352 : Cubes := (q107xInput.drop 312)
theorem z352Ok : Cover pMidEight .small 200 z352 :=
  (q107xDone.slice (offset:=312) (m:=200) (by decide +kernel)).apply (z334Ok.routeTo (v:=(q107xLeft.drop 312)) (code:=0x05540126055207b7095f0bf10beb0957095501220121011e07ab0952010a095100ff00fd0dbf094b09470bb4048f048e048707930471046f046e046d046c046b078900d607880539053700d400d3053500d2053400d000cf00ce00b807810b9a077e0b99077b0939045800ab009e009a0098008e008c0457075b092f06320631092909270b210b20062b044c04460444043e0746043b043a006609250b1c07400924073e0922091a042b042a005b00590057041a041704160ad80ad704090407040003f603f30917071507110ac903f10ab9090b03ef03ed090703db03d408ff03cb03c306e806e706e603c203bf03b303b206e006df06de0a8d0a8c06cf0a8906ce0a8503a2039f039e03950387038606b506b106af06ae0a7206ad0362036108e2035c06a10007000603350a610333032f032e0a5503270a4e08d208d1068806860a4b06820681067f0302030002fb062606740a3508c3067002ce08bf02c902b808b80a2b02b302b108b60a2808b502a50297029602800a1c08b008af027e027c027b027a0279064e064c064a0613) (by decide +kernel) (by decide +kernel)) (z334Ok.routeTo (v:=(q107xRight.drop 312)) (code:=0x07c007bf05530604096007b207af0958095607ae0dc5011f0dc10953010b0bc3010000fe00fb094c09480602079607950794048307910470078d078c078b078a053b04650464053a05380536046007870786078500d10784078300b900af05fe05fd093d05fc093a0459076b009f07610099008f008d075c00830930063b063a092a0928063706360635044d044704450748043c07430742043005f805f705f605f505f405f1091b072f072e0425072a0722041b0418071b07190db8040a040804010717071605ef05ee091405ec03f203f0090c06fe06fa090806f10903090003cc03c405eb05ea05e906e506e403b406e205e305e205e106d306d205de05dd05dc08f003a306cc08ef08ee0a7b06bf037705db05d905d805d705d6036308e608e306a608dc06a008db033605d5069e033008d808d608d3031e05d205d105d005ce05cb08cb05ca05c9067d030108c9062705c505c405c308c208c108c008be066708b905c108b70665066305c0065f02a6065b0a2508b105be05bd05bc065406520a1906510650064f064d064b0642) (by decide +kernel) (by decide +kernel))
def z353 : Cubes := (q108xInput.drop 0)
theorem z353Ok : Cover pMidEight .small 155 z353 :=
  (q108xDone.slice (offset:=0) (m:=155) (by decide +kernel)).apply (z334Ok.routeTo (v:=(q108xLeft.drop 0)) (code:=0x0276026d026c089a0899025e0db2088f088d025302520db1088802510e630e62025008830e610e6002490e5c0e5a023e087d0237023402320878022f087602200e52086d021d021405b909f2020809e509e4085f0205020301fa01f701f501f301ef09db09d709d509d30e3709d001e901dd01da05b209c60e2709c40e2209bd0e1e05b009bc0e170e1309a905a8050d0e0c09a409a209a005a4099a0998082d0dfb09960df701ac05a0059b0caf098b019e019b0197019608170816081404db04d7081304d009860ded098409820deb0980097e08110de80de7097b058c058b05890587058308050973097107ff096e07e704bd04ba04b604b204b104af07da04ac096c07d80dd9096a0dd707d70dd404a804a6056f056d04a10dd30dd0056c056b056a05680566056305620129096907c205560555) (by decide +kernel) (by decide +kernel)) (z334Ok.routeTo (v:=(q108xRight.drop 0)) (code:=0x02770db5089c089b0e67025f02560890088e088c088b0e650e640887088608850884024e024d08820e5f08800e5b087f087e087c0235023309fd02300e570873086f086e086c086808640d76086009e60e440e40085e0204085a01f801f6085401f0052209d809d609d409d209d1084f084a01db0849051b09c50e2609c309be0e1f0846051709bb0e1409aa0833050e04ff04fe09a309a1082e099b09990dfd0dfc09970df8082a0829059c0cb0098c081f019c0198081e04e304e204e004dc04d804d304d109870812098509830dec0981097f0dea0de9097d097c080f080e058a0588080d0806097409720970096f04c404be07e204b704b307df07db04ae04ad07d905700dda096b0dd80dd60dd504a904a704a3056e04a204a00dd107cd07cc07cb0569056707ca07c907c80c120c11055707c1) (by decide +kernel) (by decide +kernel))
def z354 : Cubes := (q113xInput.drop 236)
theorem z354Ok : Cover pMidEight .small 102 z354 :=
  (q113xDone.slice (offset:=236) (m:=102) (by decide +kernel)).apply (z334Ok.routeTo (v:=(q113xLeft.drop 236)) (code:=0x0266026402610260024f024c0242022e022d021f021305b8020709e70d5c01fc01f9084e01e605b401de0d060d0505af01d101d009ba0cfd05ad01cd099f099e05a50cb8099d099c0cb70cb60cb501ad05a305a105990598019f019901640c670c660c650c64058605850584015f058205810580015e057f01560154014d0c1d0565056405610560055f055e055d055c055b05510550054f0c100c0d011a0109010401030950094f04920491053d05330532053100cb053000ca052f052d052c052b052a00ae009d0082007c) (by decide +kernel) (by decide +kernel)) (z334Ok.routeTo (v:=(q113xRight.drop 236)) (code:=0x026b026a02690268025702550254024002410228022705ba020e09f60d7a020d020c085205b605b501e20d270d26084801d901d809c70d2505b101d709a809a708340cda09a609a50cd90cd80cd705ab05aa05a901b005a601a901af060b0c770c760c750c740593059205910590058f0161058e0160058d0594015a01590c31057e057d057c057b057a05790578057705760574057305720c300c2f012401230571012a07be0606049b049a054b054a0549054800d9054705460545054405430542054100d800d700ad00ac) (by decide +kernel) (by decide +kernel))
def z355 : Cubes := z335.append 51 z336
theorem z355Ok : Cover pMidEight .small 227 z355 :=
  z335Ok.append z336Ok
def z356 : Cubes := z337.append 176 z338
theorem z356Ok : Cover pMidEight .small 225 z356 :=
  z337Ok.append z338Ok
def z357 : Cubes := z339.append 83 z340
theorem z357Ok : Cover pMidEight .small 259 z357 :=
  z339Ok.append z340Ok
def z358 : Cubes := z341.append 104 z342
theorem z358Ok : Cover pMidEight .small 110 z358 :=
  z341Ok.append z342Ok
def z359 : Cubes := z343.append 64 z344
theorem z359Ok : Cover pMidEight .small 89 z359 :=
  z343Ok.append z344Ok
def z360 : Cubes := z345.append 32 z346
theorem z360Ok : Cover pMidEight .small 49 z360 :=
  z345Ok.append z346Ok
def z361 : Cubes := z347.append 1 z348
theorem z361Ok : Cover pMidEight .small 251 z361 :=
  z347Ok.append z348Ok
def z362 : Cubes := z349.append 361 z350
theorem z362Ok : Cover pMidEight .small 834 z362 :=
  z349Ok.append z350Ok
def z363 : Cubes := z351.append 303 z352
theorem z363Ok : Cover pMidEight .small 503 z363 :=
  z351Ok.append z352Ok
def z364 : Cubes := z353.append 155 z354
theorem z364Ok : Cover pMidEight .small 257 z364 :=
  z353Ok.append z354Ok
def z365 : Cubes := z355.append 227 z356
theorem z365Ok : Cover pMidEight .small 452 z365 :=
  z355Ok.append z356Ok
def z366 : Cubes := z357.append 259 z358
theorem z366Ok : Cover pMidEight .small 369 z366 :=
  z357Ok.append z358Ok
def z367 : Cubes := z359.append 89 z360
theorem z367Ok : Cover pMidEight .small 138 z367 :=
  z359Ok.append z360Ok
def z368 : Cubes := z361.append 251 z362
theorem z368Ok : Cover pMidEight .small 1085 z368 :=
  z361Ok.append z362Ok
def z369 : Cubes := z363.append 503 z364
theorem z369Ok : Cover pMidEight .small 760 z369 :=
  z363Ok.append z364Ok
def z370 : Cubes := z365.append 452 z366
theorem z370Ok : Cover pMidEight .small 821 z370 :=
  z365Ok.append z366Ok
def z371 : Cubes := z367.append 138 z368
theorem z371Ok : Cover pMidEight .small 1223 z371 :=
  z367Ok.append z368Ok
def z372 : Cubes := z370.append 821 z371
theorem z372Ok : Cover pMidEight .small 2044 z372 :=
  z370Ok.append z371Ok
def z373 : Cubes := z372.append 2044 z369
theorem z373Ok : Cover pMidEight .small 2804 z373 :=
  z372Ok.append z369Ok
def z374 : Cubes := (q26xInput.drop 49)
theorem z374Ok : Cover pMidEight .small 127 z374 :=
  (q26xDone.slice (a:=49) (m:=127) (by decide +kernel)).cover
def z375 : Cubes := (q27xInput.drop 0)
theorem z375Ok : Cover pMidEight .small 134 z375 :=
  (q27xDone.slice (a:=0) (m:=134) (by decide +kernel)).cover
def z376 : Cubes := (q54xInput.drop 104)
theorem z376Ok : Cover pMidEight .small 72 z376 :=
  (q54xDone.slice (a:=104) (m:=72) (by decide +kernel)).cover
def z377 : Cubes := (q55xInput.drop 0)
theorem z377Ok : Cover pMidEight .small 101 z377 :=
  (q55xDone.slice (a:=0) (m:=101) (by decide +kernel)).cover
def z378 : Cubes := (q73xInput.drop 140)
theorem z378Ok : Cover pMidEight .small 1 z378 :=
  (q73xDone.slice (a:=140) (m:=1) (by decide +kernel)).cover
def z379 : Cubes := (q77xInput.drop 25)
theorem z379Ok : Cover pMidEight .small 61 z379 :=
  (q77xDone.slice (a:=25) (m:=61) (by decide +kernel)).cover
def z380 : Cubes := (q79xInput.drop 119)
theorem z380Ok : Cover pMidEight .small 25 z380 :=
  (q79xDone.slice (a:=119) (m:=25) (by decide +kernel)).cover
def z381 : Cubes := (q81xInput.drop 53)
theorem z381Ok : Cover pMidEight .small 23 z381 :=
  (q81xDone.slice (a:=53) (m:=23) (by decide +kernel)).cover
def z382 : Cubes := (q82xInput.drop 27)
theorem z382Ok : Cover pMidEight .small 1 z382 :=
  (q82xDone.slice (a:=27) (m:=1) (by decide +kernel)).cover
def z383 : Cubes := (q83xInput.drop 4)
theorem z383Ok : Cover pMidEight .small 1 z383 :=
  (q83xDone.slice (a:=4) (m:=1) (by decide +kernel)).cover
def z384 : Cubes := (q92xInput.drop 361)
theorem z384Ok : Cover pMidEight .small 151 z384 :=
  (q92xDone.slice (offset:=361) (m:=151) (by decide +kernel)).apply (z373Ok.routeTo (v:=(q92xLeft.drop 361)) (code:=0x06b104460293029206ad044306ac06ab06a806a6043f000e000d0291000a028f028e028b02890434028602840281035206a3096406a10430069c069b042e027b02790277042d06970695027602740270069306910002026e095e02640262068c068b0260025e034d068706850959067e067d041e025402520250067302470245024302400419023c09540237041203b103b0022d022c022b02290224040d066e0345066d066c066b06650406021e0405021d03440660040303430214021303fe020e020c03a80208020702050203020103f301ff039f01f701f401f206550945094401f001ee0652065103ef01e8039c01e101e00940093c0647064601d7064501d403dc01d001cc03d901c90399039703cd093701c4033b033a0339033803cc0933062e03910629062703c30623) (by decide +kernel) (by decide +kernel)) (z373Ok.routeTo (v:=(q92xRight.drop 361)) (code:=0x06e4045e06af044506ae0444098306e206a906a70019000f0016000c000b0290043a028c028a028802870285028206a506a406a209630280069d0962027d027c027a0278069906980696042c02750271069406920003026f095f02650263042504240261025f095c06880686095a067f042102560255025302510249024802460244041a0672023d09550238041303b20000022e068a025b04100225095809520951067909570678094b0220021f024d024c0661067102390218023302320210020f020d03a903fb03fa02060204020203f4020003a001f801f501f309460654065301f101ef094301ed01ea01e9039d01e203ea0941093d093b01d901d801d601d501d201d101cd0642039b039a0398064001c801c503d5063f063e063d063c01c7062f0392062a062806260624) (by decide +kernel) (by decide +kernel))
def z385 : Cubes := q93xInput
theorem z385Ok : Cover pMidEight .small 512 z385 :=
  q93xDone.apply (z373Ok.routeTo (v:=q93xLeft) (code:=0x0a3f0ace0a3d0a3c08c10a3a0aca0ac8055e013008c0031508bd0313031208bc08ba08b808b608b408b308b208b108af08ad08ab08aa08a808a60ac708a408a208a10ac60a32053b01260125012401200535011a0118011601140112053205310111089f089e089c089b0110010f010e010d052e010a052d0107052c0106052b0105089905290102010100ff00fd00fb00f900f60333089505260a2e0a2d05200a2c0a2b088f0a2a088c0a290a270a260ac10a240a220a20088a08880a1e0a1c0abf0a1b0abc0aba0ab80310088508830881087f087d087b087908770875087408720870086e086c0a18086a08690868086608650ab500ea00e800e500e0037a08630a160860085e0512085c085a00da00d80858050e00d600d400d1085408510850084f0a120a11084c084a0a0f08470a0d08460a0b084408430a0808410a0609fe09fc09fa0ab209f809f70aaf0aad037308320830082e082c082a0828082608240822082109eb08180816081408130812081109e7080f080d080b0aa500c800bf00bd09e307fc07fa09df07f707f500b507f307f100b300b100af00a900a700a200a0009e009c0a9e07e409dc09db04df04de07e207e007df030807de09d807dd09d707db09d507d909d307d807d707d604d509d107d507d309cf09ce09cc09cb09ca09c809c60a9c0a9b0a990a980a9704d204d0030707cc07cb04be04ba04b904b807c907c707c609bf07c507c407c207c007be07bc07bb07ba07b907b807b609be07b307b107b007af07ae09bd07ac07aa07a807a607a507a407a307a207a0079e079c079a079904b604b5009b0797079509bc0a9004b409ba04b204b0009400930091008f008d008b09b909b8008907900084036d078c078b078907870786078507840a8e07820780077f077d0080007c00790077077b0076007507790777077600720070006f09b209b1049b03ac0300076909a7049202fa02f802f702f602f502f402f302f102f002ee005f02ed09a0075e075c048c02ec048a04890756075407520750099f0057074d099d074b074904870747099b074407420740073e073c099a07390483004f004b004900470045004300410736073407320731003a00380365072d09970993047602dc02da02d802d602d402d207230721046f071a0718071607140712046d046b070d070b098702c904670707070507030702070006fe06fc02c5002f002d02c4002a00280026002406f206f006ee06ec06ea04610460001e06e8045f001702c2098206e106e002bf02bd035c098002bc097d045c06dc097b06da06d902bb02ba02b902b502b402b302b102af0978097706d706d606d402ad06d202aa06cc06ca06c906c806c306c206c1044c06bf06be06bc06ba02a402a1044b029d029b029a029802970015029506b906b806b706b406b2) (by decide +kernel) (by decide +kernel)) (z373Ok.routeTo (v:=q93xRight) (code:=0x0a400acf0a3e0acd0a3b0acc0ad60ac9055f013108e2031608be031405560a3708bb08b908b708b508de0a4808dd08b008ae08ac0a3608a908a7012d08a508a30a34014d0a33012a0127014c014b01210570011b0119011701150113013e013d013c08a00530089d052f013b013a01390138010c010b010901080137013601350134089a052a01330384010000fe00fc00fa00f700f508960527052108940893089208910890088e088d0ac40a280ac30ac20a250a230a21088b08890a1f0a1d0ac00abe0abd0abb0ab900ef0886088408820880087e087c087a087808760a1908730871086f086d086b0a170ab70ab60867051900ec00eb00e900e600e100df086408620861085f00de085d085b00db00d90859050f00d700d500d2085508520a140a13084e084d0a10084b084908480a0e0a0c08450a0a0a090ab408420a07083b09fd09fb0ab309f90ab10ab00aae030b08330831082f082d082b082908270825082309ee081a08190817081509ea09e909e804f80810080e080c00cc00c900c000be00bc07fd07fb07f907f807f600b607f407f200b400b200b000aa00a804e700a1009f009d050608400a050a0405050a030a0207e104db0a9d083f0a01083e0a0007dc09d607da09d4083d083c09ff04d609d209d007d409f409f309cd09f209f109c909c709f00aaa0a9a0aa90aa80a9604d104c70820081f09c104fa04f909ec07ca07c8081e081d081c081b07c307c107bf07bd080908080807080607b707b507b407b2080509e60804080307ad07ab07a907a70802080109e5080007a1079f079d079b07ff00c700c600c5079807960aa30aa204f009bb04b304b100b900b800920090008e008c09e209e100b70aa10085078d07ee09de078a078807ed07ec07eb00ae0783078109b5077e00ab007d007a007807e800a600a5077a077800740073007100a4006b006a037209ae0301076a09a8049309a602f90069006800670766006202f2006102ef0060005c0760075f075d075b075a0759005b0757075507530751074f0058074e099e074c074a099c07480746074507430741073f073d073b073a04840050004c004a0048004600440042073707350733003e003b0039072f099909980994047702dd02db02d902d702d502d307240722071c071b07190717071507130034070e0988070c070a046807090708070607040986070106ff06fd00300462002e002c002b00290027002506f306f106ef06ed06eb00210020001f06e9001d0018047507290728047402c002be02e002df04730991047206dd06db097a045902d102d002cf02b602ce02cd02b202b00720071f071e045506d502ae045306ce06cd06cb06f9098506f706f60984046306c0096d06bd06bb02c606f506f4029e029c02c3029900230022029606e706e606e506b506b3) (by decide +kernel) (by decide +kernel))
def z386 : Cubes := (q94xInput.drop 0)
theorem z386Ok : Cover pMidEight .small 106 z386 :=
  (q94xDone.slice (offset:=0) (m:=106) (by decide +kernel)).apply (z373Ok.routeTo (v:=(q94xLeft.drop 0)) (code:=0x062206210af30af2092809270a7b01ac0aee01a401a0019e09230920032e091e091c0aea018f018805ed032d09150a68032b09140a6501820a60018009120910090e017a090c017301710328090a09080326032509060a5b0a5909030a57016b090108ff0adf015d08fd031f031e08fa031c08f508f308f208f108ef08ee0a4e0add015708e508e30152015005710149014701450143013f03830381031708db08da08d908d708d508d408d308d208d1056a0a4508cf0a4308cd08cc08cb08ca0a4208c708c508c30ad50ad40ad20a4108c20ad0) (by decide +kernel) (by decide +kernel)) (z373Ok.routeTo (v:=(q94xRight.drop 0)) (code:=0x01bf01be0620061f0929092a061a01b101b001a501a1019f09240aeb0603091f091d019601900189091a0ae809160919032c0a660ae501830ae3018109170911090f018c017801740172090b0a5c0909032705b2090709050a5a09040a58016c090209000162015e0a52032008fc08fb031d08f608f40a510a5008f00a4f0ade0a4d015808e608e401530151014e014a0148014601440140031b0318031a08f908f808f7056c08d60a4b08ed08ec08eb056b08d00a4408ce08ea08e908e80a4a08c908c808c608c40ad90ad80a490ad708e70ad1) (by decide +kernel) (by decide +kernel))
def z387 : Cubes := (q100xInput.drop 303)
theorem z387Ok : Cover pMidEight .small 209 z387 :=
  (q100xDone.slice (offset:=303) (m:=209) (by decide +kernel)).apply (z373Ok.routeTo (v:=(q100xLeft.drop 303)) (code:=0x05520550054e054c054a054805430541053e053c011e011d011c03bf0524052300f400f2051e051d051c00e2051300cf0375050905080a15030c0503050004ff04fd04fc09ed00c400c300c200c100bb00ba00ad07e604e5037004e40a9f04e204e109d904d904ce0a9404cc0a9204cb04c909c504c504c304c207cd04c004bf09c004b7008804ac09b604aa04a804a604a40082007f007e007b006e09b303ad049a0304030204980497076c09ab09a9076407630761005a005902e5047d047b04790478099502e1098f0471098d0725098c003500330465001a045d097e045a06de02b80979035802ab0451097504500972097102a20447096b0008043502830007035004310965069e0272068e026c026b04270268068d0426025c068404220420067a0956024b0241023e02340414022f040f0226040e0346040a0950066a02150211020a03a603ae03a506580340094803f603f501fd01fb03a303a101f903f203f003ee01e5094203e803e703df03de03dd01ce03da01ca03d6093803d103cf0637039509350931092f092e092c063003c803c603c5092b039303c1038f038e) (by decide +kernel) (by decide +kernel)) (z373Ok.routeTo (v:=(q100xRight.drop 303)) (code:=0x05530551054f054d054b0549054405420a35053d011f053805370ac5052503110332051f030f030e0a1a0517051400d00376050a030d0507085305040835083404fe09ef04fb04f604f504f404f304f204f104e9030a04e6037109dd07e504e3030904e004da04cf0a9504cd0a93032f04ca04c804c604c4036f04c109c309c204bb036e04ae04ad09b704ab04a904a704a5008304a104a0049f049e09b403b709af036c0303049902ff09ad09ac0494049009a103670758048802e6047e047c047a02e4099603630362098e0727072602cc046e09890466001b02c1097f06df035b045806d8035902ac0452097609740973044f02a30448096c0009043604330432035109670966042f02730960026d034e026a026902670266025d042306810257034b041c041b0242023f0235041502300228022709530347040b0409094f02160212020b03af065a094a0659034103f803f7094701fe01fc03a403a201fa01f603f101e701e601de064d064c03e0093a01d301cf03db01cb0641093903d203d00638039609360932093003ca092d063103c903c7033603c403940625039003c0) (by decide +kernel) (by decide +kernel))
def z388 : Cubes := (q101xInput.drop 0)
theorem z388Ok : Cover pMidEight .small 124 z388 :=
  (q101xDone.slice (offset:=0) (m:=124) (by decide +kernel)).apply (z373Ok.routeTo (v:=(q101xLeft.drop 0)) (code:=0x01c301bb0a8b01b7061d0af00a8901b601b301b2038c06180a850a8306160a800a7e0aef06150a7a01a801a701a6060e060c06090a76060806060a74019d019c019b019a0198060105ff05fd0a6f05f805f605f40a6e0a6d0a6b0195019405ef0ae90191018d05eb05e905e605e405e205dc05da05d80ae705d405d005ce05cc05ca05c50a640a6205bf017e017c05bc05ba017b05b805b605b501790176017505ae05ac05aa05a80a560169016701650163059e059c059a05980a550161015f015c0323032105930591015a01590588058505830581057f057a0578015408df0573014f014103340a460560055d055c055a08bf05570554) (by decide +kernel) (by decide +kernel)) (z373Ok.routeTo (v:=(q101xRight.drop 0)) (code:=0x0a8d01bc0a8c01b8061e0af10a8a0a8801b4061b038d06190a860a840a820a810a7f0a7d01ab0614061209250611060f060d0a780a77038a06070a750a730a720a700aec06040602060005fe05fc05f905f705f505f305f20a6c091805f105f00a6a05ee018e018705ea05e705e505e305dd05db05d90a6705d505d105cf05cd05cb05c605c40a6305c0017f017d05bd05bb0a5f05b905b70a5e0a5d017705b305af05ad05ab05a905a5016a016801660164059f059d059b05990596059501600a5403240322059405920adb0ada03850586058405820580057b057905750319057405720142056f056e0a38012f0380055b055905580555) (by decide +kernel) (by decide +kernel))
def z389 : Cubes := (q108xInput.drop 155)
theorem z389Ok : Cover pMidEight .small 277 z389 :=
  (q108xDone.slice (offset:=155) (m:=277) (by decide +kernel)).apply (z373Ok.routeTo (v:=(q108xLeft.drop 155)) (code:=0x01b5092601ad0a79061301a20610060a0921060505fb05fa091b019205ec05e805e005de05d605d205c905c7091305c105be090d032905b005a6016f05a30ae105a1016d0597058f058d058c058a015b0587057d057c0156015508dc056d05680ad301320564056305610546012e053f012b012801230122053605330104010300f80a310a3005220a2f00f3051a00ed00e70516051500dd00dc00d30856083a08390836050100cb00ca07fe0aa004ee04ec04eb04ea07e900ac07e709da04dc04d704d4033007d107cf07ce030604bc009a00990097009504af0791078e03050086077c0081049d0774077307720770049c076e076d09b003ab02fe02fd09aa02fc02fb006500640063005d09a509a409a309a2048f048d048b04850056005500540053005102eb02ea02e902e8003d003c02e703aa072e072b02e302e202de0470071d0711098b098a070f02cb02ca06fa02c802c70031001c0981045b02b7045606d306d106cf06c602a902a802a7044d02a602a502a0029f0294001400130441001200110010043c096a043b0438028d09690968069f027f027e068f0006000500040001025a095b0682068002590258041f024f024e06750674023b023a02360231022a066f040c066906680223022202210407021c021b021a02190217065e065d0400065b020903a703f90949065601ec01eb01e401e3039e064e01df064b01dd01dc01db01da064a064803e1064303d701c603d403d303ce06340934063303cb062d062b03c2) (by decide +kernel) (by decide +kernel)) (z373Ok.routeTo (v:=(q108xRight.drop 155)) (code:=0x061c061701ae01aa01a90aed038b060b09220a7103890388038701930386018605e105df05d705d30ae605c805c305c20ae405b4032a05b105a705a40ae205a20ae005a008fe0590058e0adc058b058908e1057e08e005770576038208d805690567056605650acb0562054705450540012c0129053a0539037f0534089808970528037e037d037c037b0887051b00ee05180379037805110510050d03740aac0aab0aa70aa604f7080a0aa409e004ef04ed07f007ef07ea04e800a307e304dd04d8033104d307d207d009c40a9104bd0794079300980096008a0792078f0a8f008704a304a2077503b8006d006c0771076f03b603b503b403b304960495076b07680767006607650491005e036b036a036903680762048e0366048607380482048104800052004e004d0040003f047f0730003700360364072c072a0992099003610360046c035f035e0710046a046906fb06f80464003206e3035d097c0457035a0454035706d006c70970044e096f096e06c506c4044a044906b606b006aa04420440043e043d035603550354043904370353034f06a0069a09610690042b042a04290428095d06890683034c067c067b034a0677041d0676024a04180417041604110670034903480408094e094d094c066706660664066304040662065f04020401065c03ff03fd03fc0342033f06570650064f03ed03ec03eb033e03e903e603e5093f03e4093e03e3064903e2064403d8063b063a063906360635033d033c06320337062c0335) (by decide +kernel) (by decide +kernel))
def z390 : Cubes := (q113xInput.drop 338)
theorem z390Ok : Cover pMidEight .small 23 z390 :=
  (q113xDone.slice (offset:=338) (m:=23) (by decide +kernel)).apply (z373Ok.routeTo (v:=(q113xLeft.drop 338)) (code:=0x03bb03ba03b901bd01ba01b90a7c01a30197018501840a61016e0a4c0a3900e400e308380837050209f609f509e4) (by decide +kernel) (by decide +kernel)) (z373Ok.routeTo (v:=(q113xRight.drop 338)) (code:=0x03be03bd03bc01c201c101c00a8701af0199018b018a0a6901700a530a4700f100f0050c00ce03770857050b00cd) (by decide +kernel) (by decide +kernel))
def z391 : Cubes := z374.append 127 z375
theorem z391Ok : Cover pMidEight .small 261 z391 :=
  z374Ok.append z375Ok
def z392 : Cubes := z376.append 72 z377
theorem z392Ok : Cover pMidEight .small 173 z392 :=
  z376Ok.append z377Ok
def z393 : Cubes := z378.append 1 z379
theorem z393Ok : Cover pMidEight .small 62 z393 :=
  z378Ok.append z379Ok
def z394 : Cubes := z380.append 25 z381
theorem z394Ok : Cover pMidEight .small 48 z394 :=
  z380Ok.append z381Ok
def z395 : Cubes := z382.append 1 z383
theorem z395Ok : Cover pMidEight .small 2 z395 :=
  z382Ok.append z383Ok
def z396 : Cubes := z384.append 151 z385
theorem z396Ok : Cover pMidEight .small 663 z396 :=
  z384Ok.append z385Ok
def z397 : Cubes := z386.append 106 z387
theorem z397Ok : Cover pMidEight .small 315 z397 :=
  z386Ok.append z387Ok
def z398 : Cubes := z388.append 124 z389
theorem z398Ok : Cover pMidEight .small 401 z398 :=
  z388Ok.append z389Ok
def z399 : Cubes := z391.append 261 z392
theorem z399Ok : Cover pMidEight .small 434 z399 :=
  z391Ok.append z392Ok
def z400 : Cubes := z393.append 62 z394
theorem z400Ok : Cover pMidEight .small 110 z400 :=
  z393Ok.append z394Ok
def z401 : Cubes := z395.append 2 z396
theorem z401Ok : Cover pMidEight .small 665 z401 :=
  z395Ok.append z396Ok
def z402 : Cubes := z397.append 315 z398
theorem z402Ok : Cover pMidEight .small 716 z402 :=
  z397Ok.append z398Ok
def z403 : Cubes := z399.append 434 z400
theorem z403Ok : Cover pMidEight .small 544 z403 :=
  z399Ok.append z400Ok
def z404 : Cubes := z401.append 665 z402
theorem z404Ok : Cover pMidEight .small 1381 z404 :=
  z401Ok.append z402Ok
def z405 : Cubes := z403.append 544 z404
theorem z405Ok : Cover pMidEight .small 1925 z405 :=
  z403Ok.append z404Ok
def z406 : Cubes := z405.append 1925 z390
theorem z406Ok : Cover pMidEight .small 1948 z406 :=
  z405Ok.append z390Ok
def z407 : Cubes := (q27xInput.drop 134)
theorem z407Ok : Cover pMidEight .small 42 z407 :=
  (q27xDone.slice (a:=134) (m:=42) (by decide +kernel)).cover
def z408 : Cubes := (q28xInput.drop 0)
theorem z408Ok : Cover pMidEight .small 106 z408 :=
  (q28xDone.slice (a:=0) (m:=106) (by decide +kernel)).cover
def z409 : Cubes := (q55xInput.drop 101)
theorem z409Ok : Cover pMidEight .small 64 z409 :=
  (q55xDone.slice (a:=101) (m:=64) (by decide +kernel)).cover
def z410 : Cubes := (q77xInput.drop 86)
theorem z410Ok : Cover pMidEight .small 43 z410 :=
  (q77xDone.slice (a:=86) (m:=43) (by decide +kernel)).cover
def z411 : Cubes := (q79xInput.drop 144)
theorem z411Ok : Cover pMidEight .small 25 z411 :=
  (q79xDone.slice (a:=144) (m:=25) (by decide +kernel)).cover
def z412 : Cubes := (q81xInput.drop 76)
theorem z412Ok : Cover pMidEight .small 21 z412 :=
  (q81xDone.slice (a:=76) (m:=21) (by decide +kernel)).cover
def z413 : Cubes := (q82xInput.drop 28)
theorem z413Ok : Cover pMidEight .small 2 z413 :=
  (q82xDone.slice (a:=28) (m:=2) (by decide +kernel)).cover
def z414 : Cubes := (q84xInput.drop 0)
theorem z414Ok : Cover pMidEight .small 1 z414 :=
  (q84xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z415 : Cubes := (q94xInput.drop 106)
theorem z415Ok : Cover pMidEight .small 273 z415 :=
  (q94xDone.slice (offset:=106) (m:=273) (by decide +kernel)).apply (z406Ok.routeTo (v:=(q94xLeft.drop 106)) (code:=0x021c079a066f01040217066e0100066a06690668066606640519077f0518051700f100eb00e900e100df00dd063d01b100d0062900c600c00619061700bc00b800b600b400b201ae01ac060900a604db04da00a104d801a801a601a40756009604ad008b008905e905e70088048f048d048b07450083008005e4073f05e205e0007801e604390738007200700736042a0734041005d405d20730072f072a0061005c005a05c905c805c507210720071e05b605b4071b07160715071305aa071205a80054004d004c004a00440710070e003f003e003c0363036205a4070b01da035f059f059c0703070006fd06fb059a003806f506f306ec003106e905940592059106e6019f01d5058c01d401d301d206dd0203019201d0019102ed06d6058306d5018e018c018701cb06d302d6057f018506d1057e0019057d057b057a06cf06ce06cc06ca06c8017e017c00160177057706c606c50014000d0176000b0009017202a905750170016d01c001be0570056f06b70165056d00040000056b05690567015f015d028406ac056106a7015106a30271020e020c01480147014606a20559014306a10554069e069d069c069a014106980696013c013a025f025c0695069306910134012d01290120011e0551054e020901fd011a01b9022105470545024d0543068a0112011001f90240053f053d023e06820680023d023c053c053a053801f3010601b50676067502200673052f052e01b30528067105270526022601f0) (by decide +kernel) (by decide +kernel)) (z406Ok.routeTo (v:=(q94xRight.drop 106)) (code:=0x021f079b07990219021807980101066b066d07970667051d00f6079400f400f300f200ec00ea00e200e000de00e7077800dc062a00c700c1061a061800bd00b900b700b500b3060e01ad060a00a700a500a400a200a001a901a701a505fb00ad0600008c008a05fd05e8009b04d7048e048c0746009a008105e505e3007b05e1007905de043a07390073007105d905d80735045205d505d307310785072b0062005d005b05d7042905c607330732071f05d105b5071c072e05af072905ca072805a9036f004e0060004b00450727070f03e50059003d005801e10361021605a205a105a007050704070106fe06fc059b003906f606f406ed003205960595059306e806e7002d058f058d06e3058b059806de02040193059002ee06d706e505840582019b018d019a058106e206e106e0018606df0589001a06dc057c06d006db06da06cd06cb06c90028017d0027017806c706d805870022001c000c001b000a017306bf06bc0171016e06bb0573057106b906b8016606b600050001056c056a05680160015e06b006ad06a80560015200030002020f020d015b0566015a06b1055a015905630555069f06aa06a9069b015406990697013d013b0274027306a40694069201350149012a0121011f055b054f020201fe011b0549024f054805460544068c068b0113011101fa06860685053e068406830681067f067e067d053b067c01f401070536053505300674067a067906780534053305320677053101f201f1) (by decide +kernel) (by decide +kernel))
def z416 : Cubes := (q101xInput.drop 124)
theorem z416Ok : Cover pMidEight .small 239 z416 :=
  (q101xDone.slice (offset:=124) (m:=239) (by decide +kernel)).apply (z406Ok.routeTo (v:=(q101xLeft.drop 124)) (code:=0x021a0521051f00fa01ee051c078000f7077e077d0655065100ef064f00ee0513064b0649077906460511064300e50776050d0775062f076f050600d4050500d100ce00cd00cc00c900c804fd04fb04fa04f80765078f00bb01ab04ea04e804e604e2075f075d04df075804de00ac009e075704d504cd04cb04bd075404b804b604b2075004b005f905f704ab04a9074e00930749008d048a01b2046c07420740046a046804620460045a0458045604540453073e043b006c05da04270425041f041d04170415041304110788078601e200670066072c03e303e1072605c203df072503dc03ca03c903c703c503c303c203c003be05b703b903b703b60057005603810380037e05ab037d037b0379036b00520043070d070c05a3020806ff06f80349033306f0032d06ee002f06ea03260324032001a006e40026002502eb058501ce02e2019001cc02db02d802d3017a06c306c101c5017402a802a601c102a2016b06ba06b4028e0162000606b2028a02880286015c028506af06ae06ab027606a5014f014d014b02720210026a01ba026902680140013601320130012701250123020b068f020a0254020101ff068e068d054a01fc010e010c0688024101fb01f701b6067b01f60108022e022c022a052c022705290224067005240523) (by decide +kernel) (by decide +kernel)) (z406Ok.routeTo (v:=(q101xRight.drop 124)) (code:=0x021b0522052000fb01ef07950781065b01ed06570656077c0650077b064e0514064c064a077a0647064506440777050e01b0050c06300770079000d500d300d200cf06230501062004ff076a04fc01af04f907660764060f04ed01aa04e904e704e3078e075e04e00759060104dd009f04d601ea04ce04cc04be075504b904b70751078d04b101a305f804ac04aa074f0497074a008e0747046e046d07430741046b046904630461045b04590457045501a205df073c006d05db042804260420041e04180416041404120789078701e303f803f7072d03e403e205c405c303e003de03dd03cb072303c803c603c4072203c103bf01df05b303b805b20388038703820718071405ac01db037c037a036c036a0364003b003a070907080351034b034a06f206f1032e06ef003006eb01d603250321031f058e02f502f402ec02ea01cf02e302e101cd06d4058002d4017b06c406c201c6017506be02a701c20574016c057206b506b301630007028c028b0289028701bd01bc056505640562027706a60150014e014c055c0270055801bb06a0055702620137013301310128012601240256069005500255011d0200054d054c054b024e010f010d06890687010b01f801b70234023201090105022d022b052d052a06720225022305250222) (by decide +kernel) (by decide +kernel))
def z417 : Cubes := (q108xInput.drop 432)
theorem z417Ok : Cover pMidEight .small 80 z417 :=
  (q108xDone.slice (offset:=432) (m:=80) (by decide +kernel)).apply (z406Ok.routeTo (v:=(q108xLeft.drop 432)) (code:=0x02b502b302b102af0015001300120010000f000e000806c006bd02a4016f02a1029f029d029b0299016a016901670295029301640291028f016102820280027e015801570155027a0153055f0275055d0145026d026c0142026605560263013f013e025d0553025b0552012e012c012b0122011c011901180250011701160249054201150114024402420540010a023a023802360235023301f5022f0228052b) (by decide +kernel) (by decide +kernel)) (z406Ok.routeTo (v:=(q108xRight.drop 432)) (code:=0x02b602b402b202b002ae02ad02ac001102ab02aa057601c401c302a502a301bf02a0029e029c029a029802970168029602940292056e0290028d02830281027f027d027c0156027b02790278055e014a026f026e0144026b02670265026402610260025e01390138025a012f02590258025702530252025101b8024c024b024a024802470246024502430541023f023b023902370539053702310230022901b4) (by decide +kernel) (by decide +kernel))
def z418 : Cubes := (q109xInput.drop 0)
theorem z418Ok : Cover pMidEight .small 362 z418 :=
  (q109xDone.slice (offset:=0) (m:=362) (by decide +kernel)).apply (z406Ok.routeTo (v:=(q109xLeft.drop 0)) (code:=0x0103066c00fe00fc051e066206610782065e051a065c0659065806530652064d00e806480641063f0510063b050b06380774063706350634077106310508062d079200d9076d050700d80628062606250624062200cb00ca00c5061f061d04f604f40768076704f306160615061304f0061100bf00be04ee04eb060b04e40760075c06060604075a060205fe00ab00a800a3009c04d304d104cf04c904c704c504c304c104bf04bb0753075204b304ae05f505f305f104a704a505f004a204a0049e05ee05ed049b074d074c049904980495049400910090008f0748049004880486048404820480047e047c047a0478047600870474008500840082007e05e60744046f04660464045e045c0450044e044c044a0448044604440442073d043f043d007a078b0076073b073a043705dd043404320430042e00750074006f006e006b04230421041b0419078a040e040c040a0408040604040402040003fe03fc03fa006805cf05cd05cb03f403f203f003ee03ec00650064006303e7005e05c703db03d903d703d503d303d203d003ce03cc05bf05bd05bb03bd05b803bb03ba071d03b503b303b103af03ad03ab03a903a703a503a303a1039f039d039b03990397039503930391038f038d071a038a071903850383037f05b005ad03770375037303710055036e0053036803660050004f004800460041071105a5070a036007070706035d035b0359035707020354035201a106fa06f9034f034d034c03470345059700370341033f06f7033c033a0338033603340331032f032b03290036003500330207020602050322002e031c019d019c031a03180316031403130311030f030d030b0309030803060305030301990198030002fe0197019602fc02fa02f802f600230021001f0195019402f1058602ef02e802e602e4018f018b018a0189018802d902d702d506d202d202d002ce02cc02ca02c8057902c502c3018301820181017f001800170179057802bb02b902b7) (by decide +kernel) (by decide +kernel)) (z406Ok.routeTo (v:=(q109xRight.drop 0)) (code:=0x07960102078400fd0665066307830660065f051b065d065a01ec0654051605150793051206420640063e063c063a0639050a077306360772063306320509062e062c0791076e062b076c0504062705030502076b0500062104fe0769061e04f704f5061c061b076304f204f1061407620612061004ef060d04ec060c04e50761060806070605075b060305ff04dc00a904d9009d04d404d204d004ca04c804c604c404c204c004bc04ba04b504b401e905f605f405f204a804a604a404a304a1049f05ef049d049c05ec05eb049a05ea0496074b04930492049101e801e704890487048504830481047f047d047b0479047704750086047304720471007f0470007d007c04670465045f045d0451044f044d044b044904470445044304410440043e043c078c007701e501e404380436043504330431042f042d042c0737042b05dc04240422041c041a05d6040f040d040b0409040704050403040103ff03fd03fb03f905d005ce05cc03f503f303f103ef03ed03eb03ea03e903e803e601e005c103da03d803d603d4072403d103cf03cd05c005be05bc05ba05b903bc01de01dd01dc03b403b203b003ae03ac03aa03a803a603a403a203a0039e039c039a03980396039403920390038e038c038b038903860384071705b105ae0378037603740372037005a7036d036903670051036500490047004205a6004002150214059e059d035e035c035a0358035603550353035001d9059901d8034e01d7034803460344034303420340033e033d033b03390337033503320330032c032a0328032700340213021202110323031e031d019e002c031b031903170315058a03120310030e030c030a0588030706d90304002b0302030102ff002a002902fd02fb02f902f7002402f30020001e001d02f201d102f002e902e702e502e002df02de02dd02dc02da01ca01c901c801c702d102cf02cd02cb02c902c702c602c4018402c202c1018002c002bf02be02bd02bc02ba02b8) (by decide +kernel) (by decide +kernel))
def z419 : Cubes := (q113xInput.drop 361)
theorem z419Ok : Cover pMidEight .small 20 z419 :=
  (q113xDone.slice (offset:=361) (m:=20) (by decide +kernel)).apply (z406Ok.routeTo (v:=(q113xLeft.drop 361)) (code:=0x021d00f900f500ed00e400db00d700d600c300ba00ae04e100aa009705fa04af0095009203f6005f) (by decide +kernel) (by decide +kernel)) (z406Ok.routeTo (v:=(q113xRight.drop 361)) (code:=0x021e00ff00f800f000e600e300da050f00c400c200b100b000af009905fc009801eb0094006a0069) (by decide +kernel) (by decide +kernel))
def z420 : Cubes := z407.append 42 z408
theorem z420Ok : Cover pMidEight .small 148 z420 :=
  z407Ok.append z408Ok
def z421 : Cubes := z409.append 64 z410
theorem z421Ok : Cover pMidEight .small 107 z421 :=
  z409Ok.append z410Ok
def z422 : Cubes := z411.append 25 z412
theorem z422Ok : Cover pMidEight .small 46 z422 :=
  z411Ok.append z412Ok
def z423 : Cubes := z413.append 2 z414
theorem z423Ok : Cover pMidEight .small 3 z423 :=
  z413Ok.append z414Ok
def z424 : Cubes := z415.append 273 z416
theorem z424Ok : Cover pMidEight .small 512 z424 :=
  z415Ok.append z416Ok
def z425 : Cubes := z417.append 80 z418
theorem z425Ok : Cover pMidEight .small 442 z425 :=
  z417Ok.append z418Ok
def z426 : Cubes := z420.append 148 z421
theorem z426Ok : Cover pMidEight .small 255 z426 :=
  z420Ok.append z421Ok
def z427 : Cubes := z422.append 46 z423
theorem z427Ok : Cover pMidEight .small 49 z427 :=
  z422Ok.append z423Ok
def z428 : Cubes := z424.append 512 z425
theorem z428Ok : Cover pMidEight .small 954 z428 :=
  z424Ok.append z425Ok
def z429 : Cubes := z426.append 255 z427
theorem z429Ok : Cover pMidEight .small 304 z429 :=
  z426Ok.append z427Ok
def z430 : Cubes := z428.append 954 z419
theorem z430Ok : Cover pMidEight .small 974 z430 :=
  z428Ok.append z419Ok
def z431 : Cubes := z429.append 304 z430
theorem z431Ok : Cover pMidEight .small 1278 z431 :=
  z429Ok.append z430Ok
def z432 : Cubes := (q28xInput.drop 106)
theorem z432Ok : Cover pMidEight .small 70 z432 :=
  (q28xDone.slice (a:=106) (m:=70) (by decide +kernel)).cover
def z433 : Cubes := (q29xInput.drop 0)
theorem z433Ok : Cover pMidEight .small 19 z433 :=
  (q29xDone.slice (a:=0) (m:=19) (by decide +kernel)).cover
def z434 : Cubes := (q55xInput.drop 165)
theorem z434Ok : Cover pMidEight .small 3 z434 :=
  (q55xDone.slice (a:=165) (m:=3) (by decide +kernel)).cover
def z435 : Cubes := (q77xInput.drop 129)
theorem z435Ok : Cover pMidEight .small 38 z435 :=
  (q77xDone.slice (a:=129) (m:=38) (by decide +kernel)).cover
def z436 : Cubes := (q79xInput.drop 169)
theorem z436Ok : Cover pMidEight .small 7 z436 :=
  (q79xDone.slice (a:=169) (m:=7) (by decide +kernel)).cover
def z437 : Cubes := (q80xInput.drop 0)
theorem z437Ok : Cover pMidEight .small 6 z437 :=
  (q80xDone.slice (a:=0) (m:=6) (by decide +kernel)).cover
def z438 : Cubes := (q81xInput.drop 97)
theorem z438Ok : Cover pMidEight .small 7 z438 :=
  (q81xDone.slice (a:=97) (m:=7) (by decide +kernel)).cover
def z439 : Cubes := (q84xInput.drop 1)
theorem z439Ok : Cover pMidEight .small 1 z439 :=
  (q84xDone.slice (a:=1) (m:=1) (by decide +kernel)).cover
def z440 : Cubes := (q94xInput.drop 379)
theorem z440Ok : Cover pMidEight .small 118 z440 :=
  (q94xDone.slice (offset:=379) (m:=118) (by decide +kernel)).apply (z431Ok.routeTo (v:=(q94xLeft.drop 379)) (code:=0x023c0124032d023904e7023604e6032c04fc04e304e104de00d30320031c031b031a04d7031904f904d604d504f8007c03170316031102260074006f006a00640060005f00f8021c030304f200f7005a0058005302f604ed004d00f202e5020f020c047c0048004302e000ed003a02d301fa02c901f60431043001f2042f02c102bc02ba02b802b602ab02a900290026002302a502a402a303e8001e029801c3029401bb01ba00e10010011601b601a8000e000400020285019000dd0272026b010a00a8026601650164034d015e0262015b015a011901180257015400960100012e012d013a024502430241) (by decide +kernel) (by decide +kernel)) (z431Ok.routeTo (v:=(q94xRight.drop 379)) (code:=0x01260125032e023b04e904e8023a0091009004e404e20328032704dd032403230322032104fa022f04da04d900840083031804d40312007600750070006b0065006100f900d00308030704f30225005b0059005402f7004e00f300cb004b004a020d020b0050004402e102d7003b02e2020402ca02010450044f044e044d02c202bd02bb02b902b702ac02aa002a0027002e01d501d4012303e9001f01d001cf01c903db02a001b9001103c503a1039400160005000300bc0284028002730279010c02750271009f009e035802640263009a0099011a010402580256009701010094024a013b024602440242) (by decide +kernel) (by decide +kernel))
def z441 : Cubes := (q101xInput.drop 363)
theorem z441Ok : Cover pMidEight .small 149 z441 :=
  (q101xDone.slice (offset:=363) (m:=149) (by decide +kernel)).apply (z431Ok.routeTo (v:=(q101xLeft.drop 363)) (code:=0x01b201b1039d039a039801ac0397039601a901a60393000d039201a201a0019e0390038e038c038b03890387019b03850384038203810197037e019602870195037a03780376000c000b000700060111010f018f0373037100ba018b03700001010e0189036e036d036c036a00b8018600b6036703650185027c036300b40184010d011c00b2018102740362017c035f00ae035d00ac017a035b0270026f026e00aa026c010b0177011b017300a501710170026902670352016c016a0351034f0166034b015d0348009c015c02600347025e025c01580157025901080106010501550344015301510103014f0341033f033d014e014c033a02530251014b00d7014a0149014701450143033701410335024d024c013f024b013e033202480139013701350133013100ff) (by decide +kernel) (by decide +kernel)) (z431Ok.routeTo (v:=(q101xRight.drop 363)) (code:=0x039f028f039e039b0399028c028b028a01aa01a7028901a501a401a301a1019f0391038f038d019d038a038800c103860288038301980380037f037d037c037b028603790377019201910008037501120110037402830372018c0281027f018a011e027e036f01880187036b00b9036900b7036803660364027d027b00b5027a00b3011d00dc018200db017d0361036000af035e00ad017b035c035a0359017900ab026d00a901780175017400a603560355016e02680353016d016b016903500167034c034a0349009d009b0261025f0159025d025b025a034601090107015600980345034301520255015003420340033e033c014d033b02540252025000d8024e03390148014601440338014203360140033403330095012f013c0249033101380136013401320130) (by decide +kernel) (by decide +kernel))
def z442 : Cubes := (q102xInput.drop 0)
theorem z442Ok : Cover pMidEight .small 228 z442 :=
  (q102xDone.slice (offset:=0) (m:=228) (by decide +kernel)).apply (z431Ok.routeTo (v:=(q102xLeft.drop 0)) (code:=0x012b01290240032f032b023504e00329008d008a008904db0087008504d8022c0080022900d104d204d004ce04cc04ca04c804c604f700fa0228030f04c304c104bf0077007204bb04b904b704f5022304b404b204b0022202200063006204ae04ac030204aa04a804a602fb04a3005e021a005c0218021700560055005102150214021300f4049e049d049b04990497049504930492049102e9048f048d048b048902e80486048404820480047e047d020a0208047a04780476047404720207046f046d004504680466046400ee04620461045f045d045b0459020001fe0454045201fd01fc003d003c044a00eb04470445044401f704420441043f043d043b0439043802c50432042d00340031042b003001ed042a042704250423042102b5041b041902b304180416041404120410040e040c040a0408040601e60403040103ff02ae01e503fa03f801e203f701df03f503f3002d01de002c002b002801db0025002401da03ec01d302a203e703e603e401cc03e101ca03de01c803d903d703d503d303d103cf01c603cd03cb03ca001d001b01c4001901c001bf03c203c001bd03bd03bb00c903b903b803b603b403b203b003ae03ac03aa03a8001503a503a300c801b30290) (by decide +kernel) (by decide +kernel)) (z431Ok.routeTo (v:=(q102xRight.drop 0)) (code:=0x012c012a04fd023f00fe04e5032a04df02340231023004dc022e0086031d022d022b00d200fd04d304d104cf04cd04cb04c904c704c500fb0310022704c404c204c004be04bd04bc04ba04b804b6022404b504b304b104af0221021f021e021d04ad00cf04ab04a904a704a504a404f104a2005d021904a1005704a0005200ce00cd00cc00f5049f0212049c049a04980496049402ec021002ea0490048e048c048a04880487048504830481047f02e6047b020902e4047904770475047304710470046e046b04690467046500ef046302d60460045e045c045a045801ff045504530451044c003e01fb044b00ec0448044601f802c8044301f50440043e043c043a01f404340433042e01f104ea042c01f001ee00e9042804260424042200e701e8041a02b402b20417041504130411040f040d040b04090407040504040402040002af03fe03fb03f901e301e101e003f603f403f203f101dd01dc03f003ef02a603ee03ed01d9002103ea01ce01cd03e503e303e201cb03df029f03da03d803d603d403d203d001c703ce03cc01c503c9001c03c8001a01c103c403c303c100e403be03bc001703ba01b803b703b503b303b103af03ad03ab03a903a703a603a4000f01b40291) (by decide +kernel) (by decide +kernel))
def z443 : Cubes := (q109xInput.drop 362)
theorem z443Ok : Cover pMidEight .small 130 z443 :=
  (q109xDone.slice (offset:=362) (m:=130) (by decide +kernel)).apply (z431Ok.routeTo (v:=(q109xLeft.drop 362)) (code:=0x0127009300920237008e04fb008c0325031e007f007d031404f6030d030b006c0309030504f40066030002fe021b02fc02f902f802f402f202f004f004ef04ee02eb04ec004900470046004202de02dc02da02d8045702d4044901f902d102cf02cd02cb043602c604eb00350032002f01ec02c302bf042901eb01ea041d01e901e702b001e403fc02a701d7002201d203eb01d103e003dc029d029b029903c703c601c2029500ca01bc03bf0292001301b70117011503a203a0028d039c00c700c600c500c301ab039500c200c000bf00be00bd01140113028200bb0000027800b1027600b0017600a700a400a300a200a100a0034e01610160015f0102013d02470330) (by decide +kernel) (by decide +kernel)) (z431Ok.routeTo (v:=(q109xRight.drop 362)) (code:=0x0128023e023d0238008f023302320326031f022a007e03150313030e030c006d030a030603040067030102ff02fd00f602fa021602f502f302f102ef02ee02ed00f102e70206046c0205046a02df02dd02db02d902d50039003800ea02d202d002ce02cc043702c701f30036003301ef00e802c402c002be0420041f041e041c00e602b103fd02ad02a801d801d60020012200e502a103dd029e029c029a001801210297029601be00e300e20293001400120120011f00e001b5028e01b001af01ae01ad00c400df00de019c019a019901940193000a0009018e018d01830180017f0277017e026a01720357016f0354016802650163016200da00d9024f00d600d500d4) (by decide +kernel) (by decide +kernel))
def z444 : Cubes := (q113xInput.drop 381)
theorem z444Ok : Cover pMidEight .small 14 z444 :=
  (q113xDone.slice (offset:=381) (m:=14) (by decide +kernel)).apply (z431Ok.routeTo (v:=(q113xLeft.drop 381)) (code:=0x00880081007a00730071006e00680211020e020302020456003f0435) (by decide +kernel) (by decide +kernel)) (z431Ok.routeTo (v:=(q113xRight.drop 381)) (code:=0x008b0082007b0079007800fc0069004f004c02e30041004000f00037) (by decide +kernel) (by decide +kernel))
def z445 : Cubes := z432.append 70 z433
theorem z445Ok : Cover pMidEight .small 89 z445 :=
  z432Ok.append z433Ok
def z446 : Cubes := z434.append 3 z435
theorem z446Ok : Cover pMidEight .small 41 z446 :=
  z434Ok.append z435Ok
def z447 : Cubes := z436.append 7 z437
theorem z447Ok : Cover pMidEight .small 13 z447 :=
  z436Ok.append z437Ok
def z448 : Cubes := z438.append 7 z439
theorem z448Ok : Cover pMidEight .small 8 z448 :=
  z438Ok.append z439Ok
def z449 : Cubes := z440.append 118 z441
theorem z449Ok : Cover pMidEight .small 267 z449 :=
  z440Ok.append z441Ok
def z450 : Cubes := z442.append 228 z443
theorem z450Ok : Cover pMidEight .small 358 z450 :=
  z442Ok.append z443Ok
def z451 : Cubes := z445.append 89 z446
theorem z451Ok : Cover pMidEight .small 130 z451 :=
  z445Ok.append z446Ok
def z452 : Cubes := z447.append 13 z448
theorem z452Ok : Cover pMidEight .small 21 z452 :=
  z447Ok.append z448Ok
def z453 : Cubes := z449.append 267 z450
theorem z453Ok : Cover pMidEight .small 625 z453 :=
  z449Ok.append z450Ok
def z454 : Cubes := z451.append 130 z452
theorem z454Ok : Cover pMidEight .small 151 z454 :=
  z451Ok.append z452Ok
def z455 : Cubes := z453.append 625 z444
theorem z455Ok : Cover pMidEight .small 639 z455 :=
  z453Ok.append z444Ok
def z456 : Cubes := z454.append 151 z455
theorem z456Ok : Cover pMidEight .small 790 z456 :=
  z454Ok.append z455Ok
def z457 : Cubes := (q29xInput.drop 19)
theorem z457Ok : Cover pMidEight .small 39 z457 :=
  (q29xDone.slice (a:=19) (m:=39) (by decide +kernel)).cover
def z458 : Cubes := (q55xInput.drop 168)
theorem z458Ok : Cover pMidEight .small 1 z458 :=
  (q55xDone.slice (a:=168) (m:=1) (by decide +kernel)).cover
def z459 : Cubes := (q77xInput.drop 167)
theorem z459Ok : Cover pMidEight .small 9 z459 :=
  (q77xDone.slice (a:=167) (m:=9) (by decide +kernel)).cover
def z460 : Cubes := (q78xInput.drop 0)
theorem z460Ok : Cover pMidEight .small 12 z460 :=
  (q78xDone.slice (a:=0) (m:=12) (by decide +kernel)).cover
def z461 : Cubes := (q80xInput.drop 6)
theorem z461Ok : Cover pMidEight .small 3 z461 :=
  (q80xDone.slice (a:=6) (m:=3) (by decide +kernel)).cover
def z462 : Cubes := (q81xInput.drop 104)
theorem z462Ok : Cover pMidEight .small 6 z462 :=
  (q81xDone.slice (a:=104) (m:=6) (by decide +kernel)).cover
def z463 : Cubes := (q82xInput.drop 30)
theorem z463Ok : Cover pMidEight .small 1 z463 :=
  (q82xDone.slice (a:=30) (m:=1) (by decide +kernel)).cover
def z464 : Cubes := (q94xInput.drop 497)
theorem z464Ok : Cover pMidEight .small 15 z464 :=
  (q94xDone.slice (offset:=497) (m:=15) (by decide +kernel)).apply (z456Ok.routeTo (v:=(q94xLeft.drop 497)) (code:=0x01330132008300620061006001210120011f011e011d011c011701150286) (by decide +kernel) (by decide +kernel)) (z456Ok.routeTo (v:=(q94xRight.drop 497)) (code:=0x013400a2008400a0012e012d012c012b012a012901280127028901160287) (by decide +kernel) (by decide +kernel))
def z465 : Cubes := (q95xInput.drop 0)
theorem z465Ok : Cover pMidEight .small 203 z465 :=
  (q95xDone.slice (offset:=0) (m:=203) (by decide +kernel)).apply (z456Ok.routeTo (v:=(q95xLeft.drop 0)) (code:=0x0284028200560050027e0315004802ff0277004402760275004302730271026f026e026c02fb031302680266026502f9026300ef004002f8003d00ee0256025502f30253003702f002520251025002ef024f024e024c00e5024b024a02480246024402410240023e02e7023902370235023302310230022e030d022c022a0228022602240030022302db02da02d9020e020a02090208020702060205020402d502d402030202020102d202d101ff002900cd02cc01f901f701f201f001ee01ec01ea01e801e601e501e101dc01da01d800c601d601d401d20020001f001d001b0019001602bf01d002b601b901b801b500b901b401b3000d01b101b001af01ae01ad01ac01ab01aa01a901a802b101a701a601a502b002af00b8000b000902ae00b601a302a902a7019d02a5019701960006019401920190018e018c018b018902a00187018501830181017f029e017d029c017b0179006d015f0298029702960295006900ae015b015a01590158015701560155015201510150014f0294014d00680149029001470143028e0141013e013c013a0135) (by decide +kernel) (by decide +kernel)) (z456Ok.routeTo (v:=(q95xRight.drop 0)) (code:=0x0285028300900051027f004a00490300027a004702790278004602740272027002fc026d026b00420269026702fa0264031203110041003f003e003c02f70262026102600038025e025d025c025b025a02f5003b003900ed02590258024902540245024202ed023f023b023a023802360234023202e6022f0034022d022b0229022702250031003502dc00d802e10221021e021d021c021b021a0219021802dd030a0215021402130212002c007a002b02ce02cd01fa01f801f301f101ef01ed01eb01e901e702c601e202c301db01d9002401d701d501d300210025001e001c001a001702c000c100c001cf01ce01ca01c801c701c6001301c501c401c301c201c102bb01c002ba01bf01be01bd01bc01bb02b901ba02b800120011001002b702ac02ab02aa02a8019e02a6019800b40007019501930191018f018d02a2018a02a101880186018401820180029f017e029d017c017a00b100b0029b029a017601750174016e016d016c016b016a01690168016701640163016201610299016000ab014a029101480144028f0142013f013d013b0136) (by decide +kernel) (by decide +kernel))
def z466 : Cubes := (q102xInput.drop 228)
theorem z466Ok : Cover pMidEight .small 107 z466 :=
  (q102xDone.slice (offset:=228) (m:=107) (by decide +kernel)).apply (z456Ok.routeTo (v:=(q102xLeft.drop 228)) (code:=0x0094009300910305010901080106005301020301004d004b00ff004500f702fd00f300f200f00081025f00eb00ea00e802f100e6024700e2023d023c030e02e800e000df00db00da02e30032002f022002de030b00d7002e0216020d02d600d203080027007702cf00cb00c902ca02c801f402c40023002200c201d102be01cc02bd02bc001400bd01b701b602b200ba000e01b201a4008e019c019900b5008d0004008c0002017701730171006a008a000000880086006600a8028c0140028a00a500a3005a012f009e01220082009c009a0111010d) (by decide +kernel) (by decide +kernel)) (z456Ok.routeTo (v:=(q102xRight.drop 228)) (code:=0x0095030700920306010a03040107030301030302004e004c010000f900f802fe00f4026a00f1031002f600ec007e00e902f2007c00e3024302ec02eb02ea02e900e1007b00dc02e502e40033022202e002df030c021f0309021702d802d7020b02d30028007801fb00cc00ca02cb02c902c702c500c500c400180015007201cd01cb01c900bf00be02b502b402b300bb000f000c000a02ad007002a402a3000500b3000300b2017800af0172006b00ac000100890087006700a9028d00a7028b00a600a4005b009f00590063009d0096009b0112010e) (by decide +kernel) (by decide +kernel))
def z467 : Cubes := (q109xInput.drop 492)
theorem z467Ok : Cover pMidEight .small 20 z467 :=
  (q109xDone.slice (offset:=492) (m:=20) (by decide +kernel)).apply (z456Ok.routeTo (v:=(q109xLeft.drop 492)) (code:=0x0153014e0293029201460145013801370085013001250123011a0118011401130099010f00980097) (by decide +kernel) (by decide +kernel)) (z456Ok.routeTo (v:=(q109xRight.drop 492)) (code:=0x015400ad014c014b00aa00650139006400a1013101260124011b01190288005f005e0110005d005c) (by decide +kernel) (by decide +kernel))
def z468 : Cubes := (q110xInput.drop 0)
theorem z468Ok : Cover pMidEight .small 49 z468 :=
  (q110xDone.slice (offset:=0) (m:=49) (by decide +kernel)).apply (z456Ok.routeTo (v:=(q110xLeft.drop 0)) (code:=0x00580057005500540280027d027b00fd00fb031400f50080003a0257007d003602ee00dd02e2002d021000d500d400d300d000ce002a01fd02d001fc01f501e300c701df01dd02c202c100c300bc00b701a1019f019b019a008b016f0165015e015c) (by decide +kernel) (by decide +kernel)) (z456Ok.routeTo (v:=(q110xRight.drop 0)) (code:=0x010c010b0105010402810101027c00fe00fc00fa00f6030f02f4007f00e7024d00e400de00d9021100d6020f0079020c00d100cf020001fe0026007601f601e400c801e001de0075007400730071000801a201a0006f006e008f01700166006c015d) (by decide +kernel) (by decide +kernel))
def z469 : Cubes := (q113xInput.drop 395)
theorem z469Ok : Cover pMidEight .small 1 z469 :=
  (q113xDone.slice (offset:=395) (m:=1) (by decide +kernel)).apply (z456Ok.routeTo (v:=(q113xLeft.drop 395)) (code:=0x004f) (by decide +kernel) (by decide +kernel)) (z456Ok.routeTo (v:=(q113xRight.drop 395)) (code:=0x0052) (by decide +kernel) (by decide +kernel))
def z470 : Cubes := z457.append 39 z458
theorem z470Ok : Cover pMidEight .small 40 z470 :=
  z457Ok.append z458Ok
def z471 : Cubes := z459.append 9 z460
theorem z471Ok : Cover pMidEight .small 21 z471 :=
  z459Ok.append z460Ok
def z472 : Cubes := z461.append 3 z462
theorem z472Ok : Cover pMidEight .small 9 z472 :=
  z461Ok.append z462Ok
def z473 : Cubes := z463.append 1 z464
theorem z473Ok : Cover pMidEight .small 16 z473 :=
  z463Ok.append z464Ok
def z474 : Cubes := z465.append 203 z466
theorem z474Ok : Cover pMidEight .small 310 z474 :=
  z465Ok.append z466Ok
def z475 : Cubes := z467.append 20 z468
theorem z475Ok : Cover pMidEight .small 69 z475 :=
  z467Ok.append z468Ok
def z476 : Cubes := z470.append 40 z471
theorem z476Ok : Cover pMidEight .small 61 z476 :=
  z470Ok.append z471Ok
def z477 : Cubes := z472.append 9 z473
theorem z477Ok : Cover pMidEight .small 25 z477 :=
  z472Ok.append z473Ok
def z478 : Cubes := z474.append 310 z475
theorem z478Ok : Cover pMidEight .small 379 z478 :=
  z474Ok.append z475Ok
def z479 : Cubes := z476.append 61 z477
theorem z479Ok : Cover pMidEight .small 86 z479 :=
  z476Ok.append z477Ok
def z480 : Cubes := z478.append 379 z469
theorem z480Ok : Cover pMidEight .small 380 z480 :=
  z478Ok.append z469Ok
def z481 : Cubes := z479.append 86 z480
theorem z481Ok : Cover pMidEight .small 466 z481 :=
  z479Ok.append z480Ok
def z482 : Cubes := (q29xInput.drop 58)
theorem z482Ok : Cover pMidEight .small 17 z482 :=
  (q29xDone.slice (a:=58) (m:=17) (by decide +kernel)).cover
def z483 : Cubes := (q78xInput.drop 12)
theorem z483Ok : Cover pMidEight .small 19 z483 :=
  (q78xDone.slice (a:=12) (m:=19) (by decide +kernel)).cover
def z484 : Cubes := (q81xInput.drop 110)
theorem z484Ok : Cover pMidEight .small 3 z484 :=
  (q81xDone.slice (a:=110) (m:=3) (by decide +kernel)).cover
def z485 : Cubes := (q82xInput.drop 31)
theorem z485Ok : Cover pMidEight .small 2 z485 :=
  (q82xDone.slice (a:=31) (m:=2) (by decide +kernel)).cover
def z486 : Cubes := (q84xInput.drop 2)
theorem z486Ok : Cover pMidEight .small 2 z486 :=
  (q84xDone.slice (a:=2) (m:=2) (by decide +kernel)).cover
def z487 : Cubes := (q95xInput.drop 203)
theorem z487Ok : Cover pMidEight .small 52 z487 :=
  (q95xDone.slice (offset:=203) (m:=52) (by decide +kernel)).apply (z481Ok.routeTo (v:=(q95xLeft.drop 203)) (code:=0x018b004100250023011d01800014001300120178000f017301c200fe01c100f0016e000b01670165015e015d01b90032015b003101b6015801540153015201ae0004002e014701460145014301a701a5013d01a101a0019f019c019a019800270127002801930192) (by decide +kernel) (by decide +kernel)) (z481Ok.routeTo (v:=(q95xRight.drop 203)) (code:=0x00450044002600240021018100150017001600110010017701c5000e01c400f1016f000c016801be01640163016201610160015f01bd01b3015501b201b101af00b3014d014c014b014a014901a801a6013e013801a301a2019d019b019901290196012801950194) (by decide +kernel) (by decide +kernel))
def z488 : Cubes := (q102xInput.drop 335)
theorem z488Ok : Cover pMidEight .small 68 z488 :=
  (q102xDone.slice (offset:=335) (m:=68) (by decide +kernel)).apply (z481Ok.routeTo (v:=(q102xLeft.drop 335)) (code:=0x01cf001e001901c701150114017b0111010f010d010c0107003c00ff017200f500f2003900ed00ec00e30036000a004600dc000800db00d9003300d001b7000500bd0151015000b401ab014f014e00ad01aa00a800a6014201410140008f0088013c013a003f01360074006f00620060012d012b003d002900520050012501910123018f0121018c) (by decide +kernel) (by decide +kernel)) (z481Ok.routeTo (v:=(q102xRight.drop 335)) (code:=0x01d0001f001a01c8011601c6011301120110010e017a0108000d0100003b00f601c0017100ee016a0169016600de00dd01bc000901ba00da003400d101b801b400be00b701ad01ac00b2000300af00ae00a9014400a700a5000201a9009000890001000001a4013700750135019e002b012e012c0053002a012600510049004801240047018e018d) (by decide +kernel) (by decide +kernel))
def z489 : Cubes := (q110xInput.drop 49)
theorem z489Ok : Cover pMidEight .small 113 z489 :=
  (q110xDone.slice (offset:=49) (m:=113) (by decide +kernel)).apply (z481Ok.routeTo (v:=(q110xLeft.drop 49)) (code:=0x0042018a004001880022018601ce0020001d018301cb001c001b011b0018011901c90117017c010a01790105010301760102010100fd00fb00f900f700f300ef0038016b00ea00e800e601bf003700e100df01bb00d800d600d400d200ce00cc00ca000701b50006015900c700c5015600c300c100bf00bc00ba00b800b500b000ac00aa00a300a1009f009d009b00990097009500930091008d008b013f008a0086008400820080007e007c007a0078013b007600720070006d006b006900670065006301340132003e005e005d005b012f0058012a00550197004e004c004a0122) (by decide +kernel) (by decide +kernel)) (z481Ok.routeTo (v:=(q110xRight.drop 49)) (code:=0x004301200189011f011e0187018501cd018401cc011c018201d101ca011a017f0118017e017d010b01090106010401c301750174003a00fc00fa00f800f40170016d016c00eb00e900e700e500e400e200e00035015c00d700d500d300cf00cd00cb00c90030015a002f00c800c6015700c400c200c001b000bb00b900b600b1014800ab00a400a200a0009e009c009a0098009600940092008e008c002d002c0087008500830081007f007d007b00790077013900730071006e006c006a006800660064006101330131005f0130005c005a0059005700560054004f004d004b0190) (by decide +kernel) (by decide +kernel))
def z490 : Cubes := z482.append 17 z483
theorem z490Ok : Cover pMidEight .small 36 z490 :=
  z482Ok.append z483Ok
def z491 : Cubes := z484.append 3 z485
theorem z491Ok : Cover pMidEight .small 5 z491 :=
  z484Ok.append z485Ok
def z492 : Cubes := z486.append 2 z487
theorem z492Ok : Cover pMidEight .small 54 z492 :=
  z486Ok.append z487Ok
def z493 : Cubes := z488.append 68 z489
theorem z493Ok : Cover pMidEight .small 181 z493 :=
  z488Ok.append z489Ok
def z494 : Cubes := z490.append 36 z491
theorem z494Ok : Cover pMidEight .small 41 z494 :=
  z490Ok.append z491Ok
def z495 : Cubes := z492.append 54 z493
theorem z495Ok : Cover pMidEight .small 235 z495 :=
  z492Ok.append z493Ok
def z496 : Cubes := z494.append 41 z495
theorem z496Ok : Cover pMidEight .small 276 z496 :=
  z494Ok.append z495Ok
def z497 : Cubes := (q29xInput.drop 75)
theorem z497Ok : Cover pMidEight .small 8 z497 :=
  (q29xDone.slice (a:=75) (m:=8) (by decide +kernel)).cover
def z498 : Cubes := (q78xInput.drop 31)
theorem z498Ok : Cover pMidEight .small 14 z498 :=
  (q78xDone.slice (a:=31) (m:=14) (by decide +kernel)).cover
def z499 : Cubes := (q81xInput.drop 113)
theorem z499Ok : Cover pMidEight .small 4 z499 :=
  (q81xDone.slice (a:=113) (m:=4) (by decide +kernel)).cover
def z500 : Cubes := (q82xInput.drop 33)
theorem z500Ok : Cover pMidEight .small 1 z500 :=
  (q82xDone.slice (a:=33) (m:=1) (by decide +kernel)).cover
def z501 : Cubes := (q84xInput.drop 4)
theorem z501Ok : Cover pMidEight .small 1 z501 :=
  (q84xDone.slice (a:=4) (m:=1) (by decide +kernel)).cover
def z502 : Cubes := (q95xInput.drop 255)
theorem z502Ok : Cover pMidEight .small 15 z502 :=
  (q95xDone.slice (offset:=255) (m:=15) (by decide +kernel)).apply (z496Ok.routeTo (v:=(q95xLeft.drop 255)) (code:=0x005b000400540002009200f2008c00e100e0007f0012006900620061005f) (by decide +kernel) (by decide +kernel)) (z496Ok.routeTo (v:=(q95xRight.drop 255)) (code:=0x000c001e0003001c00fc00f3008d008a00890080006f006a006300a30060) (by decide +kernel) (by decide +kernel))
def z503 : Cubes := (q102xInput.drop 403)
theorem z503Ok : Cover pMidEight .small 88 z503 :=
  (q102xDone.slice (offset:=403) (m:=88) (by decide +kernel)).apply (z496Ok.routeTo (v:=(q102xLeft.drop 403)) (code:=0x005c00a2010d000a00090008005a0109010700a0010500070103009d0056001f00ff00fd001b00fa005100f900f7005000f400f000ee004d00eb002800270088004700e800e60084004400e200df00dd00db00d9003f00d6007e007d003d00d2003a007700d000ce00cc00ca00760075003800c6003700c4007200c200c000be00bc00710070003500b8006d00b700b5003300b200af006b00ae003100ab00a90068002e0066006500a5002c00640029) (by decide +kernel) (by decide +kernel)) (z496Ok.routeTo (v:=(q102xRight.drop 403)) (code:=0x00230110010e010c00a1010b0022010a01080059010600580104010100570020010000fe009600fb0052009400f800f6004f00f100ef00ed00ec008b004b00ea008600e900e700e500e400e3001600de004100da00d800d7003e00d4001400d3007a003900d100cf00cd00cb00c900c8007400c700c50036007300c300c100bf00bd00bb00ba006e00b90013003400b600b400b300b00011003200ad00ac00aa00a7002f0067002d00a600a4002b002a) (by decide +kernel) (by decide +kernel))
def z504 : Cubes := (q110xInput.drop 162)
theorem z504Ok : Cover pMidEight .small 35 z504 :=
  (q110xDone.slice (offset:=162) (m:=35) (by decide +kernel)).apply (z496Ok.routeTo (v:=(q110xLeft.drop 162)) (code:=0x00250113001001120111000d010f0102009e0005009b009900980055005300f5001a004e008f008e0001004a004800460045000000430042004000d5007b003b007800b100a8) (by decide +kernel) (by decide +kernel)) (z496Ok.routeTo (v:=(q110xRight.drop 162)) (code:=0x0026005e005d0024000f000e000b009f00210006009c009a001d0097009500930091009000190018004c00870049008500170083001500dc00820081007c003c0079006c0030) (by decide +kernel) (by decide +kernel))
def z505 : Cubes := z497.append 8 z498
theorem z505Ok : Cover pMidEight .small 22 z505 :=
  z497Ok.append z498Ok
def z506 : Cubes := z499.append 4 z500
theorem z506Ok : Cover pMidEight .small 5 z506 :=
  z499Ok.append z500Ok
def z507 : Cubes := z501.append 1 z502
theorem z507Ok : Cover pMidEight .small 16 z507 :=
  z501Ok.append z502Ok
def z508 : Cubes := z503.append 88 z504
theorem z508Ok : Cover pMidEight .small 123 z508 :=
  z503Ok.append z504Ok
def z509 : Cubes := z505.append 22 z506
theorem z509Ok : Cover pMidEight .small 27 z509 :=
  z505Ok.append z506Ok
def z510 : Cubes := z507.append 16 z508
theorem z510Ok : Cover pMidEight .small 139 z510 :=
  z507Ok.append z508Ok
def z511 : Cubes := z509.append 27 z510
theorem z511Ok : Cover pMidEight .small 166 z511 :=
  z509Ok.append z510Ok
def z512 : Cubes := (q29xInput.drop 83)
theorem z512Ok : Cover pMidEight .small 6 z512 :=
  (q29xDone.slice (a:=83) (m:=6) (by decide +kernel)).cover
def z513 : Cubes := (q78xInput.drop 45)
theorem z513Ok : Cover pMidEight .small 9 z513 :=
  (q78xDone.slice (a:=45) (m:=9) (by decide +kernel)).cover
def z514 : Cubes := (q81xInput.drop 117)
theorem z514Ok : Cover pMidEight .small 4 z514 :=
  (q81xDone.slice (a:=117) (m:=4) (by decide +kernel)).cover
def z515 : Cubes := (q82xInput.drop 34)
theorem z515Ok : Cover pMidEight .small 2 z515 :=
  (q82xDone.slice (a:=34) (m:=2) (by decide +kernel)).cover
def z516 : Cubes := (q95xInput.drop 270)
theorem z516Ok : Cover pMidEight .small 32 z516 :=
  (q95xDone.slice (offset:=270) (m:=32) (by decide +kernel)).apply (z511Ok.routeTo (v:=(q95xLeft.drop 270)) (code:=0x0016007b0002009b009a0099007200980095006a009300690064008c005b000d005a005900570088000b004a0049004800470046004500440043004200350034) (by decide +kernel) (by decide +kernel)) (z511Ok.routeTo (v:=(q95xRight.drop 270)) (code:=0x0018008000030076009e009d007500740070006f006d006c006500000090006200610060005e005d0054005300860052008500510050004f004e004d003c003b) (by decide +kernel) (by decide +kernel))
def z517 : Cubes := (q102xInput.drop 491)
theorem z517Ok : Cover pMidEight .small 21 z517 :=
  (q102xDone.slice (offset:=491) (m:=21) (by decide +kernel)).apply (z511Ok.routeTo (v:=(q102xLeft.drop 491)) (code:=0x00050004007c001a0073001100280026000f0024008e008b00890056002000380032002f002e002c002b) (by decide +kernel) (by decide +kernel)) (z511Ok.routeTo (v:=(q102xRight.drop 491)) (code:=0x002a009f00140077001200290071009600100091008f005c008a0021003d0084008300300031002d001b) (by decide +kernel) (by decide +kernel))
def z518 : Cubes := (q103xInput.drop 0)
theorem z518Ok : Cover pMidEight .small 2 z518 :=
  (q103xDone.slice (offset:=0) (m:=2) (by decide +kernel)).apply (z511Ok.routeTo (v:=(q103xLeft.drop 0)) (code:=0x00a10006) (by decide +kernel) (by decide +kernel)) (z511Ok.routeTo (v:=(q103xRight.drop 0)) (code:=0x00a200a0) (by decide +kernel) (by decide +kernel))
def z519 : Cubes := (q110xInput.drop 197)
theorem z519Ok : Cover pMidEight .small 28 z519 :=
  (q110xDone.slice (offset:=197) (m:=28) (by decide +kernel)).apply (z511Ok.routeTo (v:=(q110xLeft.drop 197)) (code:=0x00a500a400a300810015007d00130078009c006e00270025006700660063005f002200580087004b0040003e003900360033001e001d001c) (by decide +kernel) (by decide +kernel)) (z511Ok.routeTo (v:=(q110xRight.drop 197)) (code:=0x0019001700070082007f007e007a007900010097006b009400680092000e008d0023000c0055004c0041003f003a0037001f000a00090008) (by decide +kernel) (by decide +kernel))
def z520 : Cubes := z512.append 6 z513
theorem z520Ok : Cover pMidEight .small 15 z520 :=
  z512Ok.append z513Ok
def z521 : Cubes := z514.append 4 z515
theorem z521Ok : Cover pMidEight .small 6 z521 :=
  z514Ok.append z515Ok
def z522 : Cubes := z516.append 32 z517
theorem z522Ok : Cover pMidEight .small 53 z522 :=
  z516Ok.append z517Ok
def z523 : Cubes := z518.append 2 z519
theorem z523Ok : Cover pMidEight .small 30 z523 :=
  z518Ok.append z519Ok
def z524 : Cubes := z520.append 15 z521
theorem z524Ok : Cover pMidEight .small 21 z524 :=
  z520Ok.append z521Ok
def z525 : Cubes := z522.append 53 z523
theorem z525Ok : Cover pMidEight .small 83 z525 :=
  z522Ok.append z523Ok
def z526 : Cubes := z524.append 21 z525
theorem z526Ok : Cover pMidEight .small 104 z526 :=
  z524Ok.append z525Ok
def z527 : Cubes := (q29xInput.drop 89)
theorem z527Ok : Cover pMidEight .small 3 z527 :=
  (q29xDone.slice (a:=89) (m:=3) (by decide +kernel)).cover
def z528 : Cubes := (q78xInput.drop 54)
theorem z528Ok : Cover pMidEight .small 2 z528 :=
  (q78xDone.slice (a:=54) (m:=2) (by decide +kernel)).cover
def z529 : Cubes := (q81xInput.drop 121)
theorem z529Ok : Cover pMidEight .small 3 z529 :=
  (q81xDone.slice (a:=121) (m:=3) (by decide +kernel)).cover
def z530 : Cubes := (q95xInput.drop 302)
theorem z530Ok : Cover pMidEight .small 20 z530 :=
  (q95xDone.slice (offset:=302) (m:=20) (by decide +kernel)).apply (z526Ok.routeTo (v:=(q95xLeft.drop 302)) (code:=0x0011006400490048006100600032005f004400010000005a0040003e003d005600530050004f0039) (by decide +kernel) (by decide +kernel)) (z526Ok.routeTo (v:=(q95xRight.drop 302)) (code:=0x0012004b0003004a0063006200020046000e000d00130042002c0059003f0058005400520051003a) (by decide +kernel) (by decide +kernel))
def z531 : Cubes := (q103xInput.drop 2)
theorem z531Ok : Cover pMidEight .small 19 z531 :=
  (q103xDone.slice (offset:=2) (m:=19) (by decide +kernel)).apply (z526Ok.routeTo (v:=(q103xLeft.drop 2)) (code:=0x0010000f0065002f002e002d0014005d002a0029005b002700230020001a00190036004e004c) (by decide +kernel) (by decide +kernel)) (z526Ok.routeTo (v:=(q103xRight.drop 2)) (code:=0x0067000500660045003100300043005e0041002b005c00570026000b001f001e00370035004d) (by decide +kernel) (by decide +kernel))
def z532 : Cubes := (q110xInput.drop 225)
theorem z532Ok : Cover pMidEight .small 13 z532 :=
  (q110xDone.slice (offset:=225) (m:=13) (by decide +kernel)).apply (z526Ok.routeTo (v:=(q110xLeft.drop 225)) (code:=0x00040033000c002400210055001d001c001b0017003b00150038) (by decide +kernel) (by decide +kernel)) (z526Ok.routeTo (v:=(q110xRight.drop 225)) (code:=0x00340047002800250022003c000a000900080018000700160006) (by decide +kernel) (by decide +kernel))
def z533 : Cubes := z527.append 3 z528
theorem z533Ok : Cover pMidEight .small 5 z533 :=
  z527Ok.append z528Ok
def z534 : Cubes := z529.append 3 z530
theorem z534Ok : Cover pMidEight .small 23 z534 :=
  z529Ok.append z530Ok
def z535 : Cubes := z531.append 19 z532
theorem z535Ok : Cover pMidEight .small 32 z535 :=
  z531Ok.append z532Ok
def z536 : Cubes := z533.append 5 z534
theorem z536Ok : Cover pMidEight .small 28 z536 :=
  z533Ok.append z534Ok
def z537 : Cubes := z536.append 28 z535
theorem z537Ok : Cover pMidEight .small 60 z537 :=
  z536Ok.append z535Ok
def z538 : Cubes := (q29xInput.drop 92)
theorem z538Ok : Cover pMidEight .small 5 z538 :=
  (q29xDone.slice (a:=92) (m:=5) (by decide +kernel)).cover
def z539 : Cubes := (q78xInput.drop 56)
theorem z539Ok : Cover pMidEight .small 1 z539 :=
  (q78xDone.slice (a:=56) (m:=1) (by decide +kernel)).cover
def z540 : Cubes := (q81xInput.drop 124)
theorem z540Ok : Cover pMidEight .small 4 z540 :=
  (q81xDone.slice (a:=124) (m:=4) (by decide +kernel)).cover
def z541 : Cubes := (q95xInput.drop 322)
theorem z541Ok : Cover pMidEight .small 7 z541 :=
  (q95xDone.slice (offset:=322) (m:=7) (by decide +kernel)).apply (z537Ok.routeTo (v:=(q95xLeft.drop 322)) (code:=0x0005000000280012002400390036) (by decide +kernel) (by decide +kernel)) (z537Ok.routeTo (v:=(q95xRight.drop 322)) (code:=0x0007000100140004002700110023) (by decide +kernel) (by decide +kernel))
def z542 : Cubes := (q103xInput.drop 21)
theorem z542Ok : Cover pMidEight .small 13 z542 :=
  (q103xDone.slice (offset:=21) (m:=13) (by decide +kernel)).apply (z537Ok.routeTo (v:=(q103xLeft.drop 21)) (code:=0x002d003b0018000200160015003800350033000b00300008001c) (by decide +kernel) (by decide +kernel)) (z537Ok.routeTo (v:=(q103xRight.drop 21)) (code:=0x002e002c001a0019003a0017000e002100340032000a0009001d) (by decide +kernel) (by decide +kernel))
def z543 : Cubes := (q110xInput.drop 238)
theorem z543Ok : Cover pMidEight .small 10 z543 :=
  (q110xDone.slice (offset:=238) (m:=10) (by decide +kernel)).apply (z537Ok.routeTo (v:=(q110xLeft.drop 238)) (code:=0x0006002a00130025000f000d0037001f0031001e) (by decide +kernel) (by decide +kernel)) (z537Ok.routeTo (v:=(q110xRight.drop 238)) (code:=0x001b002b0029002600100022000c00200003002f) (by decide +kernel) (by decide +kernel))
def z544 : Cubes := z538.append 5 z539
theorem z544Ok : Cover pMidEight .small 6 z544 :=
  z538Ok.append z539Ok
def z545 : Cubes := z540.append 4 z541
theorem z545Ok : Cover pMidEight .small 11 z545 :=
  z540Ok.append z541Ok
def z546 : Cubes := z542.append 13 z543
theorem z546Ok : Cover pMidEight .small 23 z546 :=
  z542Ok.append z543Ok
def z547 : Cubes := z544.append 6 z545
theorem z547Ok : Cover pMidEight .small 17 z547 :=
  z544Ok.append z545Ok
def z548 : Cubes := z547.append 17 z546
theorem z548Ok : Cover pMidEight .small 40 z548 :=
  z547Ok.append z546Ok
def z549 : Cubes := (q29xInput.drop 97)
theorem z549Ok : Cover pMidEight .small 2 z549 :=
  (q29xDone.slice (a:=97) (m:=2) (by decide +kernel)).cover
def z550 : Cubes := (q78xInput.drop 57)
theorem z550Ok : Cover pMidEight .small 1 z550 :=
  (q78xDone.slice (a:=57) (m:=1) (by decide +kernel)).cover
def z551 : Cubes := (q81xInput.drop 128)
theorem z551Ok : Cover pMidEight .small 1 z551 :=
  (q81xDone.slice (a:=128) (m:=1) (by decide +kernel)).cover
def z552 : Cubes := (q95xInput.drop 329)
theorem z552Ok : Cover pMidEight .small 6 z552 :=
  (q95xDone.slice (offset:=329) (m:=6) (by decide +kernel)).apply (z548Ok.routeTo (v:=(q95xLeft.drop 329)) (code:=0x000400020001000f00050011) (by decide +kernel) (by decide +kernel)) (z548Ok.routeTo (v:=(q95xRight.drop 329)) (code:=0x0009000300060000001f001e) (by decide +kernel) (by decide +kernel))
def z553 : Cubes := (q103xInput.drop 34)
theorem z553Ok : Cover pMidEight .small 8 z553 :=
  (q103xDone.slice (offset:=34) (m:=8) (by decide +kernel)).apply (z548Ok.routeTo (v:=(q103xLeft.drop 34)) (code:=0x001000080007000b000a001500140012) (by decide +kernel) (by decide +kernel)) (z548Ok.routeTo (v:=(q103xRight.drop 34)) (code:=0x0027001d001c00230021001600200013) (by decide +kernel) (by decide +kernel))
def z554 : Cubes := (q110xInput.drop 248)
theorem z554Ok : Cover pMidEight .small 6 z554 :=
  (q110xDone.slice (offset:=248) (m:=6) (by decide +kernel)).apply (z548Ok.routeTo (v:=(q110xLeft.drop 248)) (code:=0x001a00180025000d000c0022) (by decide +kernel) (by decide +kernel)) (z548Ok.routeTo (v:=(q110xRight.drop 248)) (code:=0x001b00190026000e00240017) (by decide +kernel) (by decide +kernel))
def z555 : Cubes := z549.append 2 z550
theorem z555Ok : Cover pMidEight .small 3 z555 :=
  z549Ok.append z550Ok
def z556 : Cubes := z551.append 1 z552
theorem z556Ok : Cover pMidEight .small 7 z556 :=
  z551Ok.append z552Ok
def z557 : Cubes := z553.append 8 z554
theorem z557Ok : Cover pMidEight .small 14 z557 :=
  z553Ok.append z554Ok
def z558 : Cubes := z555.append 3 z556
theorem z558Ok : Cover pMidEight .small 10 z558 :=
  z555Ok.append z556Ok
def z559 : Cubes := z558.append 10 z557
theorem z559Ok : Cover pMidEight .small 24 z559 :=
  z558Ok.append z557Ok
def z560 : Cubes := (q81xInput.drop 129)
theorem z560Ok : Cover pMidEight .small 2 z560 :=
  (q81xDone.slice (a:=129) (m:=2) (by decide +kernel)).cover
def z561 : Cubes := (q95xInput.drop 335)
theorem z561Ok : Cover pMidEight .small 3 z561 :=
  (q95xDone.slice (offset:=335) (m:=3) (by decide +kernel)).apply (z559Ok.routeTo (v:=(q95xLeft.drop 335)) (code:=0x0001000f0008) (by decide +kernel) (by decide +kernel)) (z559Ok.routeTo (v:=(q95xRight.drop 335)) (code:=0x000300100000) (by decide +kernel) (by decide +kernel))
def z562 : Cubes := (q103xInput.drop 42)
theorem z562Ok : Cover pMidEight .small 6 z562 :=
  (q103xDone.slice (offset:=42) (m:=6) (by decide +kernel)).apply (z559Ok.routeTo (v:=(q103xLeft.drop 42)) (code:=0x0009000700060014000e000d) (by decide +kernel) (by decide +kernel)) (z559Ok.routeTo (v:=(q103xRight.drop 42)) (code:=0x001100170016001500130012) (by decide +kernel) (by decide +kernel))
def z563 : Cubes := (q110xInput.drop 254)
theorem z563Ok : Cover pMidEight .small 3 z563 :=
  (q110xDone.slice (offset:=254) (m:=3) (by decide +kernel)).apply (z559Ok.routeTo (v:=(q110xLeft.drop 254)) (code:=0x000b000a0004) (by decide +kernel) (by decide +kernel)) (z559Ok.routeTo (v:=(q110xRight.drop 254)) (code:=0x000c00050002) (by decide +kernel) (by decide +kernel))
def z564 : Cubes := z560.append 2 z561
theorem z564Ok : Cover pMidEight .small 5 z564 :=
  z560Ok.append z561Ok
def z565 : Cubes := z562.append 6 z563
theorem z565Ok : Cover pMidEight .small 9 z565 :=
  z562Ok.append z563Ok
def z566 : Cubes := z564.append 5 z565
theorem z566Ok : Cover pMidEight .small 14 z566 :=
  z564Ok.append z565Ok
def z567 : Cubes := (q29xInput.drop 99)
theorem z567Ok : Cover pMidEight .small 1 z567 :=
  (q29xDone.slice (a:=99) (m:=1) (by decide +kernel)).cover
def z568 : Cubes := (q95xInput.drop 338)
theorem z568Ok : Cover pMidEight .small 4 z568 :=
  (q95xDone.slice (offset:=338) (m:=4) (by decide +kernel)).apply (z566Ok.routeTo (v:=(q95xLeft.drop 338)) (code:=0x00080006000d000b) (by decide +kernel) (by decide +kernel)) (z566Ok.routeTo (v:=(q95xRight.drop 338)) (code:=0x000900070005000c) (by decide +kernel) (by decide +kernel))
def z569 : Cubes := (q103xInput.drop 48)
theorem z569Ok : Cover pMidEight .small 1 z569 :=
  (q103xDone.slice (offset:=48) (m:=1) (by decide +kernel)).apply (z566Ok.routeTo (v:=(q103xLeft.drop 48)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z566Ok.routeTo (v:=(q103xRight.drop 48)) (code:=0x000a) (by decide +kernel) (by decide +kernel))
def z570 : Cubes := (q110xInput.drop 257)
theorem z570Ok : Cover pMidEight .small 2 z570 :=
  (q110xDone.slice (offset:=257) (m:=2) (by decide +kernel)).apply (z566Ok.routeTo (v:=(q110xLeft.drop 257)) (code:=0x00010002) (by decide +kernel) (by decide +kernel)) (z566Ok.routeTo (v:=(q110xRight.drop 257)) (code:=0x00040003) (by decide +kernel) (by decide +kernel))
def z571 : Cubes := z567.append 1 z568
theorem z571Ok : Cover pMidEight .small 5 z571 :=
  z567Ok.append z568Ok
def z572 : Cubes := z569.append 1 z570
theorem z572Ok : Cover pMidEight .small 3 z572 :=
  z569Ok.append z570Ok
def z573 : Cubes := z571.append 5 z572
theorem z573Ok : Cover pMidEight .small 8 z573 :=
  z571Ok.append z572Ok
def z574 : Cubes := (q81xInput.drop 131)
theorem z574Ok : Cover pMidEight .small 2 z574 :=
  (q81xDone.slice (a:=131) (m:=2) (by decide +kernel)).cover
def z575 : Cubes := (q95xInput.drop 342)
theorem z575Ok : Cover pMidEight .small 4 z575 :=
  (q95xDone.slice (offset:=342) (m:=4) (by decide +kernel)).apply (z573Ok.routeTo (v:=(q95xLeft.drop 342)) (code:=0x0007000600030001) (by decide +kernel) (by decide +kernel)) (z573Ok.routeTo (v:=(q95xRight.drop 342)) (code:=0x0000000500040002) (by decide +kernel) (by decide +kernel))
def z576 : Cubes := z574.append 2 z575
theorem z576Ok : Cover pMidEight .small 6 z576 :=
  z574Ok.append z575Ok
def z577 : Cubes := (q81xInput.drop 133)
theorem z577Ok : Cover pMidEight .small 1 z577 :=
  (q81xDone.slice (a:=133) (m:=1) (by decide +kernel)).cover
def z578 : Cubes := (q95xInput.drop 346)
theorem z578Ok : Cover pMidEight .small 3 z578 :=
  (q95xDone.slice (offset:=346) (m:=3) (by decide +kernel)).apply (z576Ok.routeTo (v:=(q95xLeft.drop 346)) (code:=0x000000040002) (by decide +kernel) (by decide +kernel)) (z576Ok.routeTo (v:=(q95xRight.drop 346)) (code:=0x000100050003) (by decide +kernel) (by decide +kernel))
def z579 : Cubes := z577.append 1 z578
theorem z579Ok : Cover pMidEight .small 4 z579 :=
  z577Ok.append z578Ok
def z580 : Cubes := (q95xInput.drop 349)
theorem z580Ok : Cover pMidEight .small 2 z580 :=
  (q95xDone.slice (offset:=349) (m:=2) (by decide +kernel)).apply (z579Ok.routeTo (v:=(q95xLeft.drop 349)) (code:=0x00030001) (by decide +kernel) (by decide +kernel)) (z579Ok.routeTo (v:=(q95xRight.drop 349)) (code:=0x00000002) (by decide +kernel) (by decide +kernel))
def z581 : Cubes := (q81xInput.drop 134)
theorem z581Ok : Cover pMidEight .small 1 z581 :=
  (q81xDone.slice (a:=134) (m:=1) (by decide +kernel)).cover
def z582 : Cubes := (q95xInput.drop 351)
theorem z582Ok : Cover pMidEight .small 1 z582 :=
  (q95xDone.slice (offset:=351) (m:=1) (by decide +kernel)).apply (z580Ok.routeTo (v:=(q95xLeft.drop 351)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z580Ok.routeTo (v:=(q95xRight.drop 351)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z583 : Cubes := z581.append 1 z582
theorem z583Ok : Cover pMidEight .small 2 z583 :=
  z581Ok.append z582Ok
def z584 : Cubes := (q95xInput.drop 352)
theorem z584Ok : Cover pMidEight .small 1 z584 :=
  (q95xDone.slice (offset:=352) (m:=1) (by decide +kernel)).apply (z583Ok.routeTo (v:=(q95xLeft.drop 352)) (code:=0x0001) (by decide +kernel) (by decide +kernel)) (z583Ok.routeTo (v:=(q95xRight.drop 352)) (code:=0x0000) (by decide +kernel) (by decide +kernel))
theorem complete : Certified pMidEight .small (start pMidEight .small) :=
  z584Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenEightSmall
