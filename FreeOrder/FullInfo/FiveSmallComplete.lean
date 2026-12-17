import FreeOrder.FullInfo.FiveSmall.B0001
import FreeOrder.FullInfo.FiveSmall.B0002
import FreeOrder.FullInfo.FiveSmall.B0003
import FreeOrder.FullInfo.FiveSmall.B0004
import FreeOrder.FullInfo.FiveSmall.B0005
import FreeOrder.FullInfo.FiveSmall.B0006
import FreeOrder.FullInfo.FiveSmall.B0007
import FreeOrder.FullInfo.FiveSmall.B0008
import FreeOrder.FullInfo.FiveSmall.B0009
import FreeOrder.FullInfo.FiveSmall.B0010
import FreeOrder.FullInfo.FiveSmall.B0011
import FreeOrder.FullInfo.FiveSmall.B0012
import FreeOrder.FullInfo.FiveSmall.B0013
import FreeOrder.FullInfo.FiveSmall.B0014
import FreeOrder.FullInfo.FiveSmall.B0015
import FreeOrder.FullInfo.FiveSmall.B0016
import FreeOrder.FullInfo.FiveSmall.B0017
import FreeOrder.FullInfo.FiveSmall.B0018
import FreeOrder.FullInfo.FiveSmall.B0019
import FreeOrder.FullInfo.FiveSmall.B0020
import FreeOrder.FullInfo.FiveSmall.B0021
import FreeOrder.FullInfo.FiveSmall.B0022
import FreeOrder.FullInfo.FiveSmall.B0023
import FreeOrder.FullInfo.FiveSmall.B0024
import FreeOrder.FullInfo.FiveSmall.B0025
import FreeOrder.FullInfo.FiveSmall.B0026
import FreeOrder.FullInfo.FiveSmall.B0027
import FreeOrder.FullInfo.FiveSmall.B0028
import FreeOrder.FullInfo.FiveSmall.B0029
import FreeOrder.FullInfo.FiveSmall.B0030
import FreeOrder.FullInfo.FiveSmall.B0031
import FreeOrder.FullInfo.FiveSmall.B0032
import FreeOrder.FullInfo.FiveSmall.B0033
import FreeOrder.FullInfo.FiveSmall.B0034
import FreeOrder.FullInfo.FiveSmall.B0035
import FreeOrder.FullInfo.FiveSmall.B0036
import FreeOrder.FullInfo.FiveSmall.B0037
import FreeOrder.FullInfo.FiveSmall.B0038
import FreeOrder.FullInfo.FiveSmall.B0039
import FreeOrder.FullInfo.FiveSmall.B0040
import FreeOrder.FullInfo.FiveSmall.B0041
import FreeOrder.FullInfo.FiveSmall.B0042
import FreeOrder.FullInfo.FiveSmall.B0043
import FreeOrder.FullInfo.FiveSmall.B0044
import FreeOrder.FullInfo.FiveSmall.B0045
import FreeOrder.FullInfo.FiveSmall.B0046
import FreeOrder.FullInfo.FiveSmall.B0047
import FreeOrder.FullInfo.FiveSmall.B0048
import FreeOrder.FullInfo.FiveSmall.B0049
import FreeOrder.FullInfo.FiveSmall.B0050
import FreeOrder.FullInfo.FiveSmall.B0051
import FreeOrder.FullInfo.FiveSmall.B0052
import FreeOrder.FullInfo.FiveSmall.B0053
import FreeOrder.FullInfo.FiveSmall.B0054
import FreeOrder.FullInfo.FiveSmall.B0055
import FreeOrder.FullInfo.FiveSmall.B0056
import FreeOrder.FullInfo.FiveSmall.B0057
import FreeOrder.FullInfo.FiveSmall.B0058
import FreeOrder.FullInfo.FiveSmall.B0059
import FreeOrder.FullInfo.FiveSmall.B0060
import FreeOrder.FullInfo.FiveSmall.B0061
import FreeOrder.FullInfo.FiveSmall.B0062
import FreeOrder.FullInfo.FiveSmall.B0063
import FreeOrder.FullInfo.FiveSmall.B0064
import FreeOrder.FullInfo.FiveSmall.B0065
import FreeOrder.FullInfo.FiveSmall.B0066
import FreeOrder.FullInfo.FiveSmall.B0067
import FreeOrder.FullInfo.FiveSmall.B0068
import FreeOrder.FullInfo.FiveSmall.B0069
import FreeOrder.FullInfo.FiveSmall.Raw000
import FreeOrder.FullInfo.FiveSmall.Raw001
import FreeOrder.FullInfo.MidFivePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFiveSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q54xInput.drop 0)
theorem z1Ok : Cover pMidFive .small 1 z1 :=
  (q54xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z2 : Cubes := (q63xInput.drop 0)
theorem z2Ok : Cover pMidFive .small 1 z2 :=
  (q63xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z3 : Cubes := z1.append 1 z2
theorem z3Ok : Cover pMidFive .small 2 z3 :=
  z1Ok.append z2Ok
def z4 : Cubes := (q54xInput.drop 1)
theorem z4Ok : Cover pMidFive .small 2 z4 :=
  (q54xDone.slice (a:=1) (m:=2) (by decide +kernel)).cover
def z5 : Cubes := (q59xInput.drop 0)
theorem z5Ok : Cover pMidFive .small 5 z5 :=
  (q59xDone.slice (a:=0) (m:=5) (by decide +kernel)).cover
def z6 : Cubes := (q63xInput.drop 1)
theorem z6Ok : Cover pMidFive .small 9 z6 :=
  (q63xDone.slice (a:=1) (m:=9) (by decide +kernel)).cover
def z7 : Cubes := (q66xInput.drop 0)
theorem z7Ok : Cover pMidFive .small 5 z7 :=
  (q66xDone.slice (a:=0) (m:=5) (by decide +kernel)).cover
def z8 : Cubes := (q70xInput.drop 0)
theorem z8Ok : Cover pMidFive .small 1 z8 :=
  (q70xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z3Ok.routeTo (v:=(q70xLeft.drop 0)) (code:=0x0001) (by decide +kernel) (by decide +kernel)) (z3Ok.routeTo (v:=(q70xRight.drop 0)) (code:=0x0000) (by decide +kernel) (by decide +kernel))
def z9 : Cubes := z4.append 2 z5
theorem z9Ok : Cover pMidFive .small 7 z9 :=
  z4Ok.append z5Ok
def z10 : Cubes := z6.append 9 z7
theorem z10Ok : Cover pMidFive .small 14 z10 :=
  z6Ok.append z7Ok
def z11 : Cubes := z9.append 7 z10
theorem z11Ok : Cover pMidFive .small 21 z11 :=
  z9Ok.append z10Ok
def z12 : Cubes := z11.append 21 z8
theorem z12Ok : Cover pMidFive .small 22 z12 :=
  z11Ok.append z8Ok
def z13 : Cubes := (q32xInput.drop 0)
theorem z13Ok : Cover pMidFive .small 6 z13 :=
  (q32xDone.slice (a:=0) (m:=6) (by decide +kernel)).cover
def z14 : Cubes := (q54xInput.drop 3)
theorem z14Ok : Cover pMidFive .small 9 z14 :=
  (q54xDone.slice (a:=3) (m:=9) (by decide +kernel)).cover
def z15 : Cubes := (q59xInput.drop 5)
theorem z15Ok : Cover pMidFive .small 4 z15 :=
  (q59xDone.slice (a:=5) (m:=4) (by decide +kernel)).cover
def z16 : Cubes := (q63xInput.drop 10)
theorem z16Ok : Cover pMidFive .small 6 z16 :=
  (q63xDone.slice (a:=10) (m:=6) (by decide +kernel)).cover
def z17 : Cubes := (q66xInput.drop 5)
theorem z17Ok : Cover pMidFive .small 8 z17 :=
  (q66xDone.slice (a:=5) (m:=8) (by decide +kernel)).cover
def z18 : Cubes := (q70xInput.drop 1)
theorem z18Ok : Cover pMidFive .small 2 z18 :=
  (q70xDone.slice (offset:=1) (m:=2) (by decide +kernel)).apply (z12Ok.routeTo (v:=(q70xLeft.drop 1)) (code:=0x00060010) (by decide +kernel) (by decide +kernel)) (z12Ok.routeTo (v:=(q70xRight.drop 1)) (code:=0x00150011) (by decide +kernel) (by decide +kernel))
def z19 : Cubes := (q92xInput.drop 0)
theorem z19Ok : Cover pMidFive .small 6 z19 :=
  (q92xDone.slice (offset:=0) (m:=6) (by decide +kernel)).apply (z12Ok.routeTo (v:=(q92xLeft.drop 0)) (code:=0x000500040003000200140013) (by decide +kernel) (by decide +kernel)) (z12Ok.routeTo (v:=(q92xRight.drop 0)) (code:=0x000e000d000c000b000a0009) (by decide +kernel) (by decide +kernel))
def z20 : Cubes := (q101xInput.drop 0)
theorem z20Ok : Cover pMidFive .small 3 z20 :=
  (q101xDone.slice (offset:=0) (m:=3) (by decide +kernel)).apply (z12Ok.routeTo (v:=(q101xLeft.drop 0)) (code:=0x001200080007) (by decide +kernel) (by decide +kernel)) (z12Ok.routeTo (v:=(q101xRight.drop 0)) (code:=0x000f00010000) (by decide +kernel) (by decide +kernel))
def z21 : Cubes := z13.append 6 z14
theorem z21Ok : Cover pMidFive .small 15 z21 :=
  z13Ok.append z14Ok
def z22 : Cubes := z15.append 4 z16
theorem z22Ok : Cover pMidFive .small 10 z22 :=
  z15Ok.append z16Ok
def z23 : Cubes := z17.append 8 z18
theorem z23Ok : Cover pMidFive .small 10 z23 :=
  z17Ok.append z18Ok
def z24 : Cubes := z19.append 6 z20
theorem z24Ok : Cover pMidFive .small 9 z24 :=
  z19Ok.append z20Ok
def z25 : Cubes := z21.append 15 z22
theorem z25Ok : Cover pMidFive .small 25 z25 :=
  z21Ok.append z22Ok
def z26 : Cubes := z23.append 10 z24
theorem z26Ok : Cover pMidFive .small 19 z26 :=
  z23Ok.append z24Ok
def z27 : Cubes := z25.append 25 z26
theorem z27Ok : Cover pMidFive .small 44 z27 :=
  z25Ok.append z26Ok
def z28 : Cubes := (q1xInput.drop 0)
theorem z28Ok : Cover pMidFive .small 2 z28 :=
  (q1xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z29 : Cubes := (q32xInput.drop 6)
theorem z29Ok : Cover pMidFive .small 2 z29 :=
  (q32xDone.slice (a:=6) (m:=2) (by decide +kernel)).cover
def z30 : Cubes := (q54xInput.drop 12)
theorem z30Ok : Cover pMidFive .small 4 z30 :=
  (q54xDone.slice (a:=12) (m:=4) (by decide +kernel)).cover
def z31 : Cubes := (q59xInput.drop 9)
theorem z31Ok : Cover pMidFive .small 9 z31 :=
  (q59xDone.slice (a:=9) (m:=9) (by decide +kernel)).cover
def z32 : Cubes := (q63xInput.drop 16)
theorem z32Ok : Cover pMidFive .small 4 z32 :=
  (q63xDone.slice (a:=16) (m:=4) (by decide +kernel)).cover
def z33 : Cubes := (q66xInput.drop 13)
theorem z33Ok : Cover pMidFive .small 3 z33 :=
  (q66xDone.slice (a:=13) (m:=3) (by decide +kernel)).cover
def z34 : Cubes := (q70xInput.drop 3)
theorem z34Ok : Cover pMidFive .small 2 z34 :=
  (q70xDone.slice (offset:=3) (m:=2) (by decide +kernel)).apply (z27Ok.routeTo (v:=(q70xLeft.drop 3)) (code:=0x00280013) (by decide +kernel) (by decide +kernel)) (z27Ok.routeTo (v:=(q70xRight.drop 3)) (code:=0x00180014) (by decide +kernel) (by decide +kernel))
def z35 : Cubes := (q82xInput.drop 0)
theorem z35Ok : Cover pMidFive .small 8 z35 :=
  (q82xDone.slice (offset:=0) (m:=8) (by decide +kernel)).apply (z27Ok.routeTo (v:=(q82xLeft.drop 0)) (code:=0x00260020001f00190004000300010000) (by decide +kernel) (by decide +kernel)) (z27Ok.routeTo (v:=(q82xRight.drop 0)) (code:=0x002700120021001a0005000700020006) (by decide +kernel) (by decide +kernel))
def z36 : Cubes := (q92xInput.drop 6)
theorem z36Ok : Cover pMidFive .small 4 z36 :=
  (q92xDone.slice (offset:=6) (m:=4) (by decide +kernel)).apply (z27Ok.routeTo (v:=(q92xLeft.drop 6)) (code:=0x002200110010000f) (by decide +kernel) (by decide +kernel)) (z27Ok.routeTo (v:=(q92xRight.drop 6)) (code:=0x0016001b002a0029) (by decide +kernel) (by decide +kernel))
def z37 : Cubes := (q101xInput.drop 3)
theorem z37Ok : Cover pMidFive .small 8 z37 :=
  (q101xDone.slice (offset:=3) (m:=8) (by decide +kernel)).apply (z27Ok.routeTo (v:=(q101xLeft.drop 3)) (code:=0x002500240023002b001e001d001c0015) (by decide +kernel) (by decide +kernel)) (z27Ok.routeTo (v:=(q101xRight.drop 3)) (code:=0x000e000d000c000b000a000900080017) (by decide +kernel) (by decide +kernel))
def z38 : Cubes := z28.append 2 z29
theorem z38Ok : Cover pMidFive .small 4 z38 :=
  z28Ok.append z29Ok
def z39 : Cubes := z30.append 4 z31
theorem z39Ok : Cover pMidFive .small 13 z39 :=
  z30Ok.append z31Ok
def z40 : Cubes := z32.append 4 z33
theorem z40Ok : Cover pMidFive .small 7 z40 :=
  z32Ok.append z33Ok
def z41 : Cubes := z34.append 2 z35
theorem z41Ok : Cover pMidFive .small 10 z41 :=
  z34Ok.append z35Ok
def z42 : Cubes := z36.append 4 z37
theorem z42Ok : Cover pMidFive .small 12 z42 :=
  z36Ok.append z37Ok
def z43 : Cubes := z38.append 4 z39
theorem z43Ok : Cover pMidFive .small 17 z43 :=
  z38Ok.append z39Ok
def z44 : Cubes := z40.append 7 z41
theorem z44Ok : Cover pMidFive .small 17 z44 :=
  z40Ok.append z41Ok
def z45 : Cubes := z43.append 17 z44
theorem z45Ok : Cover pMidFive .small 34 z45 :=
  z43Ok.append z44Ok
def z46 : Cubes := z45.append 34 z42
theorem z46Ok : Cover pMidFive .small 46 z46 :=
  z45Ok.append z42Ok
def z47 : Cubes := (q1xInput.drop 2)
theorem z47Ok : Cover pMidFive .small 48 z47 :=
  (q1xDone.slice (a:=2) (m:=48) (by decide +kernel)).cover
def z48 : Cubes := (q32xInput.drop 8)
theorem z48Ok : Cover pMidFive .small 3 z48 :=
  (q32xDone.slice (a:=8) (m:=3) (by decide +kernel)).cover
def z49 : Cubes := (q54xInput.drop 16)
theorem z49Ok : Cover pMidFive .small 7 z49 :=
  (q54xDone.slice (a:=16) (m:=7) (by decide +kernel)).cover
def z50 : Cubes := (q59xInput.drop 18)
theorem z50Ok : Cover pMidFive .small 13 z50 :=
  (q59xDone.slice (a:=18) (m:=13) (by decide +kernel)).cover
def z51 : Cubes := (q63xInput.drop 20)
theorem z51Ok : Cover pMidFive .small 7 z51 :=
  (q63xDone.slice (a:=20) (m:=7) (by decide +kernel)).cover
def z52 : Cubes := (q66xInput.drop 16)
theorem z52Ok : Cover pMidFive .small 1 z52 :=
  (q66xDone.slice (a:=16) (m:=1) (by decide +kernel)).cover
def z53 : Cubes := (q70xInput.drop 5)
theorem z53Ok : Cover pMidFive .small 6 z53 :=
  (q70xDone.slice (offset:=5) (m:=6) (by decide +kernel)).apply (z46Ok.routeTo (v:=(q70xLeft.drop 5)) (code:=0x000b000800020000001c001a) (by decide +kernel) (by decide +kernel)) (z46Ok.routeTo (v:=(q70xRight.drop 5)) (code:=0x0024001100030001001d001b) (by decide +kernel) (by decide +kernel))
def z54 : Cubes := (q82xInput.drop 8)
theorem z54Ok : Cover pMidFive .small 6 z54 :=
  (q82xDone.slice (offset:=8) (m:=6) (by decide +kernel)).apply (z46Ok.routeTo (v:=(q82xLeft.drop 8)) (code:=0x0019002c002a002200160015) (by decide +kernel) (by decide +kernel)) (z46Ok.routeTo (v:=(q82xRight.drop 8)) (code:=0x0025002d002b002300170018) (by decide +kernel) (by decide +kernel))
def z55 : Cubes := (q92xInput.drop 10)
theorem z55Ok : Cover pMidFive .small 6 z55 :=
  (q92xDone.slice (offset:=10) (m:=6) (by decide +kernel)).apply (z46Ok.routeTo (v:=(q92xLeft.drop 10)) (code:=0x0004000f000e000d000c000a) (by decide +kernel) (by decide +kernel)) (z46Ok.routeTo (v:=(q92xRight.drop 10)) (code:=0x00210029002800270026001e) (by decide +kernel) (by decide +kernel))
def z56 : Cubes := (q101xInput.drop 11)
theorem z56Ok : Cover pMidFive .small 5 z56 :=
  (q101xDone.slice (offset:=11) (m:=5) (by decide +kernel)).apply (z46Ok.routeTo (v:=(q101xLeft.drop 11)) (code:=0x00100020001f00090012) (by decide +kernel) (by decide +kernel)) (z46Ok.routeTo (v:=(q101xRight.drop 11)) (code:=0x00140013000500070006) (by decide +kernel) (by decide +kernel))
def z57 : Cubes := z47.append 48 z48
theorem z57Ok : Cover pMidFive .small 51 z57 :=
  z47Ok.append z48Ok
def z58 : Cubes := z49.append 7 z50
theorem z58Ok : Cover pMidFive .small 20 z58 :=
  z49Ok.append z50Ok
def z59 : Cubes := z51.append 7 z52
theorem z59Ok : Cover pMidFive .small 8 z59 :=
  z51Ok.append z52Ok
def z60 : Cubes := z53.append 6 z54
theorem z60Ok : Cover pMidFive .small 12 z60 :=
  z53Ok.append z54Ok
def z61 : Cubes := z55.append 6 z56
theorem z61Ok : Cover pMidFive .small 11 z61 :=
  z55Ok.append z56Ok
def z62 : Cubes := z57.append 51 z58
theorem z62Ok : Cover pMidFive .small 71 z62 :=
  z57Ok.append z58Ok
def z63 : Cubes := z59.append 8 z60
theorem z63Ok : Cover pMidFive .small 20 z63 :=
  z59Ok.append z60Ok
def z64 : Cubes := z62.append 71 z63
theorem z64Ok : Cover pMidFive .small 91 z64 :=
  z62Ok.append z63Ok
def z65 : Cubes := z64.append 91 z61
theorem z65Ok : Cover pMidFive .small 102 z65 :=
  z64Ok.append z61Ok
def z66 : Cubes := (q1xInput.drop 50)
theorem z66Ok : Cover pMidFive .small 206 z66 :=
  (q1xDone.slice (a:=50) (m:=206) (by decide +kernel)).cover
def z67 : Cubes := (q2xInput.drop 0)
theorem z67Ok : Cover pMidFive .small 28 z67 :=
  (q2xDone.slice (a:=0) (m:=28) (by decide +kernel)).cover
def z68 : Cubes := (q32xInput.drop 11)
theorem z68Ok : Cover pMidFive .small 117 z68 :=
  (q32xDone.slice (a:=11) (m:=117) (by decide +kernel)).cover
def z69 : Cubes := (q54xInput.drop 23)
theorem z69Ok : Cover pMidFive .small 24 z69 :=
  (q54xDone.slice (a:=23) (m:=24) (by decide +kernel)).cover
def z70 : Cubes := (q59xInput.drop 31)
theorem z70Ok : Cover pMidFive .small 15 z70 :=
  (q59xDone.slice (a:=31) (m:=15) (by decide +kernel)).cover
def z71 : Cubes := (q63xInput.drop 27)
theorem z71Ok : Cover pMidFive .small 11 z71 :=
  (q63xDone.slice (a:=27) (m:=11) (by decide +kernel)).cover
def z72 : Cubes := (q70xInput.drop 11)
theorem z72Ok : Cover pMidFive .small 36 z72 :=
  (q70xDone.slice (offset:=11) (m:=36) (by decide +kernel)).apply (z65Ok.routeTo (v:=(q70xLeft.drop 11)) (code:=0x00600044004300410057005b0040006200610053003d003b002e002a002800260022001f001d001c001b001900170015001300110032000e000c000a000800060004000200000030) (by decide +kernel) (by decide +kernel)) (z65Ok.routeTo (v:=(q70xRight.drop 11)) (code:=0x004d00650064005d004c004b0056003700490036003e003c002f002b0029002700230020001e002d002c001a00180016001400120010000f000d000b000900070005000300010031) (by decide +kernel) (by decide +kernel))
def z73 : Cubes := (q82xInput.drop 14)
theorem z73Ok : Cover pMidFive .small 4 z73 :=
  (q82xDone.slice (offset:=14) (m:=4) (by decide +kernel)).apply (z65Ok.routeTo (v:=(q82xLeft.drop 14)) (code:=0x005e0054004a0024) (by decide +kernel) (by decide +kernel)) (z65Ok.routeTo (v:=(q82xRight.drop 14)) (code:=0x005f005c004e0025) (by decide +kernel) (by decide +kernel))
def z74 : Cubes := (q92xInput.drop 16)
theorem z74Ok : Cover pMidFive .small 9 z74 :=
  (q92xDone.slice (offset:=16) (m:=9) (by decide +kernel)).apply (z65Ok.routeTo (v:=(q92xLeft.drop 16)) (code:=0x004600450042003f003a005200210050004f) (by decide +kernel) (by decide +kernel)) (z65Ok.routeTo (v:=(q92xRight.drop 16)) (code:=0x005900580063004800470035005100340033) (by decide +kernel) (by decide +kernel))
def z75 : Cubes := (q101xInput.drop 16)
theorem z75Ok : Cover pMidFive .small 2 z75 :=
  (q101xDone.slice (offset:=16) (m:=2) (by decide +kernel)).apply (z65Ok.routeTo (v:=(q101xLeft.drop 16)) (code:=0x005a0055) (by decide +kernel) (by decide +kernel)) (z65Ok.routeTo (v:=(q101xRight.drop 16)) (code:=0x00380039) (by decide +kernel) (by decide +kernel))
def z76 : Cubes := z66.append 206 z67
theorem z76Ok : Cover pMidFive .small 234 z76 :=
  z66Ok.append z67Ok
def z77 : Cubes := z68.append 117 z69
theorem z77Ok : Cover pMidFive .small 141 z77 :=
  z68Ok.append z69Ok
def z78 : Cubes := z70.append 15 z71
theorem z78Ok : Cover pMidFive .small 26 z78 :=
  z70Ok.append z71Ok
def z79 : Cubes := z72.append 36 z73
theorem z79Ok : Cover pMidFive .small 40 z79 :=
  z72Ok.append z73Ok
def z80 : Cubes := z74.append 9 z75
theorem z80Ok : Cover pMidFive .small 11 z80 :=
  z74Ok.append z75Ok
def z81 : Cubes := z76.append 234 z77
theorem z81Ok : Cover pMidFive .small 375 z81 :=
  z76Ok.append z77Ok
def z82 : Cubes := z78.append 26 z79
theorem z82Ok : Cover pMidFive .small 66 z82 :=
  z78Ok.append z79Ok
def z83 : Cubes := z81.append 375 z82
theorem z83Ok : Cover pMidFive .small 441 z83 :=
  z81Ok.append z82Ok
def z84 : Cubes := z83.append 441 z80
theorem z84Ok : Cover pMidFive .small 452 z84 :=
  z83Ok.append z80Ok
def z85 : Cubes := (q2xInput.drop 28)
theorem z85Ok : Cover pMidFive .small 228 z85 :=
  (q2xDone.slice (a:=28) (m:=228) (by decide +kernel)).cover
def z86 : Cubes := (q3xInput.drop 0)
theorem z86Ok : Cover pMidFive .small 156 z86 :=
  (q3xDone.slice (a:=0) (m:=156) (by decide +kernel)).cover
def z87 : Cubes := (q32xInput.drop 128)
theorem z87Ok : Cover pMidFive .small 128 z87 :=
  (q32xDone.slice (a:=128) (m:=128) (by decide +kernel)).cover
def z88 : Cubes := (q33xInput.drop 0)
theorem z88Ok : Cover pMidFive .small 101 z88 :=
  (q33xDone.slice (a:=0) (m:=101) (by decide +kernel)).cover
def z89 : Cubes := (q54xInput.drop 47)
theorem z89Ok : Cover pMidFive .small 51 z89 :=
  (q54xDone.slice (a:=47) (m:=51) (by decide +kernel)).cover
def z90 : Cubes := (q59xInput.drop 46)
theorem z90Ok : Cover pMidFive .small 3 z90 :=
  (q59xDone.slice (a:=46) (m:=3) (by decide +kernel)).cover
def z91 : Cubes := (q63xInput.drop 38)
theorem z91Ok : Cover pMidFive .small 5 z91 :=
  (q63xDone.slice (a:=38) (m:=5) (by decide +kernel)).cover
def z92 : Cubes := (q65xInput.drop 0)
theorem z92Ok : Cover pMidFive .small 2 z92 :=
  (q65xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z93 : Cubes := (q70xInput.drop 47)
theorem z93Ok : Cover pMidFive .small 135 z93 :=
  (q70xDone.slice (offset:=47) (m:=135) (by decide +kernel)).apply (z84Ok.routeTo (v:=(q70xLeft.drop 47)) (code:=0x018101bd00e700e400e200e000de00dc015b00d9015a00d600d400d200d000ce00cc00ca00c800c4015900c100bf00bd00bb00b900b700b500b300b100af00ad015800aa00a800a600a400a2009e01570099009700950092009000870150014f00850083007e0076007400720070006c006a006700650061005e005c014b00570055014a014900510148004c0048004400420146014500400143003c003a0038003600340031002e01410028002400220020001e0018013f001500130011013c000e000c000a0008000600020000016301350131012a0127012501220120011d011b0119011601140112010f010b010901060104010200ff016000fc00fa00f8015f00f500f300f200f000ee00ec) (by decide +kernel) (by decide +kernel)) (z84Ok.routeTo (v:=(q70xRight.drop 47)) (code:=0x01be018700e800e500e300e100df00dd00db00da00d800d700d500d300d100cf00cd00cb00c900c500c300c200c000be00bc00ba00b800b600b400b200b000ae00ac00ab00a900a700a500a3009f009b009a009800960093009100880094008f008e008400860077007500730071006d006b006800660062005f005d005b005800560054005300520050004d004900450043019a019900410144003d003b0039003700350032002f002c0029002500230021001f001900170016001400120010000f000d000b0009000700030001013701360132012b0128012601230121011e011c011a0117011501130110010c010a010701050103010000fe00fd00fb00f900f700f600f4019100f100ef00ed) (by decide +kernel) (by decide +kernel))
def z94 : Cubes := (q82xInput.drop 18)
theorem z94Ok : Cover pMidFive .small 42 z94 :=
  (q82xDone.slice (offset:=18) (m:=42) (by decide +kernel)).apply (z84Ok.routeTo (v:=(q82xLeft.drop 18)) (code:=0x018401c001b201b801b701bc015e015d015c00c600a0009c008c008901550153015101a101a0007f007c0079019e006e00630059004e003e002d002a0027001c001a016a013e013d00040166013a013901340133) (by decide +kernel) (by decide +kernel)) (z84Ok.routeTo (v:=(q82xRight.drop 18)) (code:=0x018501c101b301bf01b10170016f016e016d00c700a1009d008d008a015601540152014e00820080007d007a006f014d014c005a004f003f0142002b0140001d001b016b01690168000501670165016401620161) (by decide +kernel) (by decide +kernel))
def z95 : Cubes := (q92xInput.drop 25)
theorem z95Ok : Cover pMidFive .small 26 z95 :=
  (q92xDone.slice (offset:=25) (m:=26) (by decide +kernel)).apply (z84Ok.routeTo (v:=(q92xLeft.drop 25)) (code:=0x01710183018201ad01ab0180017f017e017d017c017b017a01aa01a90179008b01bb019f019c004b004a00330196003001930026) (by decide +kernel) (by decide +kernel)) (z84Ok.routeTo (v:=(q92xRight.drop 25)) (code:=0x01c301ae01b601c201ac0190018f018e018d018c018b018a01890188018601a8016c008100600147019b01980197019501940192) (by decide +kernel) (by decide +kernel))
def z96 : Cubes := (q101xInput.drop 18)
theorem z96Ok : Cover pMidFive .small 23 z96 :=
  (q101xDone.slice (offset:=18) (m:=23) (by decide +kernel)).apply (z84Ok.routeTo (v:=(q101xLeft.drop 18)) (code:=0x01b401b001af0178017700e6007b00780069019d00640047004601b9013801290124011f011801110108010100ea) (by decide +kernel) (by decide +kernel)) (z84Ok.routeTo (v:=(q101xRight.drop 18)) (code:=0x0172017601750174017300e901a701a601a501b501a401a301a201ba013b0130012f012e012d012c010e010d00eb) (by decide +kernel) (by decide +kernel))
def z97 : Cubes := z85.append 228 z86
theorem z97Ok : Cover pMidFive .small 384 z97 :=
  z85Ok.append z86Ok
def z98 : Cubes := z87.append 128 z88
theorem z98Ok : Cover pMidFive .small 229 z98 :=
  z87Ok.append z88Ok
def z99 : Cubes := z89.append 51 z90
theorem z99Ok : Cover pMidFive .small 54 z99 :=
  z89Ok.append z90Ok
def z100 : Cubes := z91.append 5 z92
theorem z100Ok : Cover pMidFive .small 7 z100 :=
  z91Ok.append z92Ok
def z101 : Cubes := z93.append 135 z94
theorem z101Ok : Cover pMidFive .small 177 z101 :=
  z93Ok.append z94Ok
def z102 : Cubes := z95.append 26 z96
theorem z102Ok : Cover pMidFive .small 49 z102 :=
  z95Ok.append z96Ok
def z103 : Cubes := z97.append 384 z98
theorem z103Ok : Cover pMidFive .small 613 z103 :=
  z97Ok.append z98Ok
def z104 : Cubes := z99.append 54 z100
theorem z104Ok : Cover pMidFive .small 61 z104 :=
  z99Ok.append z100Ok
def z105 : Cubes := z101.append 177 z102
theorem z105Ok : Cover pMidFive .small 226 z105 :=
  z101Ok.append z102Ok
def z106 : Cubes := z103.append 613 z104
theorem z106Ok : Cover pMidFive .small 674 z106 :=
  z103Ok.append z104Ok
def z107 : Cubes := z106.append 674 z105
theorem z107Ok : Cover pMidFive .small 900 z107 :=
  z106Ok.append z105Ok
def z108 : Cubes := (q3xInput.drop 156)
theorem z108Ok : Cover pMidFive .small 100 z108 :=
  (q3xDone.slice (a:=156) (m:=100) (by decide +kernel)).cover
def z109 : Cubes := q4xInput
theorem z109Ok : Cover pMidFive .small 256 z109 :=
  q4xDone.cover
def z110 : Cubes := q5xInput
theorem z110Ok : Cover pMidFive .small 256 z110 :=
  q5xDone.cover
def z111 : Cubes := q6xInput
theorem z111Ok : Cover pMidFive .small 256 z111 :=
  q6xDone.cover
def z112 : Cubes := (q7xInput.drop 0)
theorem z112Ok : Cover pMidFive .small 41 z112 :=
  (q7xDone.slice (a:=0) (m:=41) (by decide +kernel)).cover
def z113 : Cubes := (q33xInput.drop 101)
theorem z113Ok : Cover pMidFive .small 155 z113 :=
  (q33xDone.slice (a:=101) (m:=155) (by decide +kernel)).cover
def z114 : Cubes := q34xInput
theorem z114Ok : Cover pMidFive .small 256 z114 :=
  q34xDone.cover
def z115 : Cubes := (q35xInput.drop 0)
theorem z115Ok : Cover pMidFive .small 29 z115 :=
  (q35xDone.slice (a:=0) (m:=29) (by decide +kernel)).cover
def z116 : Cubes := (q54xInput.drop 98)
theorem z116Ok : Cover pMidFive .small 60 z116 :=
  (q54xDone.slice (a:=98) (m:=60) (by decide +kernel)).cover
def z117 : Cubes := (q59xInput.drop 49)
theorem z117Ok : Cover pMidFive .small 4 z117 :=
  (q59xDone.slice (a:=49) (m:=4) (by decide +kernel)).cover
def z118 : Cubes := (q61xInput.drop 0)
theorem z118Ok : Cover pMidFive .small 32 z118 :=
  (q61xDone.slice (a:=0) (m:=32) (by decide +kernel)).cover
def z119 : Cubes := (q63xInput.drop 43)
theorem z119Ok : Cover pMidFive .small 3 z119 :=
  (q63xDone.slice (a:=43) (m:=3) (by decide +kernel)).cover
def z120 : Cubes := (q70xInput.drop 182)
theorem z120Ok : Cover pMidFive .small 150 z120 :=
  (q70xDone.slice (offset:=182) (m:=150) (by decide +kernel)).apply (z107Ok.routeTo (v:=(q70xLeft.drop 182)) (code:=0x0351034f029a035e02860260017b017a01730171016f016c01660159025a01560150014e014c014a013a01380136012e012c012a01280126012401220120011e0119025301130111010f0107024e024b0246032000f300f10245024400f000eb00e500e300df00dd00db024000c700c200bf023c00af00ad00ab030e00a800a6030900a0009400920233008f0083007c0281007802f402f3006e006c006b022202e80064005c005a021e0054004e0048004600440042003f02e1021a033700350034002f002b002302cf001e02120332027c0210027b0206020502c800130203000c01ff00040002000001fc01fa027a01ef01ed01eb01e9027901dd027801d702750274027301cc0272027001bd01b8026d0269019d019b02670190018e018c018a02650187018302a102a0) (by decide +kernel) (by decide +kernel)) (z107Ok.routeTo (v:=(q70xRight.drop 182)) (code:=0x029f029e034e029b02610262017f017e017401720170016d0167015a015801570151014f014d014b013b01390137012f012d012b01290127012501230121011f011a01180114011201100108024f024c0247032100f400f203190318031700ec00e600e400e000de00dc00da00c800c300c000be00b000ae00ac00aa00a900a700a200a100950093009100900084007d022d008e00710070006f006d02f2033a00660065005d005b00590055004f00490047004500430040003e02e002dd003602da0030002c00240020001f001d033302110330020f032f002e001900180012000d000a00050003000101fd01fb01f501f001ee01ec01ea01e301de01dc01d801d201cf01ce01cd032901c901be01b901ad01a1019e019c01970191018f018d018b018901880184036d0182) (by decide +kernel) (by decide +kernel))
def z121 : Cubes := (q82xInput.drop 60)
theorem z121Ok : Cover pMidFive .small 249 z121 :=
  (q82xDone.slice (offset:=60) (m:=249) (by decide +kernel)).apply (z107Ok.routeTo (v:=(q82xLeft.drop 60)) (code:=0x038303810368037f02980263017901770175016e016a01680165016301620160015f015d015b015401520149014801460144014301410140013e013c0134032601320130011c011b01160115010c010a0250024d024a00ff00fd032500fc032200f900f700f6031d00f5031a00ef031500ee00e70310030f00e100d800d600d400d200d000ce00cd00cb00c900c500c400bc00bb00b900b700b500b400b200b1030c030b00a400a303080307030603040348009d009c0099009702340347030102ff02fe02fd008c008a008800860085008203450080007e022e022c0343022a007b007902fa007702f802f700750073035b02f6037d007202f5033c033b02f002ef02ee037902eb03390068006702e702e502e402e3035800620061005f005e00570056005300510050004c004a003d003b003a0038003700320031021402d802d702d60355002900280026035402d402d3035300250022002102cc001a020e020802cb001602c9001402c602c50010000e000b020002c302c20008000601f301f101e701e501e401e201e001df01da01d901d601d501d401d301d001ca01c701c601c401c201c001bf01bb01ba02bd01b601b501b402bb01b302b902b801b102b602b501ae01ab01aa02b301a802b201a602b002af01a502ad02ac01a402a902a801a201a002a602a4019602a201930192) (by decide +kernel) (by decide +kernel)) (z107Ok.routeTo (v:=(q82xRight.drop 60)) (code:=0x036c03820369038002990264025f01780176025e016b0169025d0164025c0161025b015e015c015501530259025801470145025701420256013f013d0135025501330131011d025401170252010d010b025102840283024900fe02480324032300fa00f8031f031e031c031b03160349024300e80311024100e200d900d700d500d3023f00cf023e00cc00ca00c6023d00bd023b00ba00b800b6023a00b30239030d023800a5030a0237009f023603050303009e0302009a00980235023202310300008d0230022f008b0089008702fc0346035d02fb007f02820280022b027f0229007a0228022702f90226007600740225033f033e033d037c0224022302f1037b006a037a02ec02ea006902e9022102e6022003380359006302e20060021f0058021d021c0052021b004d004b0218003c0217003902db00330216021502d9002d03570356002a02d50027033602130335033402d202d102d002cd001b03760209001702ca0204001502c702020011000f02c40201032e01fe0009000701f401f201e801e6032d032c01e1032b01db02c102c0032a027602bf01d101cb01c8027101c501c301c1026f01bc02be037401b7026e02bc037302ba037201b202b7037101b001af01ac02b4037001a901a702b1036f026c02ae036e026b02ab02aa026a01a302a7019f019802a3019501940266) (by decide +kernel) (by decide +kernel))
def z122 : Cubes := (q92xInput.drop 51)
theorem z122Ok : Cover pMidFive .small 17 z122 :=
  (q92xDone.slice (offset:=51) (m:=17) (by decide +kernel)).apply (z107Ok.routeTo (v:=(q92xLeft.drop 51)) (code:=0x037e0314031303120340035a0378037702de02dc02ce020c020a01f801f6037502a5) (by decide +kernel) (by decide +kernel)) (z107Ok.routeTo (v:=(q92xRight.drop 51)) (code:=0x0285024200ed00e90341027e0041027d02df0219001c020d020b01f901f702770268) (by decide +kernel) (by decide +kernel))
def z123 : Cubes := (q101xInput.drop 41)
theorem z123Ok : Cover pMidFive .small 34 z123 :=
  (q101xDone.slice (offset:=41) (m:=34) (by decide +kernel)).apply (z107Ok.routeTo (v:=(q101xLeft.drop 41)) (code:=0x03520350036b036a03280367029d029c0366036503640363036203610360035f0327010e0109034b034a00fb00ea00d100c1009b00960081034202ed0207019901810180) (by decide +kernel) (by decide +kernel)) (z107Ok.routeTo (v:=(q101xRight.drop 41)) (code:=0x02970296029502940293029202910290028f028e028d028c028b028a028902880287017d017c034d034c01060105010401030102010101000344035c0331019a01860185) (by decide +kernel) (by decide +kernel))
def z124 : Cubes := z108.append 100 z109
theorem z124Ok : Cover pMidFive .small 356 z124 :=
  z108Ok.append z109Ok
def z125 : Cubes := z110.append 256 z111
theorem z125Ok : Cover pMidFive .small 512 z125 :=
  z110Ok.append z111Ok
def z126 : Cubes := z112.append 41 z113
theorem z126Ok : Cover pMidFive .small 196 z126 :=
  z112Ok.append z113Ok
def z127 : Cubes := z114.append 256 z115
theorem z127Ok : Cover pMidFive .small 285 z127 :=
  z114Ok.append z115Ok
def z128 : Cubes := z116.append 60 z117
theorem z128Ok : Cover pMidFive .small 64 z128 :=
  z116Ok.append z117Ok
def z129 : Cubes := z118.append 32 z119
theorem z129Ok : Cover pMidFive .small 35 z129 :=
  z118Ok.append z119Ok
def z130 : Cubes := z120.append 150 z121
theorem z130Ok : Cover pMidFive .small 399 z130 :=
  z120Ok.append z121Ok
def z131 : Cubes := z122.append 17 z123
theorem z131Ok : Cover pMidFive .small 51 z131 :=
  z122Ok.append z123Ok
def z132 : Cubes := z124.append 356 z125
theorem z132Ok : Cover pMidFive .small 868 z132 :=
  z124Ok.append z125Ok
def z133 : Cubes := z126.append 196 z127
theorem z133Ok : Cover pMidFive .small 481 z133 :=
  z126Ok.append z127Ok
def z134 : Cubes := z128.append 64 z129
theorem z134Ok : Cover pMidFive .small 99 z134 :=
  z128Ok.append z129Ok
def z135 : Cubes := z130.append 399 z131
theorem z135Ok : Cover pMidFive .small 450 z135 :=
  z130Ok.append z131Ok
def z136 : Cubes := z132.append 868 z133
theorem z136Ok : Cover pMidFive .small 1349 z136 :=
  z132Ok.append z133Ok
def z137 : Cubes := z134.append 99 z135
theorem z137Ok : Cover pMidFive .small 549 z137 :=
  z134Ok.append z135Ok
def z138 : Cubes := z136.append 1349 z137
theorem z138Ok : Cover pMidFive .small 1898 z138 :=
  z136Ok.append z137Ok
def z139 : Cubes := (q7xInput.drop 41)
theorem z139Ok : Cover pMidFive .small 215 z139 :=
  (q7xDone.slice (a:=41) (m:=215) (by decide +kernel)).cover
def z140 : Cubes := q8xInput
theorem z140Ok : Cover pMidFive .small 256 z140 :=
  q8xDone.cover
def z141 : Cubes := q9xInput
theorem z141Ok : Cover pMidFive .small 256 z141 :=
  q9xDone.cover
def z142 : Cubes := q10xInput
theorem z142Ok : Cover pMidFive .small 256 z142 :=
  q10xDone.cover
def z143 : Cubes := q11xInput
theorem z143Ok : Cover pMidFive .small 256 z143 :=
  q11xDone.cover
def z144 : Cubes := q12xInput
theorem z144Ok : Cover pMidFive .small 256 z144 :=
  q12xDone.cover
def z145 : Cubes := q13xInput
theorem z145Ok : Cover pMidFive .small 256 z145 :=
  q13xDone.cover
def z146 : Cubes := (q14xInput.drop 0)
theorem z146Ok : Cover pMidFive .small 103 z146 :=
  (q14xDone.slice (a:=0) (m:=103) (by decide +kernel)).cover
def z147 : Cubes := (q35xInput.drop 29)
theorem z147Ok : Cover pMidFive .small 227 z147 :=
  (q35xDone.slice (a:=29) (m:=227) (by decide +kernel)).cover
def z148 : Cubes := q36xInput
theorem z148Ok : Cover pMidFive .small 256 z148 :=
  q36xDone.cover
def z149 : Cubes := (q37xInput.drop 0)
theorem z149Ok : Cover pMidFive .small 253 z149 :=
  (q37xDone.slice (a:=0) (m:=253) (by decide +kernel)).cover
def z150 : Cubes := (q54xInput.drop 158)
theorem z150Ok : Cover pMidFive .small 98 z150 :=
  (q54xDone.slice (a:=158) (m:=98) (by decide +kernel)).cover
def z151 : Cubes := (q55xInput.drop 0)
theorem z151Ok : Cover pMidFive .small 9 z151 :=
  (q55xDone.slice (a:=0) (m:=9) (by decide +kernel)).cover
def z152 : Cubes := (q59xInput.drop 53)
theorem z152Ok : Cover pMidFive .small 18 z152 :=
  (q59xDone.slice (a:=53) (m:=18) (by decide +kernel)).cover
def z153 : Cubes := (q61xInput.drop 32)
theorem z153Ok : Cover pMidFive .small 224 z153 :=
  (q61xDone.slice (a:=32) (m:=224) (by decide +kernel)).cover
def z154 : Cubes := (q62xInput.drop 0)
theorem z154Ok : Cover pMidFive .small 20 z154 :=
  (q62xDone.slice (a:=0) (m:=20) (by decide +kernel)).cover
def z155 : Cubes := (q63xInput.drop 46)
theorem z155Ok : Cover pMidFive .small 13 z155 :=
  (q63xDone.slice (a:=46) (m:=13) (by decide +kernel)).cover
def z156 : Cubes := (q64xInput.drop 0)
theorem z156Ok : Cover pMidFive .small 2 z156 :=
  (q64xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z157 : Cubes := (q65xInput.drop 2)
theorem z157Ok : Cover pMidFive .small 4 z157 :=
  (q65xDone.slice (a:=2) (m:=4) (by decide +kernel)).cover
def z158 : Cubes := (q66xInput.drop 17)
theorem z158Ok : Cover pMidFive .small 1 z158 :=
  (q66xDone.slice (a:=17) (m:=1) (by decide +kernel)).cover
def z159 : Cubes := (q69xInput.drop 0)
theorem z159Ok : Cover pMidFive .small 2 z159 :=
  (q69xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z160 : Cubes := (q70xInput.drop 332)
theorem z160Ok : Cover pMidFive .small 180 z160 :=
  (q70xDone.slice (offset:=332) (m:=180) (by decide +kernel)).apply (z138Ok.routeTo (v:=(q70xLeft.drop 332)) (code:=0x06cf05f706cd06cc06cb05f6005806c906c804eb056c056b04e90056005404e8005104e704e606c106bf06be06bc06ba004d06b806b206b004e006ad06ab06a906a705eb05ea06a505e804dc06a2004604db004305e706a005e605e5003c003604d9003304d6069d069b05de04d4069904d2002e0696069406920691068f068d0027002304c904c704c504c00565073c073b068604b404b104ad04ab04a8002204a50020001e001c068306820680067e001404a104a0049c067a0678000c000704960000056304920490048e048a06770676047705c504740472046e05c30460067504570455045204500674043e04390437043506710426041f05be066905ba0668040e040c0665066406620661065f040203fc065903f7065403eb065103e903e503dd064503d2064303d003ce03cc03ca03c90547063e05b003bc03ba03b605ab03b203af03ad03ab03a903a703a505aa03a203a0039e039c039a0398039603930391038f038d) (by decide +kernel) (by decide +kernel)) (z138Ok.routeTo (v:=(q70xRight.drop 332)) (code:=0x06d0005e06ce074e005d005a005904ed04ec06c706c606c505f4005700550053005206c406c306c206c0074306bd06bb004e06b906b306b106af06ae06ac06aa06a8004a004906a6004806a406a3004700450044004006a1003f003e003d003704da0034069f069e069c003204d5069a05dc002f06970695069300290690068e0028002404ca04c804c6068704bf04be04ea04b904b504b204ae04ac0698002b04a60021001f001d068906880681067f001504a2067c049d067b0679000d000804970001049405c70491048f048b048504800478047604750473046f05c40461045d04580456045304510444043f043a04380436043404270420041e041804150414040f040d04130667066304080660040303fd065a03f803f203ec065203ea03e603de03d803d3064403d103cf03cd03cb074a03c3063f03bf03bd03bb03b703b503b303b403ae03ac03aa03a803a603a403a303a1039f039d039b039903970394039203900581) (by decide +kernel) (by decide +kernel))
def z161 : Cubes := (q71xInput.drop 0)
theorem z161Ok : Cover pMidFive .small 437 z161 :=
  (q71xDone.slice (offset:=0) (m:=437) (by decide +kernel)).apply (z138Ok.routeTo (v:=(q71xLeft.drop 0)) (code:=0x03870383037f037c037a059d059c037605970373036e036c0366036403620360035e035c035a035803540351034f034b03490595059305920342033d058f058e058c058a0588058703390337033503330331032f032d032703250324032303210320031e031c031b03190317031503130311030f030d030b0309030703050303030102ff02fd02fb02f902f702f502f302f102ef02ed02eb02e702e502e302e102df02dd02db02d902d602d402d202d002ce02cc02ca02c802c602c402c202c002be02bc02ba02b802b502b202b002ae02ac02aa02a802a602a402a202a0029f029e029d029b02990297029502930291028f028d028b02890287028502830281027f027d054305840583063b073507340582057b057a0579027a02780276027402720270026e026c053f02690267026502630261025f025d025b02590257025502530251024f024d024b02490247053d024402420240023e023c023a02380236023402320230022e022c022a02280226053c0223053b053a021f021d021b021902170539021405380211020f020d020b020902070205020101ff01fd01fb01f901f701f501f301f101ef01ed01eb01e901e701e501e301e101df01dd01db01d901d70536057801d5053401ce01cc01ca053101c301c001be01bc053001b901b601b401b2052f01ad052e01aa01a801a601a401a201a0019801940192052d0182017a0528052501720171016f016e0524016d016c052301690167016401630522015c015a015801560521014f014d014b051e01480144051d051c051b013d013b051a01380136013401320519012f012d012b01290127012501230121011b051805160116072e0113010d010c0109010705150104057605140512072b0631051107280726072400fe072200f6062a050f00f4071e071b07190717071500ec00ea00e700e500e200e000db00d90713050b071100d500d300d200cd075800ca070f0757061800c600c40755050800c2050700bf00bd0506070900b800b607070706070500b307030701061206ff050100ac06fb06fa050006f806f6075204fc06f306f100a406ef075100a004fa06ed06eb06ea04f906e7009b009904f8009600920090008e008b04f60088008604f5008306030080007e007d060100780076007106e506e304f406e006de06dc075006da074f05fb006a006704f304f204f10061005f06d706d506d306d1) (by decide +kernel) (by decide +kernel)) (z138Ok.routeTo (v:=(q71xRight.drop 0)) (code:=0x038803840389037d037b03790378037703750374036f036d0367036503630361035f035d035b0359035503520350034c034a059b059403440343033e0590033c058d058b0589033b033a03380336033403320330032e032803260348034703220346031f031d0345031a03180316031403120310030e030c030a0308030603040302030002fe02fc02fa02f802f602f402f202f002ee02ec02e802e602e402e202e002de02dc02da02d702d502d302d102cf02cd02cb02c902c702c502c302c102bf02bd02bb02b902b602b302b102af02ad02ab02a902a702a502a302a102d802b702b4029c029a02980296029402920290028e028c028a02880286028402820280027e054407690768063c05a7058005a5054205410540027b02790277027502730271026f026d026b026a02680266026402620260025e025c025a02580256025402520250024e024c024a02480246024502430241023f023d023b02390237023502330231022f022d022b0229022702250224022202210220021e021c021a021802160215021302120210020e020c020a020802060202020001fe01fc01fa01f801f601f401f201f001ee01ec01ea01e801e601e401e201e001de01dc01da01d80537053501d601d401cf01cd01cb01c901c401c101bf01bd01bb01ba01b701b501b301af01ae01ac01ab01a901a701a501a301a101990195019301910183017b01c201b801b101b00170019f019e019d019c016b016a0168019b019a0162015d015b0159015701550150014e014c014a0149014501430140013f013e013c013a013901370135013301310130012e012c012a0128012601240122011c017905170730072f0178010e0177010a0108010601050103072d0513072c0101072a07290727072500ff072300f700f507210720071f071c071a0718071600ed00eb00e800e600e300e100dc00da0714061c071200d600d4061a00ce00cc00cb071000c900c800c700c50756050900c300c100c000be070b070a00b900b70708075400b500b40704070200b1070006fe00ad06fc060c00ab06f906f700a706f506f406f200a506f000a200a1060406ee06ec009f06e906e8009c009a0098009700930091008f008c008a008900870085008400820081007f0602007a00790077007206e606e406e206e106df06dd006e06db006d006c006b006806d9006600650062006006d806d606d406d2) (by decide +kernel) (by decide +kernel))
def z162 : Cubes := (q82xInput.drop 309)
theorem z162Ok : Cover pMidFive .small 203 z162 :=
  (q82xDone.slice (offset:=309) (m:=203) (by decide +kernel)).apply (z138Ok.routeTo (v:=(q82xLeft.drop 309)) (code:=0x017c0639063801760174017301650160015e01540152015101460141011f011d063701190117011406350111010f010b0632010000fc00fa062700f100f000ef00ee00e900e4062100de00dd061e00d800d700d000cf070e0617070d0616070c00bb00ba061400b2060f074500af00ae060d00aa060b00a80609060800a600a30605009d0094008d007b0074006904ef005b06ca056f05f5005004e405ef074c074204de05e90041003a003905e20038003505dd0030002c002a05d7073d05d504cf04ce04cd04cb04c304c104bc04b604af04a905d1068400180016001205cc000f000e05cb0499000a0009000600050004000205c6048d048c0488048604830481047f047d047b04790470046c046a0468046605c204640462045e045b0459044e044d044b044904470445044304420440043b04320430042e042d05bf042b042a042804230421041b0419041705bb0411041005b805b70409040505b6040003fe03f903f503f303f103f003ed03e703e303e203df03db03d905b403d603d405b203c703c503c403c103c003b903b805ac05a80748) (by decide +kernel) (by decide +kernel)) (z138Ok.routeTo (v:=(q82xRight.drop 309)) (code:=0x017d0577052905270175052601660161015f05200153051f014701420120011e011a063601180115011206340110063301020630062d00fb050d06260625062407470623062200df0620061f050c061d061b00d10619050a057505740573057200bc050405030613061007460753074406fd04ff00a9060a04fe04fd0607060604fb009e009504f7007c007505fa04f0005c05710570056e05f304e504e305ee04e104df04dd004205e30741074005e104d704d30031002d05db04d105d605690568056705d304cc04c404c204bd04b704b004aa04a70685001904a30013049f0010049e049b049a000b049805ca05c9049500030560055f055e0489048704840482055d047e047c047a0471046d046b04690467055c04650463045f055b045a044f055a044c044a04480446067305c10441043c05c00431042f05590558042c073804290557042205bd041a05bc0416066605550554040b040a04060404040103ff03fa03f603f405b5055003ee03e803e4054f064a03dc03da054a03d703d505b303c803c6064203c2054605ae05ad054505a90749) (by decide +kernel) (by decide +kernel))
def z163 : Cubes := (q83xInput.drop 0)
theorem z163Ok : Cover pMidFive .small 21 z163 :=
  (q83xDone.slice (offset:=0) (m:=21) (by decide +kernel)).apply (z138Ok.routeTo (v:=(q83xLeft.drop 0)) (code:=0x0766076407620760075e075c075a063a0731020301d301d101d001c701c50196018f018601840180017e) (by decide +kernel) (by decide +kernel)) (z138Ok.routeTo (v:=(q83xRight.drop 0)) (code:=0x0767076507630761075f075d075b0759053e0204053301d2053201c801c601970190018701850181017f) (by decide +kernel) (by decide +kernel))
def z164 : Cubes := (q92xInput.drop 68)
theorem z164Ok : Cover pMidFive .small 81 z164 :=
  (q92xDone.slice (offset:=68) (m:=81) (by decide +kernel)).apply (z138Ok.routeTo (v:=(q92xLeft.drop 68)) (code:=0x0340033f032b032902e90733018d018b018a0188052a062f062e00f900f8071d00f300f20615061100b005ff00730070006f00640063074d05f1004f06b606b4004c004b003b05e005df073e05da068a0026002505d404ba04b305d2001b001a05ce001700110493073a0739043d043304250424041d041c066a05b903fb065c065b06570656065503ef03e1064e064d064c03e006480647064607370641064003be) (by decide +kernel) (by decide +kernel)) (z138Ok.routeTo (v:=(q92xRight.drop 68)) (code:=0x03410591032c032a02ea05a6018e018c052c0189052b051000fd062c062b050e0629062805050502060e060005fe05fd05fc05f905f8056d05f205f006b706b505ed05ec05e404d8073f056a068c068b05d905d8056604bb074b056405d005cf04a405cd067d05c80562056106720670066f066e066d066c066b0556065e065d055306580552055106530650064f054e054d064b0649054c054b054905b1054805af) (by decide +kernel) (by decide +kernel))
def z165 : Cubes := (q101xInput.drop 75)
theorem z165Ok : Cover pMidFive .small 27 z165 :=
  (q101xDone.slice (offset:=75) (m:=27) (by decide +kernel)).apply (z138Ok.routeTo (v:=(q101xLeft.drop 75)) (code:=0x0386038503820381038003710370036b036a03690368035703560353034e034d0585027c0736063d073204e204b8045404070395038e) (by decide +kernel) (by decide +kernel)) (z138Ok.routeTo (v:=(q101xRight.drop 75)) (code:=0x038c05a405a3038b038a05a205a105a0059f037e059e059a05990598037205960586057e057d057c057f04ee04d0045c041203b103b0) (by decide +kernel) (by decide +kernel))
def z166 : Cubes := z139.append 215 z140
theorem z166Ok : Cover pMidFive .small 471 z166 :=
  z139Ok.append z140Ok
def z167 : Cubes := z141.append 256 z142
theorem z167Ok : Cover pMidFive .small 512 z167 :=
  z141Ok.append z142Ok
def z168 : Cubes := z143.append 256 z144
theorem z168Ok : Cover pMidFive .small 512 z168 :=
  z143Ok.append z144Ok
def z169 : Cubes := z145.append 256 z146
theorem z169Ok : Cover pMidFive .small 359 z169 :=
  z145Ok.append z146Ok
def z170 : Cubes := z147.append 227 z148
theorem z170Ok : Cover pMidFive .small 483 z170 :=
  z147Ok.append z148Ok
def z171 : Cubes := z149.append 253 z150
theorem z171Ok : Cover pMidFive .small 351 z171 :=
  z149Ok.append z150Ok
def z172 : Cubes := z151.append 9 z152
theorem z172Ok : Cover pMidFive .small 27 z172 :=
  z151Ok.append z152Ok
def z173 : Cubes := z153.append 224 z154
theorem z173Ok : Cover pMidFive .small 244 z173 :=
  z153Ok.append z154Ok
def z174 : Cubes := z155.append 13 z156
theorem z174Ok : Cover pMidFive .small 15 z174 :=
  z155Ok.append z156Ok
def z175 : Cubes := z157.append 4 z158
theorem z175Ok : Cover pMidFive .small 5 z175 :=
  z157Ok.append z158Ok
def z176 : Cubes := z159.append 2 z160
theorem z176Ok : Cover pMidFive .small 182 z176 :=
  z159Ok.append z160Ok
def z177 : Cubes := z161.append 437 z162
theorem z177Ok : Cover pMidFive .small 640 z177 :=
  z161Ok.append z162Ok
def z178 : Cubes := z163.append 21 z164
theorem z178Ok : Cover pMidFive .small 102 z178 :=
  z163Ok.append z164Ok
def z179 : Cubes := z166.append 471 z167
theorem z179Ok : Cover pMidFive .small 983 z179 :=
  z166Ok.append z167Ok
def z180 : Cubes := z168.append 512 z169
theorem z180Ok : Cover pMidFive .small 871 z180 :=
  z168Ok.append z169Ok
def z181 : Cubes := z170.append 483 z171
theorem z181Ok : Cover pMidFive .small 834 z181 :=
  z170Ok.append z171Ok
def z182 : Cubes := z172.append 27 z173
theorem z182Ok : Cover pMidFive .small 271 z182 :=
  z172Ok.append z173Ok
def z183 : Cubes := z174.append 15 z175
theorem z183Ok : Cover pMidFive .small 20 z183 :=
  z174Ok.append z175Ok
def z184 : Cubes := z176.append 182 z177
theorem z184Ok : Cover pMidFive .small 822 z184 :=
  z176Ok.append z177Ok
def z185 : Cubes := z178.append 102 z165
theorem z185Ok : Cover pMidFive .small 129 z185 :=
  z178Ok.append z165Ok
def z186 : Cubes := z179.append 983 z180
theorem z186Ok : Cover pMidFive .small 1854 z186 :=
  z179Ok.append z180Ok
def z187 : Cubes := z181.append 834 z182
theorem z187Ok : Cover pMidFive .small 1105 z187 :=
  z181Ok.append z182Ok
def z188 : Cubes := z183.append 20 z184
theorem z188Ok : Cover pMidFive .small 842 z188 :=
  z183Ok.append z184Ok
def z189 : Cubes := z186.append 1854 z187
theorem z189Ok : Cover pMidFive .small 2959 z189 :=
  z186Ok.append z187Ok
def z190 : Cubes := z188.append 842 z185
theorem z190Ok : Cover pMidFive .small 971 z190 :=
  z188Ok.append z185Ok
def z191 : Cubes := z189.append 2959 z190
theorem z191Ok : Cover pMidFive .small 3930 z191 :=
  z189Ok.append z190Ok
def z192 : Cubes := (q14xInput.drop 103)
theorem z192Ok : Cover pMidFive .small 153 z192 :=
  (q14xDone.slice (a:=103) (m:=153) (by decide +kernel)).cover
def z193 : Cubes := q15xInput
theorem z193Ok : Cover pMidFive .small 256 z193 :=
  q15xDone.cover
def z194 : Cubes := q16xInput
theorem z194Ok : Cover pMidFive .small 256 z194 :=
  q16xDone.cover
def z195 : Cubes := q17xInput
theorem z195Ok : Cover pMidFive .small 256 z195 :=
  q17xDone.cover
def z196 : Cubes := (q18xInput.drop 0)
theorem z196Ok : Cover pMidFive .small 100 z196 :=
  (q18xDone.slice (a:=0) (m:=100) (by decide +kernel)).cover
def z197 : Cubes := (q37xInput.drop 253)
theorem z197Ok : Cover pMidFive .small 3 z197 :=
  (q37xDone.slice (a:=253) (m:=3) (by decide +kernel)).cover
def z198 : Cubes := q38xInput
theorem z198Ok : Cover pMidFive .small 256 z198 :=
  q38xDone.cover
def z199 : Cubes := q39xInput
theorem z199Ok : Cover pMidFive .small 256 z199 :=
  q39xDone.cover
def z200 : Cubes := q40xInput
theorem z200Ok : Cover pMidFive .small 256 z200 :=
  q40xDone.cover
def z201 : Cubes := q41xInput
theorem z201Ok : Cover pMidFive .small 256 z201 :=
  q41xDone.cover
def z202 : Cubes := (q42xInput.drop 0)
theorem z202Ok : Cover pMidFive .small 14 z202 :=
  (q42xDone.slice (a:=0) (m:=14) (by decide +kernel)).cover
def z203 : Cubes := (q55xInput.drop 9)
theorem z203Ok : Cover pMidFive .small 155 z203 :=
  (q55xDone.slice (a:=9) (m:=155) (by decide +kernel)).cover
def z204 : Cubes := (q59xInput.drop 71)
theorem z204Ok : Cover pMidFive .small 37 z204 :=
  (q59xDone.slice (a:=71) (m:=37) (by decide +kernel)).cover
def z205 : Cubes := (q62xInput.drop 20)
theorem z205Ok : Cover pMidFive .small 52 z205 :=
  (q62xDone.slice (a:=20) (m:=52) (by decide +kernel)).cover
def z206 : Cubes := (q63xInput.drop 59)
theorem z206Ok : Cover pMidFive .small 16 z206 :=
  (q63xDone.slice (a:=59) (m:=16) (by decide +kernel)).cover
def z207 : Cubes := (q64xInput.drop 2)
theorem z207Ok : Cover pMidFive .small 3 z207 :=
  (q64xDone.slice (a:=2) (m:=3) (by decide +kernel)).cover
def z208 : Cubes := (q65xInput.drop 6)
theorem z208Ok : Cover pMidFive .small 4 z208 :=
  (q65xDone.slice (a:=6) (m:=4) (by decide +kernel)).cover
def z209 : Cubes := (q71xInput.drop 437)
theorem z209Ok : Cover pMidFive .small 75 z209 :=
  (q71xDone.slice (offset:=437) (m:=75) (by decide +kernel)).apply (z191Ok.routeTo (v:=(q71xLeft.drop 437)) (code:=0x0e430e410e3f080c0809080308010a350f0507f507ee0a3207ec07e907e20e2c07db07d907d207cf07c107bd0e250e230e2207b10e1f0ef707a70a2a079e079c079a07970e1c0e190bc40bc307860e1607800e130a230e11076f076607640a210bb407610760075e075b0a200759075507530ba10ba0074f074d074b0749074707460bac0bab0baa0ba90b9f0b9e0740073e0a900a8e) (by decide +kernel) (by decide +kernel)) (z191Ok.routeTo (v:=(q71xRight.drop 437)) (code:=0x0e440e420f08080d080a0804080207fe0f0607f607ef080507ed07f407f10e2d07dc07da07d307d007c207be0e260e240efa07b20e200ef807a807a3079f079d079b07980e1d0e1a0792079107870e1707810e1407720e120770076707650bb5076307620bb3075f075c0bb1075a075607540bad0e0e0750074e074c074a07480b9d07440743074207410f400ba80ba70ba60a910a8f) (by decide +kernel) (by decide +kernel))
def z210 : Cubes := (q72xInput.drop 0)
theorem z210Ok : Cover pMidFive .small 498 z210 :=
  (q72xDone.slice (offset:=0) (m:=498) (by decide +kernel)).apply (z191Ok.routeTo (v:=(q72xLeft.drop 0)) (code:=0x073b0739073607340e0d07310f580e0c072c072a0728072607240722071c0b87071507140f540f530e030712071107100f510f4f0e00070c070a070607040702070106ff06fd06f806f606f50dfa0f4d0f4c06e906e706e40f4a06de0df506d706d50b860b820f3d0b7d0deb06d106cf0f3b0de206c906c706c60dde0ddc0ddb06c206ba06b806b60a1c06b006ae06a806a50dc2069a06980f490693068e068a0684067b0675067306710661065f065c0b62065a065606490db30db206440a1706410daa063e063c06370a160634062e06240614060e060c060605f805de05dc05cd05c905c705c505c10b0a0b000afd0aed0a0f0a0e05b20a0d05ac05ab05a605a505a105a005910587057e05750573056d0a05055d054b05450541053f053e053c053a053405320530052e052d05270525051e051c0516051405070ae604fc0ade04f604f404f204f104f004ed04eb04e904e604e404e304dc04da04d804d104c90ac804c204c104bb04ae049909f5048c0482047f046c04660455044f043e043c043a0428041a040c040603fa03f003e803e603e403e203de03dc03c603c203bf03a903a703a50399039703950391038f038d038b038903870385037c037703750364034f034d03490341033d0d8a0d890eed0b970eec0eea0a950a9209d5031709d109cf02ee02e402e002db02c802ba02b802af02ad02a802a4029b02950d6b0d6a02910286027e0277027302710266026402620260025702550251024f024d024b0245023b0238022b02250223021d021b02190213020a02060204020201f10d570d5601da01d209a101c701bd01ba01b701b30a7d0998099401a4019d01990194018b0189018701850181017b0176017401720170016a01680166016401620160015a01580152014c01480146014401410131012e0989097d0120097600fa00f100ee00ed00ec00e700e500e300e200de00d800d600d200d000c800c600c209640eca00c10cdf00bf00b90a7500b500b2095b00af0eb80cbf00aa00a600a3009a009700950952094809450941093e093c008d008900850083007f0ea70a670a660ea200780ea00c960072006f006400610053004f0929092609240920091c09180915090d09060903090108ff08fb08f708f508f308ec08eb0f1f0e880048004500400e84003d003b08e700340f170030002c0027002500230021001f001d001b0019001708df0a5908de08d508d308c708c00e7308ba08b80e7208b108ad08aa08a808a4089d089908920890088908830e6d08820e6b000e0f0c0e670e650e630e6100080007000600040002087c087b0876087408720f0a0f090869086708650861085f085d084e084c0e580e5408310e4f0e4c08270a3e08220f420be40e47) (by decide +kernel) (by decide +kernel)) (z191Ok.routeTo (v:=(q72xRight.drop 0)) (code:=0x073c073a07370735073307320f59072e072d072b0729072707250723071d071807160f570f560f5507210720071f0e020f520f500e01070d071e070707050703071b070006fe06f906f7071a0dfb0f4e0df906ea06e806e50f4b06df06dd06d806d60df406d40f3e0ded0dec06d206d00f3c06cd06ca06c80de00ddf0ddd06c506c306bb06b906b70a1d06b106af06a90dce069c069b06990f3a0694068f068b0685067c06760674067206620660065d0b63065b0657064a0db40648064506420dac0dab063f063d063806360635062f06250615060f060d060705f905df05dd05ce05ca05c805c605c20b0b05b705b605b3063a06390da905ae05ad05f605f105f00d970d96059205e0057f05760574056e0567055e054c054605d505400d8e053d053b053505330531052f05d405280526051f051d0517051505080b2604fd0adf05be05bd04f305bc05bb04ee04ec04ea04e704e50ad70d8d04db04d904d204ca0ac904c30ac204bc04af049a0496048d04830480046d046704560450043f043d043b0429041b040d040703fb03f103e903e703e503e303df03dd03c703c303c003aa03a803a6039a0398039603920390038e038c038a0388038604c80378037603650350034e034a03420f480f470f460d870b980d860eeb0a960a93031c03180d8102f902ef02e502e102dc02c902bb02b902b002ae02a902a5029c02960d6c029302920287027f02780274027202670265026302610258025602520250024e024c0246023c0239022c02260224021e021c021a0214020b02070205020302ca028c028b01db01d30d37026801be01bb01b801b40d2c099901ab01a5019e019a0195018c018a018801860182017c0177017501730171016b01690167016501630161015b01590153014d01490147014501420132012f099d012a0198010f00fb00f200ef01510150014f00e600e4014e00df00d900d700d300d100c900c700c301370edc01360ec900c000ba00b800b600b30f2f00b00eb900ae012d00a700a4009b009800960953094909460942093f093d008e008a0086008400800ea80ca0007b0f2a00790ea10077007300700065006200540050092a094009250921091d09190916090e090709040902090008fc08f808f608f40e8b0e8a0f200e890049004600410f1c003e003c0f1900350f180031002d00280026002400220020001e001c001a001809100e78090a08d608d408c808c10e7408fa08f908b308b208ae08ab08a908a50f12089a08930891088a0e7b0e7a0c070f0d002b0e6a0e680e660e640e620009001600150005000300010000087708750873086f086c086a0868086608620860085e084f084d0e590e5508320e500e4d0828082408230be60be50e48) (by decide +kernel) (by decide +kernel))
def z211 : Cubes := (q83xInput.drop 21)
theorem z211Ok : Cover pMidFive .small 368 z211 :=
  (q83xDone.slice (offset:=21) (m:=368) (by decide +kernel)).apply (z191Ok.routeTo (v:=(q83xLeft.drop 21)) (code:=0x06f306f106e306e00b830de40dd406b306a60a1906a30dca06a106a0068c06690667066506630db70da5062106130da106100a1105da0aee059305640562055f05200ac60ac409fc09f60497046a0465045d045b045904570439043704360417041604140412040a040803e009e503d403d203c803c4037f036a036803470345033e09de09db09d90331031a02d502d302bf0d7c02bd02bc02a2029809bf0284026e026c026b0269023f023d021702150211020809b809b701fa09af01e101e009a90d3f01d00d3c01cf09a00183016e016c01560154014a098c013801350134098a098809860ed609840981012c0115097701090cf20ecb00ff00ce00cc00ca00c400be00bd0cd40cd30cce0ccd0f320f30095c0f2d00ac00ab009f009e095709560955094f094d094b094a093b0a69093a008b00870081007d007c0ea30c94007600750c840c830e950c7b0f280f26005e005d0f2400560055005109270922091f091a0a5f09130911090f090b0909090808fe08fd08f10c4d0f210f1d004a003f003a00390038003708e50e800c2708e10e7c0f15002908dc08da08d908d708d208cf0c1608cc08ca08c608c408c20c1208bd08b908b608b408b008af08ac08a60c0e08a208a0089e089b08970c0d088e0f110c0c08880e6e0c090013001200110f0f0f0e000c000a0bf7087a0879087808700a45086d086b0863085b08580856085408520850084a08490e5c0bf208470e560842083f083d0bed0bec0beb0839083708360835082f082d082c082b082908250e4a0a3b081f081d0be7081b081a08190a380be208140812080f080e080b08070e3b080007ff0bdd0e360bdc07fc07fb07fa07f20f0107eb07ea07e707e507e30bd60f4107d707d50bd007cd07cb0bcf07c807c707c507c007bb07ba07b907b807af07ad0bc807a907a607a507a207a107a0078f0bc20bc1078b078a078907840a2607830782077e077c0a24077a077907780777077507730771076b0bb60bb20baf07570b9c0ba30a8b0a89) (by decide +kernel) (by decide +kernel)) (z191Ok.routeTo (v:=(q83xRight.drop 21)) (code:=0x06f406f20df606e10df10b6b0b690dd306a70a1a0dcc0dcb06a20dc9068d066a066806660664064e06220a140da30da206110a1205db0aef05940d8f0563056009fe0ac70ac50a820a810498046b09ef045e045c045a045809eb043809ea041809e604150413040b040903e10d8b03d509e303c903c50380036b036903480346033f0d840d830d8209d7031b09cb02d402c009c802be0d7b02a3029909c002850d5b026d0d5a026a0240023e02180216021202090a800a7f09b40a7e09ad09ac09aa01d10d3e0d3d0d3b0d2b0184016f016d01570155014b098d01390edb0d0e098b0a78098709850a770a76097f011609780974096f096e010000cf00cd00cb00c50ec50cda0cd509620960095f0f330f31095d0f2e0eb70cbd0cb00caf09580a730a710a6e094e094c0a6d0a6b0a6a0a68008c00880082007e0ca10c970c950e9a0c8c093309320931006d0f290f270e920c620f250c530c520052092809230a63091b0a60091409120a5e090c0a5d0a5c0a5b0c4f08f20c4e0f220f1e004b0c2a0e830e820e810c2908e608e408e308e20c1e0f16002a08dd08db0e7708d80a5608d008ce08cd08cb0a5508c508c30a540a530a5208b708b50a4e0a4c0f4308a70e7108a308a1089f089c08980894088f0a4b088c0e6f0886088500140c060c050f100881000d0bf9087d0a4a0a480a4708710a46086e0bf40864085c08590857085508530851084b0e5d0a4308480a420e570bef0840083e083c083b0e53083a08380e520e510830082e0be90e4b0a3f08260a3d0a3c0820081e081c0a3a0e460e450a390816081508130f070e3e0e3d08080a370e390e380e370a340e350f040f030f0207f30a310e300e2f07e807e607e40bd707d80e2b07d607d107ce07cc07ca07c90a2f07c60e2707bc0a2d0efd0efc07b007ae07ab07aa0ef60ef50ef40ef30ef20790078e078d078c0e180ef10ef00a270eef0bbe077f077d0a250bbc0eee0bbb0bba077607740bb90bb70768075d0bb0075807450ba40a8c0a8a) (by decide +kernel) (by decide +kernel))
def z212 : Cubes := (q92xInput.drop 149)
theorem z212Ok : Cover pMidFive .small 363 z212 :=
  (q92xDone.slice (offset:=149) (m:=363) (by decide +kernel)).apply (z191Ok.routeTo (v:=(q92xLeft.drop 149)) (code:=0x01aa0d1d01a801a601a201a0019f019b0d1a0d1901970d16019601930191018f018e017f017d017a0178015f015d015c01430d110140013e0edd0f380f37013b0f360f350ed9013301300ed70f340d0c0ed40ed30d0b012b012801270d0a012501240d080121011e011c0d070d05011b0d030d010d00011a0ed10cfd01180117011301120110010e010c010a010701060cfa0cf90ece0ecd0cf701050cf40cf30cf10cef01040ced0ceb0102010100fd00fc0ce800f800f700f600f40ce500f30ce30ce100f000eb00e900e800e000dd00db00da00d40ec80ec60cdd0cdb0ec30cd900bc0cd700bb0cd20ec00ccf0ccb0cca0ebe00b700b400b10cc60cc40cc20ebc0cc00eba00ad00a90cbb00a80eb40cb900a500a10eb20eb10cb50cb400a00eaf0cb10cad009d009c00990ead0eac0eab09540eaa095000940ca70093009200910090008f0ea90ca20f2c0c9e0c9c0c9b0ea5007a0f2b0c980c930e9f0e9d0e9c0c920c900c8f0c8d0e990c890e980c870c850c8200740c7f0c7e0071006e0c7a006c006b0c77006a0c7400690e940c700068006700660c6c0c6a0c6800630c650060005f005b0c610c600c5f005a00590e910c5b0c590c570c55005800570e8f091e0e8d0c510c5009050c4c0c4b004e0c480c470c460c440c420e8c004d0c3f0c3d0c3b0c390c37004c0e860c340c3200470c2f004400430c2c00420c280f1b0f1a0c250c230c220c2100360c1f00330c1c00320c19002f002e0e790f140e7608d108c908bf08be08bb0c110c100f130c0f0895088d088b0c0a0c080c030c010010000f0bff0e690bfd0bfb000b0bf80e5f0f0b0bf50e5e085a084608450844084308410bea08330e4e082a0821081808170be00811081008060e3a07fd0e3407f807f70e320bd907f00bd507e10bd307e007de07dd07d40e280f0007c407c307bf0efb07b707b607b507b407b307ac0ef907a40799079507940e1b079307880bbf0785077b0e10076e076c07510a1f0f3f0a8d) (by decide +kernel) (by decide +kernel)) (z191Ok.routeTo (v:=(q92xRight.drop 149)) (code:=0x0d1e099301a901a701a301a10d1c019c0d1b09920d180d170d150d14019201900d130180017e099101790990015e098f0d120ede0d10013f0d0f098e013d013c0a7c0a7b0eda0ed80d0d0a7a0a7909830ed509820980097e0129097c0126097b0d0901230122011f011d097a0d060d0409790d020ed20cff0cfe0ed001190cfc01140cfb01110975010d010b01080973097209710ecf09700cf80cf60cf50ecc096d0cf00cee096c0cec01030cea00fe0ce9096b00f90ce7096a00f50ce60ce409690ce20ce0096800ea096700e1096600dc096500d50cde0ec709630cdc0ec40ec20cd80ec10cd609610cd10cd00ccc0ebf0cc90ebd0cc80cc7095e0cc50cc3095a0cc10ebb0cbe0cbc0eb60cba0eb50eb30cb800a209590cb70cb60eb00cb30cb20eae0cae0cac0cab0caa0a740a720a700ca90a6f095109470ca80ca60ca509440ca409430a6c0ca309390c9f0c9d0ea60c9a0c990a650ea4093809370e9e09360e9b0c9109350c8e0c8b0c8a09340c880c860e970c810c800e960c7d0c7c09300c790c78092f0c760c750c730c720c710c6f0e930c6e0c6d0c6b0c690c670c660c640c63005c092e092d092c0c5e0c5d092b0c5c0c5a0c580c560c540e900a640e8e0a620a6109170f2308f008ef0c4a0c4908ee08ed0c450c430c410c400f440c3e0c3c0c3a0c380c360e870c350c330c310c300e850c2e0c2d0c2b08ea08e908e80c260c2408e00e7f0e7e0c200e7d0c1d0c1b0c1a0c180c170a5a0a580a570e750c150c140c1308bc0a510a500a4f0a4d08960e700c0b088708840c040c020e6c0c0008800bfe087f0bfc0bfa087e0e600bf60a490a440bf30e5b0e5a0bf10bf00bee0a4108340a400be80e490be30e400be10bdf0bde0e3c0a360bdb07f90e330bda0a330e310bd80e2e0bd40a300bd207df0bd10e2a0e290a2e0eff0efe0bce0a2c0bcd0bcc0bcb0bca0bc90e210a2b0e1e0bc707960bc60a290bc50bc00a280e150bbd0a220bb8076d0bae0e0f0a1e0ba5) (by decide +kernel) (by decide +kernel))
def z213 : Cubes := (q93xInput.drop 0)
theorem z213Ok : Cover pMidFive .small 478 z213 :=
  (q93xDone.slice (offset:=0) (m:=478) (by decide +kernel)).apply (z191Ok.routeTo (v:=(q93xLeft.drop 0)) (code:=0x072f0b8d0e070b88070906fb0dfe0dfc06ec0df706db06d90df30df20b7f0b7e0b740de80b710de60b6f0de306cc0dda06c00dd906bd06bc06b506b406ad06ab0dcd0dc80dc70dc50dc4069d0697069106900688068606820dbf067f067d067906770670066f066d066b0dbc0b56065406530b380db6064c06470646063206300da80da7062c062a06280626061f0da4061c061a06180616060a060806040603060105ff05fd05fb05f40da005f205ee05ec05e905e705e505e305e105d805d605c00b200b170b150b0e0b0c05b405b005aa05a90d9a0d9905a405a2059d059c059a0d94059805960590058e058c058a05880585058405820580057c057b057905770571056f0d92056b05690d910d900565055c055a05590557055505530551054f054d054905470544054205380536052b052909ff05230521051a051805120511050f050d050b0509050505030501050004fb0ae004d504d304cf04ce04cb04b904b804b604b404b304b104b004ac04ab04a904a704a504a304a1049f049d049b0495049304920490048e048a048804860484047e047c047b047904770475047404720470046e0468046304620460045f04530451044d044b0449044704450444044204400435043304320430042e042c042a0426042404220420041e041c0410040e04040402040003fe03f803f603f403f203ee03ec03ea03da03d803d603d303d003ce03cc03ca03bd03bb03ba03b803b403b103af03ad03ab03a303a103a0039e039b03820371036e036c0361035f035e035c035b03590356035303510d880ee90ee80ee70ee60f450d850a9403370335033403330332032f032d032b032903270326032403220320031e031503130311030f030e030c030b03090307030503040302030002fe02fc02fa02f70d8002f502f402f202f002ec02ea02e802e602e202dd02da02d802d70d7e02d102cf02cd02cb02c702c502c402c202c10d7a02b702b60d780d7702b50d7502b202b102ab02aa02a60ee50d7202a10d700d6f029d029a0297028f0d690d670d660d650d630d620289028802820280027d0d5e027a0279027502700d5c025e025c025b0259024a0248024302410236023402310230022e022902270221021f020f020e020c01fc01fb01f801f601f401f201f001ee01ed01ec01ea01e901e701e501e20d590d580d540d5301df0d510d4f01dd01dc0d4d0d4b0d4a01d90d470d4501d80d430d4201d501d40d4001cd01cc0d390d380d350d3401ca0d3101c801c501c301c101bf01b90d2d01b501b201b001af0d2a0d290ee20ee10d2701ae0ee00d2401ad0d2301ac0d210d1f) (by decide +kernel) (by decide +kernel)) (z191Ok.routeTo (v:=(q93xRight.drop 0)) (code:=0x07300e080b890e050dff06fc06fa06ee0df806e606dc06da0b850b840def0dee0dea0b730de70b700de506ce0de106c406c106bf06be0dd80dd60dd50a1b0dcf06a4069f0a180dc6069e0dc30dc106920dc006890687068306810680067e067a06780dbe0dbd066e066c0b570dbb0b3f0b3e0b390b300db50db10db006330631062d0a150da6062b062906270620061e061d061b06190617060b060906050a130602060005fe05fc05f505f30d9f05ef05ed05ea05e805e605e405e205d905d70b250d9e0b180b160b0f0b0d0af00d9c0a0c0a0b0a0a05a80d9805a3059e0d95059b05990d9305970a09058f058d058b058905860a0805830581057d0a07057a057805720570056c0a06056a056805660a040a03055b0a0205580556055405520550054e054a05480a01054305390537052c052a0a0005240522051b0519051309fd0510050e050c050a0506050405020ae50ae104fa04d604d404d00d8c04cc04ba09fa04b704b509f904b209f804ad09f704aa04a804a604a404a204a0049e049c09f4049409f30491048f048b04890487048509f2047d09f1047a0478047609f004730471046f0469046409ee046109ed04540452044e044c044a0448044609ec0443044109e9043409e80431042f042d042b0427042504230421041f041d0411040f04050403040103ff03f903f703f503f303ef03ed03eb03db03d903d709e403d103cf03cd03cb03be03bc09e203b903b503b203b003ae03ac03a403a209e1039f039c03830372036f036d0362036009e0035d09df035a0357035403520b990b960b950b940b930b910b900b8f09dd033609dc09da09d80330032e032c032a032809d6032503230321031f031603140312031009d3030d09d2030a0308030609d00303030102ff02fd02fb02f809ce02f60d7f02f302f102ed02eb02e902e702e302de09cd02d909cc02d602d202d002ce02cc09ca02c609c902c30d7d09c709c609c50d7909c40d7602b402b30d7402ac0d7302a709c309c20d7102a0029f029e0d6e0d6d029009c10d6809be028d0d64028a0d610d60028302810d5f027c027b0d5d027609bd026f025f025d09bc025a09bb02490244024202370235023209ba022f022a022802220220021009b9020d09b609b501f901f701f501f309b301ef09b209b101eb09b001e801e601e309ae09ab0d5509a809a70d520d5001de0d4e09a60d4c09a50d490d480d460d4401d70ee401d60d4109a401ce09a30d3a09a20d3601cb0d330d320d3001c601c401c201c00d2f0d2e01b6099f01b1099e099c099b0ee3099a0d280d260d250edf0997099609950d220d20) (by decide +kernel) (by decide +kernel))
def z214 : Cubes := (q101xInput.drop 102)
theorem z214Ok : Cover pMidFive .small 183 z214 :=
  (q101xDone.slice (offset:=102) (m:=183) (by decide +kernel)).apply (z191Ok.routeTo (v:=(q101xLeft.drop 102)) (code:=0x07380713070f070e070b070806f006ef0dfd06ed06eb06e206cb0b6a0dd706b20b680b670dd20dd106ac0b660dd006aa0b6506960695065e0b640b3506510b340db90db80650064f0b330b32064d0b31064b0b2f0b2e0daf0dae06430dad0640063b0623061205fa05f70a1005eb0b2d05d30b2c05d205d105d005cf0b2b0b2a0b290b280b2705cc05cb05c405c305bf0aeb0aea0d9d05b105af0ae90d9b05a70ae8059f05950ae705610ae40ae30ae204ff04fe04f90add04f804f70adc04f50adb0ada0ad904ef0ad804e80ad604e204e104e00ad50ad404df0ad304de04dd0ad20ad104d704cd09fb048109e7041903fd03fc03c103b70aa903b603b30aa80aa7039d0aa6039403930aa5038403810aa4037e037d037b037a037903740aa30373037003670366036303580355034c034b0344034303400b9a033c0a9a0a990a980a970b920f39031d031909d402df0294028e025402530247023a0233022d01e401c901bc018d013a0752073f) (by decide +kernel) (by decide +kernel)) (z191Ok.routeTo (v:=(q101xRight.drop 102)) (code:=0x073d0e0b0e0a0e090b8e0b8c07190b8b0b8a0e060e0407170df00b810b800b7c0b7b0b7a0b790b780b770b760b750de90b7206d30b6e0b6d0b6c0b360b610b600b5f0b5e0b5d0b5c0b5b0b5a0b590b580b550b540b530b520b510b500b4f0dba0b4e0b4d0b4c065906580b4b0b4a0b490b480b470b460b450b4406550b430b420b410b400b3d0b3c0b3b06520b3a0b370b240b230b220b210b1f0b1e0b1d0b1c0b1b0b1a05ba0b1905b90b140b130b120b110b100b090b0805b80b070b060b050b040b030b020b010aff0afe0afc0afb0afa0af90af80af70af60af505b50af40af30af20af10aec0ad00acf0ace04c704c604c504c40acd0acc0acb0aca0aac0aab0ac30aaa0ac10ac00abf0abe0abd0abc0abb0aba04c00ab90ab80ab70ab60ab50ab40ab30ab20ab10ab00aaf04bf0aae04be0aad04bd0ba20b9b0a880a870a860a850a840a83033b0aa20aa1033a033903380aa00a9f0a9e0a9d0a9c0a9b0201020001ff01fe01fd076a0769) (by decide +kernel) (by decide +kernel))
def z215 : Cubes := z192.append 153 z193
theorem z215Ok : Cover pMidFive .small 409 z215 :=
  z192Ok.append z193Ok
def z216 : Cubes := z194.append 256 z195
theorem z216Ok : Cover pMidFive .small 512 z216 :=
  z194Ok.append z195Ok
def z217 : Cubes := z196.append 100 z197
theorem z217Ok : Cover pMidFive .small 103 z217 :=
  z196Ok.append z197Ok
def z218 : Cubes := z198.append 256 z199
theorem z218Ok : Cover pMidFive .small 512 z218 :=
  z198Ok.append z199Ok
def z219 : Cubes := z200.append 256 z201
theorem z219Ok : Cover pMidFive .small 512 z219 :=
  z200Ok.append z201Ok
def z220 : Cubes := z202.append 14 z203
theorem z220Ok : Cover pMidFive .small 169 z220 :=
  z202Ok.append z203Ok
def z221 : Cubes := z204.append 37 z205
theorem z221Ok : Cover pMidFive .small 89 z221 :=
  z204Ok.append z205Ok
def z222 : Cubes := z206.append 16 z207
theorem z222Ok : Cover pMidFive .small 19 z222 :=
  z206Ok.append z207Ok
def z223 : Cubes := z208.append 4 z209
theorem z223Ok : Cover pMidFive .small 79 z223 :=
  z208Ok.append z209Ok
def z224 : Cubes := z210.append 498 z211
theorem z224Ok : Cover pMidFive .small 866 z224 :=
  z210Ok.append z211Ok
def z225 : Cubes := z212.append 363 z213
theorem z225Ok : Cover pMidFive .small 841 z225 :=
  z212Ok.append z213Ok
def z226 : Cubes := z215.append 409 z216
theorem z226Ok : Cover pMidFive .small 921 z226 :=
  z215Ok.append z216Ok
def z227 : Cubes := z217.append 103 z218
theorem z227Ok : Cover pMidFive .small 615 z227 :=
  z217Ok.append z218Ok
def z228 : Cubes := z219.append 512 z220
theorem z228Ok : Cover pMidFive .small 681 z228 :=
  z219Ok.append z220Ok
def z229 : Cubes := z221.append 89 z222
theorem z229Ok : Cover pMidFive .small 108 z229 :=
  z221Ok.append z222Ok
def z230 : Cubes := z223.append 79 z224
theorem z230Ok : Cover pMidFive .small 945 z230 :=
  z223Ok.append z224Ok
def z231 : Cubes := z225.append 841 z214
theorem z231Ok : Cover pMidFive .small 1024 z231 :=
  z225Ok.append z214Ok
def z232 : Cubes := z226.append 921 z227
theorem z232Ok : Cover pMidFive .small 1536 z232 :=
  z226Ok.append z227Ok
def z233 : Cubes := z228.append 681 z229
theorem z233Ok : Cover pMidFive .small 789 z233 :=
  z228Ok.append z229Ok
def z234 : Cubes := z230.append 945 z231
theorem z234Ok : Cover pMidFive .small 1969 z234 :=
  z230Ok.append z231Ok
def z235 : Cubes := z232.append 1536 z233
theorem z235Ok : Cover pMidFive .small 2325 z235 :=
  z232Ok.append z233Ok
def z236 : Cubes := z235.append 2325 z234
theorem z236Ok : Cover pMidFive .small 4294 z236 :=
  z235Ok.append z234Ok
def z237 : Cubes := (q18xInput.drop 100)
theorem z237Ok : Cover pMidFive .small 156 z237 :=
  (q18xDone.slice (a:=100) (m:=156) (by decide +kernel)).cover
def z238 : Cubes := q19xInput
theorem z238Ok : Cover pMidFive .small 256 z238 :=
  q19xDone.cover
def z239 : Cubes := (q20xInput.drop 0)
theorem z239Ok : Cover pMidFive .small 245 z239 :=
  (q20xDone.slice (a:=0) (m:=245) (by decide +kernel)).cover
def z240 : Cubes := (q42xInput.drop 14)
theorem z240Ok : Cover pMidFive .small 242 z240 :=
  (q42xDone.slice (a:=14) (m:=242) (by decide +kernel)).cover
def z241 : Cubes := q43xInput
theorem z241Ok : Cover pMidFive .small 256 z241 :=
  q43xDone.cover
def z242 : Cubes := q44xInput
theorem z242Ok : Cover pMidFive .small 256 z242 :=
  q44xDone.cover
def z243 : Cubes := q45xInput
theorem z243Ok : Cover pMidFive .small 256 z243 :=
  q45xDone.cover
def z244 : Cubes := q46xInput
theorem z244Ok : Cover pMidFive .small 256 z244 :=
  q46xDone.cover
def z245 : Cubes := (q47xInput.drop 0)
theorem z245Ok : Cover pMidFive .small 55 z245 :=
  (q47xDone.slice (a:=0) (m:=55) (by decide +kernel)).cover
def z246 : Cubes := (q55xInput.drop 164)
theorem z246Ok : Cover pMidFive .small 92 z246 :=
  (q55xDone.slice (a:=164) (m:=92) (by decide +kernel)).cover
def z247 : Cubes := (q56xInput.drop 0)
theorem z247Ok : Cover pMidFive .small 57 z247 :=
  (q56xDone.slice (a:=0) (m:=57) (by decide +kernel)).cover
def z248 : Cubes := (q59xInput.drop 108)
theorem z248Ok : Cover pMidFive .small 28 z248 :=
  (q59xDone.slice (a:=108) (m:=28) (by decide +kernel)).cover
def z249 : Cubes := (q63xInput.drop 75)
theorem z249Ok : Cover pMidFive .small 14 z249 :=
  (q63xDone.slice (a:=75) (m:=14) (by decide +kernel)).cover
def z250 : Cubes := (q64xInput.drop 5)
theorem z250Ok : Cover pMidFive .small 10 z250 :=
  (q64xDone.slice (a:=5) (m:=10) (by decide +kernel)).cover
def z251 : Cubes := (q65xInput.drop 10)
theorem z251Ok : Cover pMidFive .small 3 z251 :=
  (q65xDone.slice (a:=10) (m:=3) (by decide +kernel)).cover
def z252 : Cubes := (q67xInput.drop 0)
theorem z252Ok : Cover pMidFive .small 3 z252 :=
  (q67xDone.slice (a:=0) (m:=3) (by decide +kernel)).cover
def z253 : Cubes := (q68xInput.drop 0)
theorem z253Ok : Cover pMidFive .small 2 z253 :=
  (q68xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z254 : Cubes := (q69xInput.drop 2)
theorem z254Ok : Cover pMidFive .small 2 z254 :=
  (q69xDone.slice (a:=2) (m:=2) (by decide +kernel)).cover
def z255 : Cubes := (q72xInput.drop 498)
theorem z255Ok : Cover pMidFive .small 14 z255 :=
  (q72xDone.slice (offset:=498) (m:=14) (by decide +kernel)).apply (z236Ok.routeTo (v:=(q72xLeft.drop 498)) (code:=0x09160810080f0915040008bf08bb03fe08b708b508b108ad08ab08a9) (by decide +kernel) (by decide +kernel)) (z236Ok.routeTo (v:=(q72xRight.drop 498)) (code:=0x0cc80b590b58091c100f08c108bc03ff08b808b608b208ae08ac08aa) (by decide +kernel) (by decide +kernel))
def z256 : Cubes := q73xInput
theorem z256Ok : Cover pMidFive .small 512 z256 :=
  q73xDone.apply (z236Ok.routeTo (v:=q73xLeft) (code:=0x07a40eb10eaf0c7c0c7a0a5c07a20ead07a10eaa0ea80ea60ea40ea3079f0e9f101d01dd0e9a101c01da0e900a5101d30e8e0e8c0e8b0a4f01cf01cd079b01c101bb01b301b101ae01a10c701018019901820180017e017c017a0a3b01740c6e0c6d016c0a37078e0e74078d0e73078c0c690e720e710e700e6f015f078b0e6c078a0e690e670e66078907880e650e640e610e600e5f0e5e07820e5a0e5807810e510c640c630c620c610e50015b07800e4d0e4b0e490e4801590e460e44101301530e420e41077d077a07750e3e07740e330e310e2f0e2d0e2c0e2a0e29014c0e270e250a23076e0139012a012901280126076b01230c5f0a1f0121011b01150c5d0a18011201070c5b0a1100fc0c5a00f707630c5800ef0a0a00ea07620892075f075e075c075907570751074f074d074b0c5407460744088f074207400e07073f073b0a080e030e010dff073800e5073607340731072f072d072c0729072607220720071e00da00d400d300cf00cb071700c100bb0dca09fc00b800b600af00a800a600a200a009ef0c41071000920da6008e008900860c36070a0d9907070705070308880d98070006fc06fa06f806f306f106ed0c3306eb06e806e606e10c3006df06db06d706d306cc06c906c406bf06bd06bb06b906b506b306ae06ac06a606a2069c00800698007d007b09d80075006c0068068f068c09d50c2706840d71005e09cd0057004b09cb0048004608810680067e0c17067a0678067709c70c160674087e06640660065e065c0c13065a064a0640063e063a0878063908770632062e062c062a0624061e061c061906180616061406120040060b08740606060105fc0c09087105f505ec09b30c0500390c03003509ac0d2309aa002e002b002709a60024002109a205d705cd05cb0bf105c30bee05bc05ba05b80bed0bec05b505b305af05ae05aa05a805a605a405a2059a05920591058f0866058c05880581057f057d057b057705730571056f08600be7056905630562055e099205570bdc0bdb0549054605430bd70bd5001c0017053e053d053c0d0b098509840983098200130538053300080006097c085905280001052605240857051f051d051b05150856097b097a050c0505050304fe04fd0bcb09770bc904fa04ee0bc504e304e20bbb0bb90bb70bb40bb20bb004ce090208c204cc084a084904c204c004be04b804b408470ba808420ba20ba00b9e04a1083b0b990b9404990ceb09590491048f048d048c08370b8e0b8c0482047a0b850b840b820b810ce0082d0b7e0cda0cd90471046f046d082604680461045f0b7a0b790b7808220cd6045904570454081d0450044d0b720b6f0b6d043e043c0b69043904370b63043204300816042b042309360420092e0b5b041904170415041304110410040e040c04090407092b) (by decide +kernel) (by decide +kernel)) (z236Ok.routeTo (v:=q73xRight) (code:=0x0eb30eb20eb00c7d0c7b01e707a30eae0eac0eab0ea90ea70ea50a590ea10ea001df01de0a5301dc01db0e9101d601d40e8f0e8d0a5001d201d001ce0a4c0a4b01bc0a4a0a4901af01a20c710a42019a01830181017f017d017b017601750c6f0a3a016d01670ebb0eba0eb90eb80c7f0c7e0eb70eb60eb50eb401eb0e6e0e6d0e6b0e6a0e6810150c680e990e980e950e940e930e920a520e5c0e5b0e590e8a0e890c750c740c730c7201cc01cb0e4f0e4e0e4c0e4a101401ca0e470e45015501540e430a2c077e077b0e400e3f0e3d0e340e320e300e2e0a270e2b0a26014d0e280e2601470a3e018c012b017901780127012501240c6c0a38016a011c01160c5e0a19011301080c5c010000fd016500f80c59101100f000ec00eb0c5507610760077c075d075a075807520750074e074c074a074707450c5307430e090e080c50073c0e050e040e020e000dfb00e60737073507320730072e0a060de80dd707230721071f00db0a020a0100fe00cc00c600c200bc09fd00ba00b900b700b000a900a700a300a1009e0c420dbc00930090008f008a0087070c070b07090708070607040c340702070106fd06fb06f906f406f206ee0d9506ec06e906e706e20c3106e006dc06d806d40d8e06ca06c506c006be06bc06ba06b606b406af06ad06a706a3069d0081007f007e007c09d90076006d0069069009d60c280d840d790060005f00590058004c004a004900470c3509e1067f09c9067b067909de06cb09dd06750c1506650661065f065d0d4d065b064b0641063f063b0c2d06b00c0e0633062f062d062b0625061f061d061a0d4b0617061506130041003f0c0c0607060205fd0c26003e0d5b05ed003a004e004d0c0400360034003100450044002c0028002600250022001e065505ce06440bf205c40bef05bd05bb05b905b705b6062305b405b0062005ab05a905a705a505a3059b0593099905900beb05f8058905820580057e057c05780574057205700be80d17056a05640994055f055a05580bdd0d15054a05470d1309ab0bd6001d0018053f0d0d0d0c09860d0a0d090bd100150014000f05340009000700030bcf052900020527052505230520051e051c05160bce050f050e050d0506050404ff0bcc09780bca04fc04fb04ef0bc60970096f04de0bba0bb80bb50bb30bb10000090308c304cd0bad0bc804c304c104bf04b904b50bab0ba904b00cf70ba10b9f04a20b9b0b9a0b95049a04950494049f0490048e09570b910b920b8d0483047b0b860ce30b830ce20ce10b800b7f0473047204930470046e046a0469046204600b7b0cd80cd70b770b76045a0458045504520451044e04460b700b6e043f043d0b6a043a04380b64043304310939042c04250b5e0421041b041a092d04180424041404120b5a040f040d040a04080406) (by decide +kernel) (by decide +kernel))
def z257 : Cubes := (q74xInput.drop 0)
theorem z257Ok : Cover pMidFive .small 385 z257 :=
  (q74xDone.slice (offset:=0) (m:=385) (by decide +kernel)).apply (z236Ok.routeTo (v:=(q74xLeft.drop 0)) (code:=0x03fb10c503f203e703d4080c03ca03c40b360b33100803ba0cc410bf03b7080b03b20cc210030b150ff50ff3080208010cba0cb80fec0fea10ab0b080fe6038f07fb038d038b0389038703850fe4037e0fe20fe00fde03760fdc0fda0cb50cb30372036e036b03690367036410a9035d0fd607fa07f9109f0fd1109503520350034d034a0fcf0fcd0fcb0fc907f10cb00fc70fc50fc30cae0cad0fc10fbf0fbd0fbb1092033b1091033403300ae6032d032b031b108910880318108610840ae3031403120ae2107f0ae1030e0fab0fa90caa08a807ee07ed07ec0fa607ea0fa40fa30fa20fa107e90f9f0f9d0f9b0ca90ad207e80f9a0f990f980f970f960f940f920f900f8e0ace02f70f8c02f402f20f8a0f880f860ca70ca607e30f830f810f7f0f7d0f7b07e20f7a0f7902e807df0ac402e60f770ac202e402de02dc0f7502d702d30f7207dd0f700aba0f6e0f6c0f6a0f680f6702c602c40f66106c0ab60f64106a10680ab202c1106002bc02ba02b902b602b302b107dc105e105c105a105810560f6202a602a302a00f600f5f029e0ca307da0f5d0f5b07d90f580f560f540f520f500f4e089e0a9e07d40f4b0f490f470f4507d307d10f420f40028f07cf07cc0f3e0f3c0a9a0f3a028b07ca07c90f3807c80f360c9c0c9a0f340f320f300f2e0f2c028407c30c9702800f290f270f2507c00f230f210f1f0a92027c104e02790c950c930f1d0c9102750f1b0f19104d0272104c026f0f170f150f140f120a8c026902680266026402620a8b025f025d0c90025902570a880f0f0c8e0c8d0f0c0f0a0c8c0c8b024b104b024307bb07ba104810460f01023e0238023607b907b702341043023107b6022f022d10410a7d022b02280a7802250223103d103b10380a76021e0a7507b510350c88103202180214102d0a7102100c86102b020902070205020001fe01fd08c908c808c708c610220ee90ee80ee707af0ee407ad01f70ee00ede0edc0eda0ed8102107ac102007ab0ed60ed407aa0ed10ecf0ecd0ecb0ec90ec807a70ec60ec40ec201f00ec00ebe0ebd0a600ebc0a5f01ec07a5) (by decide +kernel) (by decide +kernel)) (z236Ok.routeTo (v:=(q74xRight.drop 0)) (code:=0x03fc03f403f303e803d5080d03cb03c50b470b34100903d20cc503b903b810be03b310ba10040ff70ff60ff40ff010b10cbb0cb90fed0feb10ac03920fe7039007fc038e038c038a038803860fe5037f0fe30fe10fdf0b020fdd0fdb0cb60cb40373036f036c036a0368036510aa035e0fd710a710a20cb20fd20af203530351034e034b0fd00fce0fcc0fca10940cb10fc80fc60fc40caf10930fc20fc00fbe0fbc033d033c033903350331032e0cab032c031c108a031a031910871085031603150313031110800310030f0fd50faa0fa807f010790cac10900fba0fa50fb90fb80fb70fb610750fa00f9e0f9c107302fc108f0fb50fb40fb30fb20fb10f950f930f910f8f033703360f8d02f510720f8b0f890f870ca810710f850f840f820f800f7e0f7c03250fb00faf03220ac70ac502e70f780321032002df031e0f7602d802d40f730ca50f7102ce0f6f0f6d0f6b0f6902c802c702c50fae107e030d0f65106b1069030c030b0aad02bd030a030902b702b402b202ab105f105d105b105910570f6302a702a402a10f611052029f0ca410510f5e0f5c0f5a0f590f570f550f530f510f4f07d50ca00f4d0f4c0f4a0f480f4610500f440f430f4102d107d0028e0f3f0f3d0f3b0c9f028c07cb0c9e0f39028a0f370c9d0c9b0f350f330f310f2f0f2d02850c990c980f2b0f2a0f280f26104f0f240f220f20027e027d027b027a0c960c940f1e0c9202760f1c0f1a02740273027102700f180f160a8e0f13026b026a02c202670265026302610260025e025b025a02580a890f1002550f0e0f0d0f0b0250024e024c024702440240104a10490f021045023f02390237023507b810440efc023202300a7f022e10420a7e022c0a7a0a79022602240c8a103c10390220021f021d103710360c89103302190215102e021302110c87102c020a02080206020101ff1028102710261025102410230907089d089c0ee60ee50ee20c810ee10edf0edd0edb0ed901f60a660c80101f0ed70ed50ed30ed20ed00ece0ecc0eca01f407a80ec70ec50ec301f10ec10ebf0a6101ef101e01ee01ed01e9) (by decide +kernel) (by decide +kernel))
def z258 : Cubes := (q83xInput.drop 389)
theorem z258Ok : Cover pMidFive .small 123 z258 :=
  (q83xDone.slice (offset:=389) (m:=123) (by decide +kernel)).apply (z236Ok.routeTo (v:=(q83xLeft.drop 389)) (code:=0x04f1097304ed04ec04ea097104e704e60bc204e40bbd04df0d000cff096d04dc04db04da04d904d704d5096c04d204d104cf04ca04c804c604c40bac04bd04bb04b604b304b10ba60cf804ae0ba30cf504ac04ab04a704a504a3095e04a00cf2095c095b0b96049e049c04970cee0cec04960492048b048908320956048604850ce90954048104800953082f09510950094e082b0827047604750cdc094b0474046b046604640463045d08240946094504530cd5044b044904480cd309400447093e04440443044104400b6b093b04360ccd093a0b610b60042904270ccb0426093509320930092909260924091d08ba0b5708b308af) (by decide +kernel) (by decide +kernel)) (z236Ok.routeTo (v:=(q83xRight.drop 389)) (code:=0x04f204f00972085304eb04e904e80bc40bc304e5084f0d020d01096e0bbc04dd0cfe0cfd0cfc04d804d604d40baf0cfa04d004cb04c904c704c50969096804bc04b7084804b20845096304af083e0cf60cf409600cf304a604a4083c095d083a08390b980b970cf1049d04980cef0ced095a09580834048a08330488048709550cea0ce80ce70ce60ce50830082e04780cdf082c08280cde0cdd094d094c0cdb046c04670465094a045e08250821045609440943044c044a0cd409410cd20cd1093f04450cd00442093d0817043b0b680b670b66042f042e042a042809370cca041f08120931092a09270925091e09120cc608b408b0) (by decide +kernel) (by decide +kernel))
def z259 : Cubes := q84xInput
theorem z259Ok : Cover pMidFive .small 512 z259 :=
  q84xDone.apply (z236Ok.routeTo (v:=q84xLeft) (code:=0x0f080f0610470f030eff0efd103f103e10340ef810310ef60ef40ef2102f0eef020c07b107b00a5e01e80a5b0a5a01e501e401e201e10e9d0e9c01e00a5601d80e9601d701ba01b40e870e85101a0e830e81019e019d0e7f0e7e0e7c0e7a018f0e78016e0e7501680166079307920c6b0790078f0c670c660a32015d0e560e54015c0a310157015601520150014e077807760e3b0e3a0e380e360a290e35014b0a240e22014a10120148014501420140013e0134013201300e1e0e1c011e0119011401100a150a14010901040e1a0e19010200fa00f90a0e0a0d0a0c0e1600f500f300f20e120e0f0e0d00ee00ed075b07560a09074807410c51073d0e060c4f0a070dfc0df90df70df50df300e80c4e00e70dee00e307330ded0deb0dea0de90de60de50de30de10de00dde0ddc00e20c4900e10a0500df0dd50dd30dd10dcf00de0a030725072400dd00dc00d800d600d50dcc0dcb00d100d000cd00ca00c900c400c300bf00bd0dc80dc700b300b200b109f907140c470c4600ab00aa00a409f509f409f209f00dc40dc20dc0009f0dbd009c009b0dba0db80db709ed0db5009a009900970db209eb0c3b0daf09ea09e80096009500940daa0da8009109e50da40da30da10d9f0d9d008c008b008809e30085088906fe06f60d9706ef06ea06e406e306dd06d906d506d106d00d940d9309df0d910d8f06c70c2f06c306c106b706b106aa06a806a406a0069e069a09db008209da0c2b0079007706950073007209d70c290070006e0691006a0d8b006600650d890d87006300620d8509d209d006890d830d810d800d7e0d7c0d7a06850d770d750d73006109ce0d700d6e0d6c0d6a0d68005c005b005a0d650c1e0d6209cc0d5f0056005400520d5c0c1b0d580d560d540d520051004f09ca0681067c0672067009c4066e066c066a066806660662065806560651064e064c087906490648064606450642063c06380636063406300c0d06280626062109c10610060f09be060d0042060a06090604060309bc05fe05fa05f90c0a05f60d4a0d4805f20d4705ef0d460d440d420d4109b709b60c070d3d0d3b003d003c0d390d3809b40d35003b0d3209b100380d2f09af0c000bfd0d2d0d2b09ae0d280d2609ad0bfa002f05e3002d05e009a809a7002905dd002305da09a409a3001f05d805d509a105d205d005cf0bf80bf605cc05ca05c805c605c505c205c105c005bf05be05b105ac05a0059e059c0598059605940864058e058a0584057a09960575056d056b056705660560055d055c05590be109900552098f0550054e098e054b054805450d12098c098a0bd40d10001b0d0e00160011001005390980097f000d0535000b000a097d0530052e0004052c052a0521051905170513085405110510097905090507050104f804f604f404f30974) (by decide +kernel) (by decide +kernel)) (z236Ok.routeTo (v:=q84xRight) (code:=0x0f090f070f050f040f000efe10400efb0efa0ef907b40ef70ef50ef30ef10ef0102a07b2089b01ea0a5d01e607a00a580c7901e30ea20e9e0a570c780e9b01d9079e0c76079a01b50e880e86101b0e840e82019f0a410e8010170e7d0e7b01900e790e770e7601690a3608970896089507910c6a078707860e5d015e0e570e550e530e5201580a2e0a2d0a2b014f077907770e3c07730e390e37077207710a250e240e230e210e200149014601430141013f076c013301310e1f0e1d0a1c011a0a1a0a170a16010d010a01050e1b01030a1300fb0a100a0f07650e180e1700f600f40e150e130e100e0e0a0b0e0c08900e0a075507490c52088e073e073a07390dfe0dfd0dfa0df80df60df40df20df10df00def00e40c4d072b0dec0c4c072a0de707280de40de207270ddf0ddd0ddb0dda0dd90dd800e00dd60dd40dd20dd00a040dce088d088c071d071c00d900d7071b0dcd00d20a0009ff00ce071a071900c5071600c000be0dc900b500b409fb09fa0dc607150c48071200ac09f709f60c45071109f309f10dc50dc30dc10dbf0dbe009d09ee0dbb0db90c3e0db60c3d09ec0db400980c3c070e0db10db00dae09e90dad09e70dac0dab0da909e60da70da5070d0da20da00d9e008d0d9c09e40d9b09e2088a06ff06f706f506f0088606e50c3206de06da06d606d209e006cf06ce06cd0d920d9006c808840883088206b806b206ab06a906a506a1069f069b008306990c2c0697007a00780696007406940c2a06930071006f0692006b068d006709d40d8a0d8800640d86068b09d309d1068a06880d8206870d7f0d7d0d7b06860d780d760d7409cf0d7206830d6f0d6d0d6b0d69005d0d670d660c1f0d640d630d610d600d5e00550d5d06820d5a0d590d570d550d530d5100500c180880067d067309c50c14066f066d066b066906670663065906570652064f064d087a0c1009c206470c0f0643063d08760637063506310875062906270622061b061109c009bf060e060c08730872060509bd060005ff05fb09bb09ba05f705f40d4905f305f105f005ee0d450d430c080d4005eb0d3f0d3e0d3c0c0609b50d3a05ea0d370d360d340d3309b209b00d3005e805e705e60d2e0d2c0d2a0d290d270d2505e5003005e405e205e109a905df002a05de05dc05db09a505d90020086f05d605d405d305d1099f0bf90bf7099e099d05c90d1e099c0bf0099b0d1d08690d1c05b205ad05a1059f059d05990597059508650998058b0585086105790576056e056c05680995085f085e0be50be30be205540d160bde0551054f054d054c0d14098d0542054105400d110bd30d0f09890bd20012053b053a09810537000e0536000c097e05320531052f0005052d0d060522051a05180514085505120bcd050b050a0508050204f904f704f509760975) (by decide +kernel) (by decide +kernel))
def z260 : Cubes := (q85xInput.drop 0)
theorem z260Ok : Cover pMidFive .small 68 z260 :=
  (q85xDone.slice (offset:=0) (m:=68) (by decide +kernel)).apply (z236Ok.routeTo (v:=(q85xLeft.drop 0)) (code:=0x03f903f70b550b540b5203e903d90b480b450b3e0b3c03bf10050b2a0807039f0b180b1610b410b210af0cbd03970cbc10ad0384037c0370036d10a007f7109c0af30af0033e032f0329032703230fac107d02fe07e60acb07e002ea02dd0abc0abb0aae07db0ca20aa10ca107d607cd07c60a97028607c10277025c0251024f02490a86024507bd) (by decide +kernel) (by decide +kernel)) (z236Ok.routeTo (v:=(q85xRight.drop 0)) (code:=0x03fa03f803f603f503eb03ea03da03d303cc03c80b3d0b3503af03ae080808040b190b1710b510b310b00398080007ff07fd0cb7037d03710aff10a107f807f5109607f4033f0ae7032a0328032408fa0adc02ff07e702f107e102eb0abf02d002cf1061029608a00295089f07d707ce07c707c40a9507c20a900a8a02520a87024a024802460242) (by decide +kernel) (by decide +kernel))
def z261 : Cubes := (q93xInput.drop 478)
theorem z261Ok : Cover pMidFive .small 34 z261 :=
  (q93xDone.slice (offset:=478) (m:=34) (by decide +kernel)).apply (z236Ok.routeTo (v:=(q93xLeft.drop 478)) (code:=0x045c045b0b750b740b73044f0b710ccf093c0cce0b6c04350434042d0ccc0b5f04220934041e041d041c040b10100cc9091409130404040304020401091b08be08bd08b9) (by decide +kernel) (by decide +kernel)) (z236Ok.routeTo (v:=(q93xRight.drop 478)) (code:=0x094809470820081f081e0942081c081b081a081908180b650b620938081508140b5d081309330b5c092f092c0405081109280923092209210920091f080e091a09190b56) (by decide +kernel) (by decide +kernel))
def z262 : Cubes := (q94xInput.drop 0)
theorem z262Ok : Cover pMidFive .small 394 z262 :=
  (q94xDone.slice (offset:=0) (m:=394) (by decide +kernel)).apply (z236Ok.routeTo (v:=(q94xLeft.drop 0)) (code:=0x03f003ee03e603e5100e0b4d0b4c03e20b4b03de03dc03d803d60b430b410b4003c910c30b3a03c703c60b3803c203c003bd03bc03bb03b510bd10bc0b2d0b2c03b10cc30b2703ad03aa03a80b1b03a203a0039e039d039c10b810b70b1003990b0e0b0d0b0b039503930391038303810380037b037903780b0103740361035f0afd10a810a510a3109e0afa0af803560354109a109810970af4034f0aef0aee034903480345034303410340033a0332108d108b031710820ae40ae008f708f508ef0301107c107b107a107810770ad70ad603000ad4107402fb02f90ad002f802f60acc02f002ee02ed02e90ac602e50ac102e202e002db02d902d50f740abd02cd02cb02c90ab7106f106d0ab50ab40ab302c002bf1064106202be02b802af02ad10540aa802aa02a902a5029d029b0aa408e20aa202970aa0029402920a9d02900a9b028d0a9802890287028302810a9302780a8f026e026c0c8f0f1102530241023b023a022a022902220221021b021a103002170216020e020d020b02020a6e0a6d0a6c08cd08cc08cb08ca0a6a0a690a680a6708c508c40c840c830ee30c820a650a640a6301f30a540e9701d101c701c601c501c401c201bf01bd01b801b601b201b001ac01ab0a4601a901a701a501a401a3101901a0019c1016019b0197019601930191018e018d018a0188018601770171016f016b01600a330c650e630e620a30015a0a2a0c600a2801440a22013c013a01370135012e012c0a21012201200a1e0a1d011d0117010f010e010b01010e140e110c560e0b07530c4a00c800c700ae00ad0c430c3f0db30c390c370d9a0d960d8d06c606c20d8c0c240c220c200c1c0c190d50067606710d4f0d4e0d4c065406530650060809b80c010d310bfe0bfc003300320d2209a00d210d200d1f05c70bf3099a0d1b058d0d1a0587058605830d1805650561055b05560555055305440bd8098b001a00190d080d070bd00d050d040d0304e104e00bbf0bbe0bb604d30cfb096a0bae04ba0cf90ba70966096509640ba50ba4096204ad04aa04a904a80b93049b0b900b8f0484047f0b8a047e047d047c047904770b7d0b7c0949) (by decide +kernel) (by decide +kernel)) (z236Ok.routeTo (v:=(q94xRight.drop 0)) (code:=0x03f103ef0b510b500b4f0b4e03e403e303e00b4a03dd0b4903d70b440b4210c40b3f0b3b10c210c10b3910c00b3703c10b320b310b3003b6080a0b2f0b2e10bb0b2b0b290b280b260b2503a910b90b1a03a10b140b130b1208030b1110b60b0f10ae07fe0b0c0b0a03940b070b0603820b050b04037a0b0303750b000afe036008ff08fd10a610a407f6109d0af90af70355109b10990af60af50af107f307f20aed0aec0aeb0aea03420ae90ae80333108e108c0ae51083108108f80adf0ade0add030207ef0adb0ada0ad90ad807eb10760ad502fd0ad30ad102fa07e50acf0acd07e40aca02ef0ac90ac807de0ac302e30ac002e10abe02da02d608a702d20ab902cc0ab808ec1070106e08ea106710660ab10ab0106510630aaf0aac0aab02ae10550aa90aa710530aa60aa5029c08e50aa308de029807d80a9f029302910a9c07d20a9907c50a9602880a940282027f0a9107bf0a8d026d07be0256025407bc023c0a830a7c0a7b0a77103a021c0a7407b30a730a72020f0a700c8502030a6f102909100a6b090f090e090d090c090b0908090609050904089a089907ae089801f507a907a60a620a550c770a4e01c8079d079c0a4d01c301c001be01b901b707990a4801ad0a4701aa079801a801a60a450a4407970a43079607950a4001980a3f0194019207940a3d018b018901870a3c017201700a390a350a34078507840783077f0a2f089408930770076f013d076d013b01380136012f012d076a0a200769011f07680a1b011807670766010c0a12076400f10c57089107540c4b09fe071809f807130c440c40070f0c3a0c38088b0887088509dc0c2e068e0c250c230c210c1d0c1a087f09c809c6087d087c087b09c30c120c110c0b09b90c0205e90bff08700d240bfb086e086d086c086b0bf50bf4086a086808670bea08630d190be9099708620be609930be409910be00bdf0bda0bd9085d09880987085c085b085a085808520bc70bc10bc008510850084e096b084d084c084b09670baa08460844084308410840083f083d09610b9d095f0b9c08380cf0083608350b8b095208310b890b880ce40b87094f082a08290823) (by decide +kernel) (by decide +kernel))
def z263 : Cubes := (q101xInput.drop 285)
theorem z263Ok : Cover pMidFive .small 105 z263 :=
  (q101xDone.slice (offset:=285) (m:=105) (by decide +kernel)).apply (z236Ok.routeTo (v:=(q101xLeft.drop 285)) (code:=0x03e103df03db100a03c303be1007100603b403b003ac03ab080608050cc00ff90b1d0b1c03a30ff8039b039a0ff20ff10cbf0cbe0fef0fee0fe903960b090fe8037703660363036208fc0fd40fd3034c03470346034403380326031f031d08ed0fa702f302ec02ca02c308eb02bb02b502b002ac0aaa08e908e802a802a2024d0a8508d60a84023d0a8208d508d40a8102330a8008d308d20227021202040eee090a0eed09090eec0eeb0eea01f201d501c908ce019501850184017301510111010600ff00a500530037050004160cc703fd) (by decide +kernel) (by decide +kernel)) (z236Ok.routeTo (v:=(q101xRight.drop 285)) (code:=0x0b5303ed03ec100d03d103d0100c100b0b4603cf03ce03cd080909010b24100210010cc10b230b2203a7090010000fff0b210b200ffe0ffd0ffc03a60ffb0ffa03a50b1f03a40b1e08fe0fd90fd80afc035c035b035a0359035803570afb08fb0fad030803070306030508f908f608f40304030308f308f208f108f008ee029a08e708e608e408e308e108e008df08dd08dc08db08da08d908d8029908d7091108a608a508a408a308a208a101fc01fb01fa08d101f908d008cf01f8016401630162016100e900840043052b0918091708c0) (by decide +kernel) (by decide +kernel))
def z264 : Cubes := z237.append 156 z238
theorem z264Ok : Cover pMidFive .small 412 z264 :=
  z237Ok.append z238Ok
def z265 : Cubes := z239.append 245 z240
theorem z265Ok : Cover pMidFive .small 487 z265 :=
  z239Ok.append z240Ok
def z266 : Cubes := z241.append 256 z242
theorem z266Ok : Cover pMidFive .small 512 z266 :=
  z241Ok.append z242Ok
def z267 : Cubes := z243.append 256 z244
theorem z267Ok : Cover pMidFive .small 512 z267 :=
  z243Ok.append z244Ok
def z268 : Cubes := z245.append 55 z246
theorem z268Ok : Cover pMidFive .small 147 z268 :=
  z245Ok.append z246Ok
def z269 : Cubes := z247.append 57 z248
theorem z269Ok : Cover pMidFive .small 85 z269 :=
  z247Ok.append z248Ok
def z270 : Cubes := z249.append 14 z250
theorem z270Ok : Cover pMidFive .small 24 z270 :=
  z249Ok.append z250Ok
def z271 : Cubes := z251.append 3 z252
theorem z271Ok : Cover pMidFive .small 6 z271 :=
  z251Ok.append z252Ok
def z272 : Cubes := z253.append 2 z254
theorem z272Ok : Cover pMidFive .small 4 z272 :=
  z253Ok.append z254Ok
def z273 : Cubes := z255.append 14 z256
theorem z273Ok : Cover pMidFive .small 526 z273 :=
  z255Ok.append z256Ok
def z274 : Cubes := z257.append 385 z258
theorem z274Ok : Cover pMidFive .small 508 z274 :=
  z257Ok.append z258Ok
def z275 : Cubes := z259.append 512 z260
theorem z275Ok : Cover pMidFive .small 580 z275 :=
  z259Ok.append z260Ok
def z276 : Cubes := z261.append 34 z262
theorem z276Ok : Cover pMidFive .small 428 z276 :=
  z261Ok.append z262Ok
def z277 : Cubes := z264.append 412 z265
theorem z277Ok : Cover pMidFive .small 899 z277 :=
  z264Ok.append z265Ok
def z278 : Cubes := z266.append 512 z267
theorem z278Ok : Cover pMidFive .small 1024 z278 :=
  z266Ok.append z267Ok
def z279 : Cubes := z268.append 147 z269
theorem z279Ok : Cover pMidFive .small 232 z279 :=
  z268Ok.append z269Ok
def z280 : Cubes := z270.append 24 z271
theorem z280Ok : Cover pMidFive .small 30 z280 :=
  z270Ok.append z271Ok
def z281 : Cubes := z272.append 4 z273
theorem z281Ok : Cover pMidFive .small 530 z281 :=
  z272Ok.append z273Ok
def z282 : Cubes := z274.append 508 z275
theorem z282Ok : Cover pMidFive .small 1088 z282 :=
  z274Ok.append z275Ok
def z283 : Cubes := z276.append 428 z263
theorem z283Ok : Cover pMidFive .small 533 z283 :=
  z276Ok.append z263Ok
def z284 : Cubes := z277.append 899 z278
theorem z284Ok : Cover pMidFive .small 1923 z284 :=
  z277Ok.append z278Ok
def z285 : Cubes := z279.append 232 z280
theorem z285Ok : Cover pMidFive .small 262 z285 :=
  z279Ok.append z280Ok
def z286 : Cubes := z281.append 530 z282
theorem z286Ok : Cover pMidFive .small 1618 z286 :=
  z281Ok.append z282Ok
def z287 : Cubes := z284.append 1923 z285
theorem z287Ok : Cover pMidFive .small 2185 z287 :=
  z284Ok.append z285Ok
def z288 : Cubes := z286.append 1618 z283
theorem z288Ok : Cover pMidFive .small 2151 z288 :=
  z286Ok.append z283Ok
def z289 : Cubes := z287.append 2185 z288
theorem z289Ok : Cover pMidFive .small 4336 z289 :=
  z287Ok.append z288Ok
def z290 : Cubes := (q20xInput.drop 245)
theorem z290Ok : Cover pMidFive .small 11 z290 :=
  (q20xDone.slice (a:=245) (m:=11) (by decide +kernel)).cover
def z291 : Cubes := q21xInput
theorem z291Ok : Cover pMidFive .small 256 z291 :=
  q21xDone.cover
def z292 : Cubes := q22xInput
theorem z292Ok : Cover pMidFive .small 256 z292 :=
  q22xDone.cover
def z293 : Cubes := (q23xInput.drop 0)
theorem z293Ok : Cover pMidFive .small 191 z293 :=
  (q23xDone.slice (a:=0) (m:=191) (by decide +kernel)).cover
def z294 : Cubes := (q47xInput.drop 55)
theorem z294Ok : Cover pMidFive .small 201 z294 :=
  (q47xDone.slice (a:=55) (m:=201) (by decide +kernel)).cover
def z295 : Cubes := q48xInput
theorem z295Ok : Cover pMidFive .small 256 z295 :=
  q48xDone.cover
def z296 : Cubes := q49xInput
theorem z296Ok : Cover pMidFive .small 256 z296 :=
  q49xDone.cover
def z297 : Cubes := (q50xInput.drop 0)
theorem z297Ok : Cover pMidFive .small 22 z297 :=
  (q50xDone.slice (a:=0) (m:=22) (by decide +kernel)).cover
def z298 : Cubes := (q56xInput.drop 57)
theorem z298Ok : Cover pMidFive .small 135 z298 :=
  (q56xDone.slice (a:=57) (m:=135) (by decide +kernel)).cover
def z299 : Cubes := (q59xInput.drop 136)
theorem z299Ok : Cover pMidFive .small 69 z299 :=
  (q59xDone.slice (a:=136) (m:=69) (by decide +kernel)).cover
def z300 : Cubes := (q63xInput.drop 89)
theorem z300Ok : Cover pMidFive .small 11 z300 :=
  (q63xDone.slice (a:=89) (m:=11) (by decide +kernel)).cover
def z301 : Cubes := (q64xInput.drop 15)
theorem z301Ok : Cover pMidFive .small 10 z301 :=
  (q64xDone.slice (a:=15) (m:=10) (by decide +kernel)).cover
def z302 : Cubes := (q67xInput.drop 3)
theorem z302Ok : Cover pMidFive .small 3 z302 :=
  (q67xDone.slice (a:=3) (m:=3) (by decide +kernel)).cover
def z303 : Cubes := (q69xInput.drop 4)
theorem z303Ok : Cover pMidFive .small 1 z303 :=
  (q69xDone.slice (a:=4) (m:=1) (by decide +kernel)).cover
def z304 : Cubes := (q74xInput.drop 385)
theorem z304Ok : Cover pMidFive .small 127 z304 :=
  (q74xDone.slice (offset:=385) (m:=127) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q74xLeft.drop 385)) (code:=0x08f00c7d033d0c7a08e90c730f110c710c6d0c6c0330032b0c680c6408df0c5f0c5e03230321031f031d031b031903130f0907d207d10c5a0f0708d40c550c540c52030f030d0c5103050efe07c90c4a0c480c47030208c803000c4602fd08c502f80c4302f502f302f002ef02ed0c410ef907c202eb02e502e30c3d0c3b0c3a0c380c3708b402d507c00ef20c3007bf0c2f02cf0c2d08af0ef002cc08ae02c90c2b08ab02c402be02bc02b802b302af088502ad02ab02aa02a9087f087e087d087b087902a508a0089f089e0ee7029f029d029b0299029702950ee40c220c210ee3088808600886085d085b0859085708550edd0edc089407ba0883084f) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q74xRight.drop 385)) (code:=0x0340036a03690c7b03370f160f12035a035903320331032c03260c650c630c600325032403220320031e031c031a03140f0b0f080c5c0c5b0c5703120c5603110c530310030e0f0503060eff0c4b03040c49030308c9030108c702ff02fe02fc02f902f702f602f402f108c302ee0c420efa0ef808bc02e602e40c3e02de02dd0c3902dc02d802d60c350ef30c3202d202da02d90c2e0ef102ce02cd02cb02ca0c2c0eed02c502bf02bd02b902b402b0108908a202ac08820881088002a802a7087c087a08a102a402a302a202a102a0029e029c029a02980296029402930292029108950887085f085e085c085a085808560854085308520c1f1087088d) (by decide +kernel) (by decide +kernel))
def z305 : Cubes := q75xInput
theorem z305Ok : Cover pMidFive .small 512 z305 :=
  q75xDone.apply (z289Ok.routeTo (v:=q75xLeft) (code:=0x00c900c500c300c105f105ef05ed00bf05eb05e905e705e605e405e205e000b900b700b500b30f770f7605df0f740f730f720a1c0f7100b00a1b0e3600ae00ad0e3500aa00a805de05dd0e330e320a170e3100a50e2f0f6d108e00a20e2d00a00e2c009e0e2a0e280e27009b0e250e220e200a0d05d90a0a05d705d50e1e05cb05c905c705c605b90e1c05b605aa05a8059d059b059509f90590058e0586058405820580057e057d057c0e150e130e110e0f0e0d0e0c057705710e08056f056e0e050e03056b0e020e000dfe0dfc0dfb0df90df70df5056505630561055f055d055c055a0556055405520550054e054c054a0548054605440542053e053c053a053805320530052e052c052a052809e805230090008e0522052105200def008a051f0dec0dea0de900880086051d051b0519051800830516051505140f6505130de500800de4007e0512007b007700750073007109dd0de10ddf0ddd09db05110f630dda0dd8006c09d9006a108d0dd609d809d70dd30dd10dd00dce00640dcc0f610dc90dc70dc50dc40dc20dc00dbe0f5f005f0dbb09d3005c0db90db70db50db30db20db009d00dae09cf00560dad050c0dac050608150f5c04fd04fb09c004f904f304f104ed09b604ea04e604e50d9d0d9b04e004de04dc04da04d804d704d504cf04cd04cb04c304c104bf04bd09b004ac04aa04a8049e049804960053049104900d8d048e048d004e004c0d8b0d89048c0d860d840d82004809a100450d7f0d7d0d7b0d7904890d7604880d720d700d6f04870f560d6b0d690d680d660d640d620d6009970d5e0d5c0f540d5a00390d590037099600310d4f098d048309890d4d0f4e0d4a0d49098408030470046e046c046b046a046904680464046204600980097f0458044e0d380d350449044704450d3409780442043f043a0d3104330971042e042c0d2f042b0d2c04260425042404230d2b0422002e096e0421002c0d2a096a0d2104180417041604150d200d1f04130d1c0d1b0d1a0d190d180d160d140d130d120d110d0f0d0d0d0b0026040f040e0d07040d0d050d030d010f4200200cfe0cfd040c0cfa0cf80cf7001d095a001b040b0cf4040a04090cf20cf107fb0f4109540ce90ce80ce707f90f3e0406040003fe03fa03f903f6094d03f303f103ef03eb0cdd094603e503e009420cda09400cd6093a07f40cd2092f07ef0cca03be03bb092b0cc20cc00cbf092703b303af03ad0cbd03aa03a70cbb092409230cb90cb70f2807ee07ed000e0f250cb403a103a00cb10cb0000a039e039c0cac0916039b039a0ca803990397039603940393090f0ca6038d038407e8090a037b037903770ca203660c970c9607e30f230c8d0f2007e00c8c0c880c860c850c840c830f190357035503530352034c0862034b034a0349034503430341) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=q75xRight) (code:=0x00ff00c600c400c205f205f005ee00c005ec05ea05e800be05e505e300bb00ba00b800b600b40e640f8a0f750e3a0e390e3800f60e3700b100af0e6300f500f4109000ab00a90f700f6f0e340f6e00a7108f00a60e300e2e00a400a30a1400a10e6200ee0e2b0e29009c00ed0e260f6a0e21009605da05d80a090e1f05cd05cc05ca05c80e1d05ba05b805b705ab05a9059e059c059605920591058f0587058505830581057f0e180e170e160e140e120e100e0e009405780e0a0e0905700e070e060e04056c0f670e010dff0dfd00930dfa0df80df60566056405620560055e0df4055b0557055505530551054f054d054b0549054705450543053f053d053b053905330531052f052d052b0529052505240091008f008d0df20df10df0008b0dee0ded0deb09e400890087051e051c051a008509e300820de80de70f6609e20de6008109e1007f007d007c007800760074007200700de20de00dde006e0ddc0f640ddb0dd9006d09da006b00690dd7006800670dd40dd20f620dcf00650dcd0dcb0dca0dc80dc600610dc30dc10dbf0dbd00600dbc005e005d0dba0db80db60db40f5e0db100590daf0058005700550f5d05080507050204ff04fe04fc04fa09be04f404f204ee04ec04eb04e70d9f0d9e0d9c04e104df04dd04db04d90d9804d604d004ce04cc0f5904c204c004be04ba04ad04ab04a9049f04990497005404920d8f0d8e048f004f09a4004d0d8c0d8a0d880d870d850d830049004700460f580d7e0d7c0d7a0d780d770d740d730d710f570d6e0d6d0d6c0d6a0f550d670d650d630d61003c0d5f0d5d0d5b003b003a108c0038003500320500098e0f5b09b404e30f4f0d9a0f5a047604750471046f04ca04c904c804c704c6046504630461045f045e045904a2044d097a044a044804460444097904430440043b0435043409720494042d09a80493042804270044048b0d810d8009a000430042096d002d0420041c04190d7504850d5804840d570d560d1e0d1d0d550d540d530d520d170d150f530d5100360d100d0e0d0c002704100f460d080d060f450d040d020f4300210d5009930cfc0cfb0cf9095b0030001c002f0cf60cf5001800170cf309570cf009550ceb0cea040809530f3f0ce60441040103ff03fb094f094e03f503f403f203f003ec094703e703e6094503d903d60cd703d003cd0f3303cb03c60ccb092d03bf03bc03b80cc30cc1092803b503b403b003ae0f2b03ab0cbc0f2a092500130cba0cb80f2903a60cb6000f0f260cb503a20cb30cb2000c000b0caf00090cad00050cab0caa0ca90002091209110395091003910390038e03850383037e037c037a0378037403670c9803650c930c9203610f210f1f0f1e0c890c8708f5035d035c0c800358035603540c7e034d086b090c03760375034603440342) (by decide +kernel) (by decide +kernel))
def z306 : Cubes := (q76xInput.drop 0)
theorem z306Ok : Cover pMidFive .small 385 z306 :=
  (q76xDone.slice (offset:=0) (m:=385) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q76xLeft.drop 0)) (code:=0x0ed90ed7108502860ed5027c0ed2026b02670ecd02620260025807b502520ec4024d0240023c0ec110cf0231022c022a022702230221021e021907ab07a807a6079907970bdc02120bda02100795079310c710c40eb510c310c201f801f501f201eb07910790078f078e078b07890787078507820780077e077a0778077601e30772076f076d076a0768076410bd0ead01dc01d601d301d101cf01cb01c80eaa10bc10bb01be01bc01b601b301b201ae10b6075e0ff201aa01a501a2075b019a075a0758075607520750074e074c074607440ea4073c073a0738073407320730072e072c07290727072507230720071d0195071807150714070f070e018d01870180017e070b0aff0e9c10b001720e990e98016e0708070607050e950e930fd501690702070006fc06fa06f80e9106f506f30fd20e8f0fd00160015e0e8d0fce06ee0e8a0fcd0e87015b0fcb10a20fc90fc80acb01530150014b0fc701480146014201400869109e109c08670866083706e706e506e306e106df06dd06db083406d806d606d406d206d006ce06cc06ca06c8013906c306c106bf06bd06ba06b806b606b406b106ae10990a9c06a406a10a9b0e800e7e0e7d069d0e7a0e7801330e7710980a830a7d012a06990697069506940fad0691068f068d068b068a0faa0fa806890fa6068206800e71067e067c0e700fa201230fa00f9e0f9c0f9b0e6e0e6c067a0e6a0f980e68011f0f95011d10950f8e109301170112010f010c01090107010500fd0a6c0f8c0e6500fa00f80a6900f200ef067506720670066f066b0667066606640662065c065a065906580657065506530651064e064d064b064906450643063f063e06380636063506340e5b06330f850e5a0e590e570e5500ea0e530e5200e70e510e5000e40827062b062906270621061f061d061c061b061906170e4c0e4a0614061306120e470e450e430e4206110610060f060e060d060b06090607060500e106040603060105ff0e410f7f0e4005fb0e3e05f90f7e05f705f60f7c0f7b00dd0e3d0e3b0f780a2500da00d905f400d500d305f300d000cc00cb) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q76xRight.drop 0)) (code:=0x0eda0ed8108602870ed6027d0ed3026c02780ece02630261025910e30ecb0ec5024e0241023d023802350232022d022b022802240222021f021a07ac07a907a7079a07980bdd0bdb10c802110eb90794020e02090eb601ff01fc01f901f601f301ec079f079e079d079c078c078a0788079b078307810796079207790eb0020607730770076e076b0769076501e10eb401dd01d701fb01d201d001cc01c90eab01c701c401bf01bd01ee01b401ed01af01ad075f0ff301ab01a601a3019c019b07710759075707530751074f074d07470745073f073d073b0739073507330731072f072d072a0728072607240721071e01960b3307160ea207100e9f018e01880181017f01780b000176017501730e9a0170016f070907070fd60e960e9410ac016a0703070106fd06fb06f90e9206f606f40fd30e900fd10161015f0e8e0fcf0e8c0e8b0e890e88015c0fcc01570fca0e86015501540151014c10a10149014701430141086a109f109d08680ac306eb06e806e606e406e206e006de06dc06da06d906d706d506d306d106cf06cd06cb06c9013a06c406c206c006be06bb06b906b706b506b206af0138013606a506a20e830e810e7f01350e7c0e7b0e79013401320130012f012c012b069a0698069610960fae06920690068e068c0fac0fab0fa90e740fa706830fa50e72067f067d0fa40fa301240fa10f9f0f9d0e6f0f9a0e6d0f990e6b0e690f9701200f96011e011c0f8f1094011801130110010d010a0108010600fe00fc10920f8b00fb00f900f700f300f00e84067306c706c6066c06680e5e06650663065d065b06aa06a906a806560654065206a706a6064c064a06460644069c069b063906370e5c0fb00e760f870f860e7501310e580e5601290e5410970128109100e600e5062f062c062a062806220620061e0e4f0e4e061a06180e4d0e4b06150e490e480a2b0e460e4400e306880687068606850684060c060a060806060e7306790678060206000f940f930e6705fc0e3f0f920e6605f80f7d0f910f90011b0f7a0e3c0f7900dc0104010300d80102010100d200d100cd0100) (by decide +kernel) (by decide +kernel))
def z307 : Cubes := (q85xInput.drop 68)
theorem z307Ok : Cover pMidFive .small 444 z307 :=
  (q85xDone.slice (offset:=68) (m:=444) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q85xLeft.drop 68)) (code:=0x0ffc0ffa01b101b00ff60ff40b540fef01980b510b4f07480b4d0b4c0b4a0b480fe807410740073e07370b450b430b420fe60fe50b3f0b3d0b3c0b3b0ea30b3a0b380b360b3507190b340b300b2d0b2b0b290fe1019401930fdf0b270b260b240b220b210b200b1e0b1c0b1a0fdd0b130b110b0e0b0c0fdb01890b090b080b070b0601830182017c0b03017a0b020fd80afc01770afa0af801740171016d0aea0ae9013f0fc50fc40fc20fc00abe0e8506ea06e90abc06c5013d013b0abb0ab80ab60ab40fb50aaf0aae0aac0fb40aaa0aa80fb30aa50fb201370aa10a9f0a9d06ab06a30a9a0a980a910a8f0a8d0a8b0a890a880a860a840a810a7f0a720a710a6d00f10e61066d065e0a66064f0a600a5e0a5d0a590a570640063a0f880a510a4f0a4e0a4c0a4a0a440a410a3f0a3c0a38062506230a340a330a310a300a2e0a2c0a2900e2009f009d00990e2400980e230a0f009705db08230f6905d005ce0f6805c305c105bf08200a0209fe05b205b005ae05ac05a705a505a305a1059f059705940593058c058a058809f709f509f4009509f009ed09ec056909eb0567055805400536053409de006f0dd50066006209d409cd050909c409c30da8081304f809bd09bc0da40da309b504d104c40d9704b604b204b009ae09ad04a30d91099d0040099b003d0d4e0480047e047c0d460d4504770d440d430f4b0f4a0d4004740d3e0d3a0466045c045a097e045404520450043d043c0977043709740973042f096b0d24002b0966002a00240023001500140cee0cec0f400f3c095209500f3a0404040203fc03f703ed094a094903e303e1094303dc03da094103d30cd4093b0f350f34093809370cd0093409330cce0ccd03c403c20f2e0f2d0929092600100f2703a3000d091809170007086d091303980392090e090d038b0389090b0386038109070906036f036c09050c9c090307e509000c9b0c990f2208fc08f708f60c810f1c0f1a0350034e034707de033e033a08ec08eb0f180c760c7408e70f140f130f100f0f0c6f0f0c032d032908e208e00c660f0a0c6108dc031808db031508d608d5030b07ce0f0208d3030708d108cf0f0008cc0c4c08ca08c607c608c108c00efb0c4007c302e902e708bb02df08ba0ef70c3c08b60ef408b202d308b108b002c702c60eee0c2702ba02b60eec0c260c240ee808a4088902ae0861089c0c2308980ee10edf08970ede108808500edb0892088e) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q85xRight.drop 68)) (code:=0x0ffd0ffb0b6010b70ff70ff50b550ff00199074a0b5007490b4e0fea0b4b0b490fe90ea5083c0b47083b07220b440fe70b410b40071f0b3e0197083a071c071b0b390b370fe4071a08390b310fe30b2c0b2a0fe20ea00b280fe0071207110b250b23070d0fde0b1f0b1d0b1b0b170b140b120fdc0b0d0b0b0fda0b0a0186018501840b050b04017d017b070c01790afe0afd0fd70afb0af90af60af50af406f206f10ac70fc610a00fc30fc10abf06ec083608350abd0832013e013c06bc0ab90ab70ab50ab10ab006b00aad06ad0aab0aa90aa70aa60aa40aa30aa20aa00a9e06ac082e06a00a990a920a900a8e0a8c0a8a0fb10a870a850a820a80067701160f8d0a68082d066e065f0a6706500a610a5f0f890a5a0a58082a063b0a530a520a5006320a4d0a4b0a450f840a400a3d0a39062606240a3506160a320f800a2f0a2d0a2a0a280a130a12009a0f6c0f6b0a110a100a0e0a0b0824082205d105cf05c505c405c205c0082105bb05b505b305b105af05ad081e05a605a405a20e1a0598081c0e19058d058b058909f809f6057b09f305750572056d056a0568081b05590df30537053509df09dc051009d60063050f050b050a09c5050309c108140da704f704f609b909b804e404d204c5080f04b704b304b104af04ae04a409a9099e00410486099809900481047f047d0d470987098509820f4d0f4c0d420d4109810d3f046d0467045d045b0456045504530451043e07ff04390438097504310430041f09690967041409640960095f001609560cef0ced07fa0f3d0f3b0ce30ce00405040303fd03f807f70f3903ea03e403e203de03dd03db03d503d4093c0f370f360cd3093903cc0936093503c90ccf093003c503c30f2f0cc6092a03ac001103a503a40919039f039d0008000107ec0f2407ea07e9038f038c038a038803870382090803710370036d036b0904108a07e6090108fe0c9a0c910c9008f80f1d0c8208f40f1b0351034f034807df033f033b08ed03380c7708ea0c750f170f1508e60c7008e508e40f0d032e032a03270c6707d70c6208de08dd07d5031703160c590c58030c07cf0f030309030808d208d008ce0c4d07ca08cb07c807c708c20efd0efc07c507c402ea02e802e102e007c108b908b80ef60ef50c3102d402d102d002c808ad07be0c2802bb02b708aa08a80c2502b108a5088a08a302a6089d089a08990ee20ee00c200896088408510c1e0893088f) (by decide +kernel) (by decide +kernel))
def z308 : Cubes := (q86xInput.drop 0)
theorem z308Ok : Cover pMidFive .small 182 z308 :=
  (q86xDone.slice (offset:=0) (m:=182) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q86xLeft.drop 0)) (code:=0x02880c1810831081107f107e0280107c107a027902710c160c1510781076107410721071026d106f0c11106d0c100269026607b8106a106910e8106602650c0910e5025e025c10610ecc10df1060105e0c07105d105b025010da105910d810570c05105607b210d40c001054105210d01051024a024802460bfb024402420bfa0bf9023b0bf70bf6104f104e0bf2104c104b104a0bee0beb0230022f022e0be80225021c1047021407af104307a407a110ca10410bdf103e103c103a0bd910370bd710360bd21035020d10c5103210310bcc0bca0bc80bc702040bc60201020001fd102d102a01e808490786102310bf1020077d077c0baf0bae0bad0bab101d0ba9101c0ba70ba50ba10b9f0b9d10190b9b0b9a101701e601e5101601e2077407660b920b910b8e0b8c0b8a101310120b8801e00b860b850b830b82100f01de100d01d901d801d501d4100b0b7b0b7a01cd01ca0b790b7610050b7410040b7101c601c501c201c010010ffe) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q86xRight.drop 0)) (code:=0x0c19028110841082108010ef10ee107d107b0c17027207b90270107910771075107310ec10eb10700c12106e106c0c0d106b084e0c0c10e91068106710e610641063025f025d106207b610e010dc105f0c080c06105c10db07b4105a10d9105807b310d50ec310550c0110d3105310d10bfd024b02490247084d02450243023f023e0bf8023a023910500bf50bf3104d0bf10bf00bef10490bea0ebe0be90229022610cd1048021507b010440ebc07a2104210c91040103f103d103b1038020f0bd80bd60bd30bd110c6103410330bce0bcd0bcb10300205102f020302020bc301fe102e102b084b084a0bb210241022102108470bb0077b101f07770bac101e0baa0ba8101b0ba60ba20ba00b9e101a0b9c10180b990b980b970b9610be077507670b93101507620b8d0b8b10140b8908460eae0b871011101001df0b810845100e100c0b7e0eac0b7d0b7c100a100901ce100810070b7710060b750b730b720b700b6f01c301c110020fff) (by decide +kernel) (by decide +kernel))
def z309 : Cubes := (q94xInput.drop 394)
theorem z309Ok : Cover pMidFive .small 118 z309 :=
  (q94xDone.slice (offset:=394) (m:=118) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q94xLeft.drop 394)) (code:=0x0022001f001e001a0019040709510ce10cdf03ee094b03e903e803df03d803d703d203d1093e093d03cf03ce03ca0932093103c803c7092e0f3103c103c003bd03ba03b903b703b603b203b103a800120920091e091c091a0006000400030ca70380037f037d090903730372036e0c9d0902036808fd03640363036208fb08fa0360035f035e035b0000086c086308ef033c08ee03390c7808e80336033503340333032f03280c6908e10c5d08d908d808d70f06030a0c500f010c4f0c4e02fb02fa02f208be02ec02e208b70c3402db02d70eef02c302c202c002b50eea02b208a6089b0ee60ee50c1d0c1c) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q94xRight.drop 394)) (code:=0x095e095d095c095909580ce50ce40ce207f8094c07f60cde094809440cdc0cdb0cd90cd8093f07f50cd50f380cd107f307f20ccc0f3207f107f00cc90f30092c0cc80cc70cc50cc40cbe0f2c03a909220921091f091d091b0cae0915091407eb0ca50ca40ca307e70ca10ca00c9f0c9e07e408ff0c950c940c8f0c8e07e207e10c8b0c8a08f90c7f08f308f208f107dd0c7c07dc0c7907db07da0c720c6e08e30f0e0c6b0c6a07d907d807d608da07d407d307d00f0407cd07cc07cb08cd0c450c4408c408bf08bd0c3f0c3608b50c3308b308ac0c2a0c2902c108a90eeb0ee908a707bd07bc07bb08910890) (by decide +kernel) (by decide +kernel))
def z310 : Cubes := (q95xInput.drop 0)
theorem z310Ok : Cover pMidFive .small 359 z310 :=
  (q95xDone.slice (offset:=0) (m:=359) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q95xLeft.drop 0)) (code:=0x028f028d028a02890284027e027b0ed0026e0ecf026a0c0e0c0b0c0a0264025a10e110dd0ec910d60ec70ec60c020ec2024f0bfe024c023702360bec023302200be610cc021b021707ad0be210cb0ebd0be00ebb0bde10390bd40bcf020b020a02070bc50bc40bc20bc001fa0bbd0bbb01f701f40bb701f001ef102510c00eb20bb101e70ba301e40b940b8f0eaf0b8401db01da0b7801ba0b6c10ba0b690b670b6601b80b6401b701b50b6110b510b40b5d0b5c0b5a0b5801ac0b5601a801a701a00feb0ea80ea707540ea607420b460b320b2e0ea101900b180e9e018c018b018a0b010fd90af7070a10af10ae0af10aee016c016b06fe10ab10aa10a910a70ae710a510a40ae40ae2016801660adf0ade01650adb0ad9016401620ad50ad3015d015901580acf01560acc0152014f014d014a014406ed0ac50ac40ac2109b109a0ac10ac0086508640fb90fb80fb70fb60aba0ab20a960a950a940a93012e012d01270a7b0a7a0a790a78012501220a740121011901140111010e010b0a6a06710e5f066906600e5d0a650a640a620a5c0a5b0a560a550a540a480a460a430a4200ec00eb00e900e80f82062e0f81062d00e000df0a2700de00db00d600d400ce00ca00c70a220a2100bc0a1e00b20a1900ac0a150a0c05d605d405d205be05bd05bc0a0109ff05b40e1b09fc09fb09fa057a0579057605740573009205270526008c09e50084007a007909d5050d0f60005b005a09ce09cb09c909c809c705050504050109c209bf04f509bb09ba04f004ef04e904e804e20d9904d304bc04bb04b804b504b404a604a504a104a0049d049c049b049a0495005200510050004b004a099f099c003f003e00340033099209910f52098f098c0f510482098a0f500988047b047a0479047809830d3d047304720457097d044f097b044c044b043609760432096f042a0429096c0f49041e041d0d25041b041a096809650f48002900280d090f4700250d000cff) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q95xRight.drop 0)) (code:=0x02900c1b028b0c1a028510ed0ed40ed10c140c1310ea0c0f10e7106510e4025b10e210de0eca10d70ec80c040c0307b110d20bff0bfc0bf40ec00bed0ebf0be710ce0be50be4021807ae07aa07a50be107a307a00eba02130bd50bd00eb80bc902080eb7084c10c10bc10bbf0bbe0bbc0bba0bb90bb801f10bb60848078d0784077f0eb10ba40b95076c0b90076307610b800b7f084401bb0b6d07600b6a0b680ea90b6510b90b630b6210b80b5f075d0b5e10b30b5b10b20b5710b101a90b5301a1083f083e083d0755074b0743072b07170b2f071301910b190b160b150b100b0f0e9d08380e9b0e970af307040af210ad0aed0aec06ff0aeb06f706f010a810a606ef0ae60ae50ae30ae101670ae010a30add0adc0ada0ad80ad70ad60ad40ad2015a0ad10ad00ace0acd0aca0ac9014e0ac801450ac60876087508740873087208710870086f086e083308310830082f06b30ab30a970e82069f069e0faf0a7e06930a7c01260681067b0a770a760a750a73011a01150a700a6f0a6e0a6b0e60082c066a0661082b064806470a63064206410829063d063c0a490a47063106300f830a3e0a3b0a3a08280a3708260a3605fe05fd05fa0a2605f500d70a2400cf0a2300c800bd05e10a200a1f0a1d0a1a0a180a1608250a080a070a060a050a040a03081f0a0009fd05a0059a0599081d09f209f10e0b09ef09ee054109ea09e909e709e605170de309e0081a050e081909d209d1081809cc09ca0817081609c60dab0daa0da908120da60da5081109b70da20da10da009b3081004d409b209b104b909af0d9604a70d9509ac09ab0d940d9309aa0d920d9009a709a609a509a309a2048a080e099a099909950994080d080c080b080a08090808098b0807080608050d4c0d4b0d480986080408020d3c0d3b0d390801097c08000d370d360d330d320d3009700d2e0d2d07fe0d290d280d270d260d230d2207fd04120411096309620d0a0961108b0f4407fc) (by decide +kernel) (by decide +kernel))
def z311 : Cubes := (q101xInput.drop 390)
theorem z311Ok : Cover pMidFive .small 41 z311 :=
  (q101xDone.slice (offset:=390) (m:=41) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q101xLeft.drop 390)) (code:=0x028c027f027a026f026807b70257025602510234021d1045020c102c10030b6e0b6b100001b90ff90ff80b590ff101a407360192018f0af00aef0fd40ae801630fbf0fbe0fbd0fbc0fbb0fba067405d3088b) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q101xRight.drop 390)) (code:=0x028e0283028202770276027502740273025502540253104602160be30eb30bb50bb4102901ea102810270bb3102601e9075c019f019e0fee0b520fed0fec019d084308420878087708410840067605dc088c) (by decide +kernel) (by decide +kernel))
def z312 : Cubes := z290.append 11 z291
theorem z312Ok : Cover pMidFive .small 267 z312 :=
  z290Ok.append z291Ok
def z313 : Cubes := z292.append 256 z293
theorem z313Ok : Cover pMidFive .small 447 z313 :=
  z292Ok.append z293Ok
def z314 : Cubes := z294.append 201 z295
theorem z314Ok : Cover pMidFive .small 457 z314 :=
  z294Ok.append z295Ok
def z315 : Cubes := z296.append 256 z297
theorem z315Ok : Cover pMidFive .small 278 z315 :=
  z296Ok.append z297Ok
def z316 : Cubes := z298.append 135 z299
theorem z316Ok : Cover pMidFive .small 204 z316 :=
  z298Ok.append z299Ok
def z317 : Cubes := z300.append 11 z301
theorem z317Ok : Cover pMidFive .small 21 z317 :=
  z300Ok.append z301Ok
def z318 : Cubes := z302.append 3 z303
theorem z318Ok : Cover pMidFive .small 4 z318 :=
  z302Ok.append z303Ok
def z319 : Cubes := z304.append 127 z305
theorem z319Ok : Cover pMidFive .small 639 z319 :=
  z304Ok.append z305Ok
def z320 : Cubes := z306.append 385 z307
theorem z320Ok : Cover pMidFive .small 829 z320 :=
  z306Ok.append z307Ok
def z321 : Cubes := z308.append 182 z309
theorem z321Ok : Cover pMidFive .small 300 z321 :=
  z308Ok.append z309Ok
def z322 : Cubes := z310.append 359 z311
theorem z322Ok : Cover pMidFive .small 400 z322 :=
  z310Ok.append z311Ok
def z323 : Cubes := z312.append 267 z313
theorem z323Ok : Cover pMidFive .small 714 z323 :=
  z312Ok.append z313Ok
def z324 : Cubes := z314.append 457 z315
theorem z324Ok : Cover pMidFive .small 735 z324 :=
  z314Ok.append z315Ok
def z325 : Cubes := z316.append 204 z317
theorem z325Ok : Cover pMidFive .small 225 z325 :=
  z316Ok.append z317Ok
def z326 : Cubes := z318.append 4 z319
theorem z326Ok : Cover pMidFive .small 643 z326 :=
  z318Ok.append z319Ok
def z327 : Cubes := z320.append 829 z321
theorem z327Ok : Cover pMidFive .small 1129 z327 :=
  z320Ok.append z321Ok
def z328 : Cubes := z323.append 714 z324
theorem z328Ok : Cover pMidFive .small 1449 z328 :=
  z323Ok.append z324Ok
def z329 : Cubes := z325.append 225 z326
theorem z329Ok : Cover pMidFive .small 868 z329 :=
  z325Ok.append z326Ok
def z330 : Cubes := z327.append 1129 z322
theorem z330Ok : Cover pMidFive .small 1529 z330 :=
  z327Ok.append z322Ok
def z331 : Cubes := z328.append 1449 z329
theorem z331Ok : Cover pMidFive .small 2317 z331 :=
  z328Ok.append z329Ok
def z332 : Cubes := z331.append 2317 z330
theorem z332Ok : Cover pMidFive .small 3846 z332 :=
  z331Ok.append z330Ok
def z333 : Cubes := (q23xInput.drop 191)
theorem z333Ok : Cover pMidFive .small 65 z333 :=
  (q23xDone.slice (a:=191) (m:=65) (by decide +kernel)).cover
def z334 : Cubes := q24xInput
theorem z334Ok : Cover pMidFive .small 256 z334 :=
  q24xDone.cover
def z335 : Cubes := q25xInput
theorem z335Ok : Cover pMidFive .small 256 z335 :=
  q25xDone.cover
def z336 : Cubes := (q26xInput.drop 0)
theorem z336Ok : Cover pMidFive .small 33 z336 :=
  (q26xDone.slice (a:=0) (m:=33) (by decide +kernel)).cover
def z337 : Cubes := (q50xInput.drop 22)
theorem z337Ok : Cover pMidFive .small 234 z337 :=
  (q50xDone.slice (a:=22) (m:=234) (by decide +kernel)).cover
def z338 : Cubes := (q51xInput.drop 0)
theorem z338Ok : Cover pMidFive .small 172 z338 :=
  (q51xDone.slice (a:=0) (m:=172) (by decide +kernel)).cover
def z339 : Cubes := (q56xInput.drop 192)
theorem z339Ok : Cover pMidFive .small 64 z339 :=
  (q56xDone.slice (a:=192) (m:=64) (by decide +kernel)).cover
def z340 : Cubes := (q57xInput.drop 0)
theorem z340Ok : Cover pMidFive .small 77 z340 :=
  (q57xDone.slice (a:=0) (m:=77) (by decide +kernel)).cover
def z341 : Cubes := (q59xInput.drop 205)
theorem z341Ok : Cover pMidFive .small 51 z341 :=
  (q59xDone.slice (a:=205) (m:=51) (by decide +kernel)).cover
def z342 : Cubes := (q60xInput.drop 0)
theorem z342Ok : Cover pMidFive .small 32 z342 :=
  (q60xDone.slice (a:=0) (m:=32) (by decide +kernel)).cover
def z343 : Cubes := (q63xInput.drop 100)
theorem z343Ok : Cover pMidFive .small 16 z343 :=
  (q63xDone.slice (a:=100) (m:=16) (by decide +kernel)).cover
def z344 : Cubes := (q64xInput.drop 25)
theorem z344Ok : Cover pMidFive .small 13 z344 :=
  (q64xDone.slice (a:=25) (m:=13) (by decide +kernel)).cover
def z345 : Cubes := (q65xInput.drop 13)
theorem z345Ok : Cover pMidFive .small 3 z345 :=
  (q65xDone.slice (a:=13) (m:=3) (by decide +kernel)).cover
def z346 : Cubes := (q67xInput.drop 6)
theorem z346Ok : Cover pMidFive .small 5 z346 :=
  (q67xDone.slice (a:=6) (m:=5) (by decide +kernel)).cover
def z347 : Cubes := (q76xInput.drop 385)
theorem z347Ok : Cover pMidFive .small 127 z347 :=
  (q76xDone.slice (offset:=385) (m:=127) (by decide +kernel)).apply (z332Ok.routeTo (v:=(q76xLeft.drop 385)) (code:=0x0aeb0d380d340ae9038803850380037a06760369036803630361035b035903570ae20ae10ae005ce0adf0d2b0d2a0adc03530adb0ada0d2805cc0ad50d260ad4034b0ad30d220acf0acd0344034305c90340033f0666033d066406630661033903360334033205c80acb06f505c5032b06f30ac7032606ea0ac60ac406e80d180ac00d1703200d1503130310065f065d0ab80d13030e030c0ab30ab20ab00aae02fc065a065705b802fb02fa02f902f705b505b40aaa0aa806bd02f202f002ed06530687068602eb06510650064e02e90d0a02e506840aa202db05b00a9e068302d302d20d0205ab0a9206480646068f063e063a06380636063406320630) (by decide +kernel) (by decide +kernel)) (z332Ok.routeTo (v:=(q76xRight.drop 385)) (code:=0x0aec0d390d350aea038903860381037b0677036a039303640362035c035a03580af40af30d2d0d2c0d3b0d3a0ade0add038c0ae80ae70d320ad70ad60d270d25034c0d240ad10ad00ace037f037e0342037203710667033e066506750662033a03370335033307020d200ac9032d032c06f40ac8032706eb0d1c0d1b0ac20d190ac10abf03210d16031403110660065e0ab90ab7030f030d0ab40d110ab10aaf065c065b0658030506d00304030302f806c80aab0d0e0aa90d0d02fd02f106890659068802ec065206560655065406ba0d0b02e602e202dd02dc0a9f0d0606b102d406810d0306800a93064906470a8f063f063b06390637063506330631) (by decide +kernel) (by decide +kernel))
def z348 : Cubes := (q77xInput.drop 0)
theorem z348Ok : Cover pMidFive .small 445 z348 :=
  (q77xDone.slice (offset:=0) (m:=445) (by decide +kernel)).apply (z332Ok.routeTo (v:=(q77xLeft.drop 0)) (code:=0x0f050a8c0ed90a8b0a8a0ed80cfe0cfc0cfa0cf80ed702bf0a880cf70f030cf60cee0ed40cec0a860f0102b402b202b002a80cdd029d029b029905a705a505a30cc60cc4028902870cc10cbf0cbc027902750273026b02680266026402620260025e025c025a02580251024f024d02490246024402420240023e02390237023502330231022f022d022b059f059d059c062b0a6c05990224021d0217021502130211020c020a0205020101ff01fd01fb01f701f501f301f101ef01ed01eb01e901e701e501e301e101df01d701d401d201d001c401c001bf01bd01bc01b801b601b501b401b301b201b001ae01ac01aa0597059501a905920c5d0a44019c019801950190018d0187018401830181017f017e017d017b017901780176016c0c4c0e91016501630161015f015d015c015b015901570155015301470e7c013c0c4101380136013405870585058405820580057e05720570061f0c380133012f0c0a012501230c04011d011b011801160114010f010b01090107010501030101056a067400f200eb00e900e709d806710670066f066e066d066c066b0560055709ce0e370554055205500bec0618054a09be0547054600d700ce00c700c300bd00ba05330531096a0959052205200baf051a0514051200aa00a804f604eb009f009d009a08ea008206100b9c0b9a0b980b960dec0b910b8f04db0b8d0b8b0b8a06070b840de20b7f0ddf04d304cf04c104ba04b8007e04b604b404b204b00ddc04a204a000790075049b048e0dd700690064005f005a0057048c048a0843004e004a00470b6e0dcb0dc90b670dc60b650dc30dc10480047d047b081a081904740470046e08170b610dbc0b600db90b5e0b5c04640db50db30db1046000450dae0039044c003305f3044a0b5505f10b530b520d990d980b500b4f044604430b4d0b4b0d93043a0b4507c90d920b420b400d8d043604330431042d0b3e042b0b3c0d8b0b3b0d8a0b390d87041e041d041b00290028041400250b380d830b370d80040b0b36040704050d790d78040103fe001c00190015001305ec0b2e0b2b0d6f03f903f803f70b2703f303f103ef05e105e00b220d690b200b1d03e20d660b1b0d6403de0d600b190b170b150b140b120b100d5b0b0e0d5703d803d30d5403d00b0c0d520d5003c503c3001105da05d90743000d03b6000903b40d49000500020b020b0003aa067a03a60afb0af90d4403980d400af50d3e0af10aed) (by decide +kernel) (by decide +kernel)) (z332Ok.routeTo (v:=(q77xRight.drop 0)) (code:=0x02c60a8d0eda0cff02c302c20a890cfd0cfb0cf90f0402c002be0ed602bd02bc0cef0f020ced02b902b702b502b302b102a90cde029e029c029a0cd305a60ccd028f0cc5028a02880cc20cc00cbd027a02760274026c02690267026502630261025f025d025b025902520250024e024a0247024502430241023f023a02380236023402320230022e022c05a0059e0ca80a6d059a02260225021e0218021602140212020d020b02060202020001fe01fc01f801f601f401f201f001ee01ec01ea01e801e601e401e201e001d801d501d301d101c50c8c023d023c023b01b901b7022a02290228022701b101af01ad01ab059b05960a68059301a0019f01fa019901f9019101de01dd01dc01db0182018001da01d9017c017a01d60177016d0c4d01670166016401620160015e01cf01ce015a01580156015401480140013d0a2e0139013701350e7a05860a2d05830581057f05730571056f0e760c2d01300c0b012601240c05011e011c0119011701150110010c010a01080106010401020e68056900f300ec00ea00e80e3f0e3e0ee30ee20ee10ee00e390e3809d005580556055509cd05530bee0bed054e09c309bf09b609b500d800cf00c800c400be00bb05340532096b0bbc052309460bb0051b0515051300c600a904f704ec00a0009e009b0090008304e204e00b9b0b990b970ded0b920b900b8e093e0b8c0de70de40b850de30de10de00b7a04d004c204bb04b9007f04b704b504b304b10ddd04a304a1007a00760072048f0dd8006a00650060005b00580b730dd40051004f004b00480b6f0dcc0dca0b680dc70b660dc40dc204810822047c081b047604750471046f0818046a0dbd0dbb0dba0b5f0b5d04650db60db40db2046100460daf003a044d003407df0da20b6b0b690b540d9c0d9a0dc00b510d97047e04440b4e0b4c0d94043b0db80b440db70b430b5b0d8e046304340432042e0b3f042c0b3d0d8c0b5a0db00b3a0d88041f044f044e00360035002700260d850d840d820d8100240b58040804060d7a0021040203ff001d001a001600140d960b2f0b2c0d7007c407c307730b2803f40b2503f007be0b240b230d6a0b210b1e03e30d670b1c0d6503df0d610b1a0b180b160d5f0b130b110d5c0b0f0d5803d903d40d5503d10b0d0d530d5103c603c40012074707460b06000e03b7000a03b50b030006000300010d4603ab067b03a70afc0afa0d4503990d410af60d3f0af20aee) (by decide +kernel) (by decide +kernel))
def z349 : Cubes := (q86xInput.drop 182)
theorem z349Ok : Cover pMidFive .small 330 z349 :=
  (q86xDone.slice (offset:=182) (m:=330) (by decide +kernel)).apply (z332Ok.routeTo (v:=(q86xLeft.drop 182)) (code:=0x09d309cf055d055b055909c509c40e35054b0be40be30be10bdf0bd905480bd80e2e00df00de0e2c09960e2709830982098100cd00cc00c200c000bf00b900b80edf0bc70971052f096d052b05290bc5096909680e160e1305250e120e10095609530e0c0e0a0e0800b600b50e07051e051c0518093309320dff0914091300af00a300a20908090609050ba508d8008600850ba20ba004e10b9508c90de504da08c20b870b7c08a904c70b7904c404c304bf0b770b760070006700560dd60054005300520dd20dd1060108320dcd0831082f0dc8082b047a04780b630472046d05f60468045e080e080d045704550dab003707fc07fb07f90da90da70030002f002d0da507de0d9f07dc07da07d807d60b490d9507d40b4105ed07c7043507c1042f04270d890426041c07ad07ac07ab0411040c0d7f07a207a10d7d0d7b07910b330b320d750d730d7107810780077a0b2d077505e60d6e0d6d03fa077103f505e2076903eb03e903e70d6803e10761075e0d5d0d59075b03d7075603cd03cb03ca03c803bf074d074b0d4e0d4c0d4a000f03bb07440b0703b203b003ae03ac00070d470b0103a8073403a4073303a0039f0af8039c039a0396039403900d3d038f07230d36071f0387071903830382037c03780376000003730d30067807130668036f036d036b03660360035d070a0d2e05cf03520ad9070603500ad206fe033c033b0330032e0d1d06f106e906e706e60325031e05bf031b031806da0316031505bc06d506d406d3030b030a03080306030103000d0f02fe05b606c706c506c306c106bf02f302ef068c064f02ea0d0c06bb02e802e402e0064d064b0aa306b70d080d0702d906b606b506b406b2068206af06ad06ab0a9a06a40d0406a206a00a95069a06980695064506440d00068e063c) (by decide +kernel) (by decide +kernel)) (z332Ok.routeTo (v:=(q86xRight.drop 182)) (code:=0x0561055f055e055c055a0551054f054d054c0be509ba0be20be0054909b706160e2f0bd109ae0e2d0997053609840e220e21097e097d097600c109750bc809730972061505350530052e052c052a0528052705260e170e140bbd06110e11052409540e0d0e0b0e09094c094b0521051f051d05190517051604f9091504f8090d00a4090904f1090700a108da08d908d60ba40ba30ba1060e060b0dea0de606080b890b8808aa04d404c804c604c5060504c0088c04aa08660068084e048b084d084908480dd30834060208330dce05fc08300b6a0dc505f90479047704730b6205f70813045f045a0459045804560dac00380daa0b5907fa07f80da807e307e2002e0da60da10da00d9d0d9b07d905f00b4a0b4804410d9105ee0d8f07c507c207bf042807bb07ba07b5041604150d860412040d07a8040404030d7e0d7c07920d770d76078c0d740d7203fd03fc077b05eb05e905e70b2a0b2905e5077203f605e30d6b05df03ea03e8076507640d62075f0d5e0d5a075c075a0757075403cc075303c903c0074e074c07480d4d0d4b074503bc0b0803ba03b303b103af03ad0d48073705d803a9073503a503a3072e05d6072d039d072b0397072903910af0072707240d370720071a0ae607170716037d03790377037503740d3106790d2f06690370036e036c03670710070e070b05d105d0070807070ad80704070106ff06f806f70331032f05c306f20ac50abe0abd06e5031f05c0031c06dc06db0d1406d805bd0aba0ab60ab505b906d10309030706ce06cd0aad06ca05b70aac02f406c406c206c006be0aa70685068b05b306bc0aa50d0906b902e102df064c02de05b20aa10aa002da05b102d70a9c06b302d506b006ae06ac0edd06a506a3068d06a10a96069b069906960694068a0d010a8e063d) (by decide +kernel) (by decide +kernel))
def z350 : Cubes := (q87xInput.drop 0)
theorem z350Ok : Cover pMidFive .small 150 z350 :=
  (q87xDone.slice (offset:=0) (m:=150) (by decide +kernel)).apply (z332Ok.routeTo (v:=(q87xLeft.drop 0)) (code:=0x0a870cf30cf10cf00f000ce40a8202a302950cdb0ecc0a7e0ec60ccb028d028b02800a78027e027d027b027702720270026e0a720cad0a7102540cac0cab05a10a6e0eb50eb10a690ca10ca00c9e0c9d0eae0c9602220a640220021f021c021b0c9101cd01c30a5c0e9d0a530c880c8705940c860e9901a801a70c700a4d0a4c058d058c0a4a0a4906220c6301a501a301a20a450e930c59019e019d01750e920a3f017301710e89015201510141013e013a0e7b0a2a057a057805760a2805740a240a230a210eed0a1f056e056d0a150c260e740a1301320a100c190c170e6c012e012d012b0a0b0c0201210120010d0a020e670ee909fe09fb0e6109f50ee70e5c0e5b0e5900f60e4400f10e4300ef00e60bf506730e4009db0ee409d90e3c0e3a0bf209d605620bf009d4) (by decide +kernel) (by decide +kernel)) (z332Ok.routeTo (v:=(q87xRight.drop 0)) (code:=0x0cf50cf40cf20ed50ce60ce502a502a40efe05a80a8005a40ccc0ec5028e028c0efc0ebe027f0cb30a7702780a760271026f0ebd0ebb0eba0eb9024805a2062d0a6f0eb60a6b0a6a0a670a660c9f0eb00c980c970ead0c9502210eac062a0eaa021a0a600a5d06280a550a540c890e9c0a5206260c720a4e0c7105910590058f058e0625058b058a06230e9501a601a40c6001a10e940c5a0a430c580589058801740c4e01720e8a0a390a370a300621013b0a2f057d057b05790577057506200c370c360a220c350a200a16061d0c2b056c0a14056b0eec0a110c1a0c180e6d0a0e0c0c012c0e6a0a0a0bfd0a07010e0a030a010eea0e6409fc056809f60e5e0e5d05650e5a09e30e4509e109e009de09dc0e4105640bf406720ee509da0e3d0e3b0563061b0bf1061a09d5) (by decide +kernel) (by decide +kernel))
def z351 : Cubes := (q95xInput.drop 359)
theorem z351Ok : Cover pMidFive .small 153 z351 :=
  (q95xDone.slice (offset:=359) (m:=153) (by decide +kernel)).apply (z332Ok.routeTo (v:=(q95xLeft.drop 359)) (code:=0x0793078f078d0020078907870785001f001e001b077e0018077c00170779077703fb0774077003f2076e03ee03ed076a03ec03e603e503e40b1f03e007620d6303dd03db03da03d603d503d2075503ce03c703c10751075003bd0d4f07490b0903b8000c0b05073f000b0b040008073a0738000403a207310afe03a1072f039e0d4303950d42072803920d3c038e038d038b07210d33038a071b03840ae5071407120365035f035e0356035503540d290351034f034d0d23034a0d2106fc0349034803470345034103380aca0d1f0d1e032a032906ed03280ac30d1a06e3032403230322031d031a031906dd031706d703120d1206d2030206cb02ff02f602f502ee02e702e302d80a9d02d606aa02d102d002cf02ce0a990a9802cd02cc02cb02ca0a970a94064a06430642064106400a90) (by decide +kernel) (by decide +kernel)) (z332Ok.routeTo (v:=(q95xRight.drop 359)) (code:=0x04000790078e078b078a07880786078407830782077f0b31077d0b3005ea0778077605e80b26076f05e4076d076c076b0d6c07680767076605de076305dd05dc076003dc075d0d56075907580b0b03cf075203c203be0b0a074f05db074a001003b9074207410740073e073d073c073b0739073607320aff05d707300afd072c039b072a05d505d40af70aef07260725072205d3071e071d071c071807150ae405d207110ae3070f070d070c070905cd07050703034e05cb070005ca06fd06fb0acc06fa034606f906f605c705c605c406f006ef06ee06ec05c205c106e40abc06e206e106e006df06de0abb06d905be06d605bb05ba06cf06cc0d1006c906c60aa60aa406b80d0505af0a9b05ae06a906a806a706a605ad05ac069f069e069d069c05aa05a906970693069206910a910690) (by decide +kernel) (by decide +kernel))
def z352 : Cubes := q96xInput
theorem z352Ok : Cover pMidFive .small 512 z352 :=
  q96xDone.apply (z332Ok.routeTo (v:=q96xLeft) (code:=0x01310c1b0c150a0f0c130e6e0c110c0f0c0d0c080a0d012a012901270e6b0c0001220bfe0a080bfc011f011a011201110a0009ff0e6309fd056705660e6009f70bf90e570e560e540e5309f20e50010000fe09f100fd09ef09ee09ec09ea00fc00fb0e4b00fa09e700f909e609e400f700f500f400f000ee00ed00e500e30bf70bf609d70bf3066a09d109cb0bef09c809c60e360e3409c10beb09bc0bea0be80e320be609b900e00bdb09b80bd60e300bd40bd309b20bd209af0bcf00dd09ac00dc0bcc00da00d900d6054505440542054109a509a4053d0e2b053b053a05390538099e099d0e29099b0e2809980e26099309910e25098e098d098b098900d500d4098600d30bca00d200d1097f00d000cb00c9097b00c50979097700bc0e1c096f096e0e1a096c0e190e1809660bc409630bc30960095e095c0bc20bc00bbe095a09570bbb0bb909510bb7094f0e0f0bb50bb300b7094d094a00b400b30e060e040944094209400bae0bad093b09390bac0baa09370936093400b200b009300511092d092b050f050d050b05090507092a050405020501050004ff04fe092509230e0209210e01091f04fb091d0e00091a0918091609120911090f090e00ad00ab00a700a6090b00a504f404f204ef04ed090304ea04e8090104e604e50df90df708fd009c0099009808f80df508f608f40097009508f1009408ee00930df308eb009108e908e708e508e308e108e0008f008d008b008a00890ba60088008708d4008400810df108d208d108d00df00def0dee08cd04df08ca0deb0b9408c70de90de804dd04dc08c308c00b8608bd08bb08b90b8308b708b608b40b80008004d90b7e08af04d708ad0b7d08ab08a708a508a408a204d204d1089f04cd04cb04ca089c04c904be04bd089704bc0894089204af04ae04ac0dde088f088d04a904a704a604a5088704a40884007d007b00780077049d00740073049908800ddb087d0dda087a0878007104970495049404930873087208710870086e086d086b08690867006f006e006c006b0862006600620860085e085c085a0061005e005d005c08540059085208500b720055084c084a0dd50846084408410050083e083c083a004d0837004c00490dd00dcf0b6d0b6c082d082c048904870486048508270483082508230b640dbf0820081e081c0dbe046c046b0469046704660462045d045b004300410453003f080c080a0809003e08080806080408020800003d003c003b07f707f507f307f207f107ef07ed07eb0b56003207e707e50031002c002b0da40da30d9e04490447044504420b4707d20440043f043e07ce07cc043d043c0439043804370430042a04290425042304220421042007b407b307b1041707af002a04130410040e040a07a60b3507a3079f079d079b0799002307960b340022) (by decide +kernel) (by decide +kernel)) (z332Ok.routeTo (v:=q96xRight) (code:=0x0eeb0c1c0c160c140e700e6f0c120c100c0e0c090c070a0c0c0601280c030c010a090bff0e690a060a050a0401130bfb0e660e650ee80e6209fa09f909f80e5f0bfa0e5809f40e5509f30e520e510ee600ff0e4f09f00e4e0e4d09ed09eb0e4c09e909e80e4a0e490e480e4709e500f80e4609e209df0e4209dd0bf800e400e2067f067e067d067c09d209cc09ca09c909c70619061709c209c009bd0e330be909bb0be70bde0bdd0bdc0bda0bd70e310bd509b409b309b109b00bd009ad0bce09ab0bcd00db09aa09a909a809a7054309a60540053f053e053c09a309a209a109a0099f0e2a0537099c099a09990995099409920990098f0e24098c098a0e230988098709850bcb0e2009800e1f0e1e097c00ca0bc9097a0e1d09780974061409700bc60e1b0613052d061209670965096409620961095f095d0e150bc10bbf095b095809550bba09520bb809500bb60e0e0bb4094e0bb20bb10949094809470e05094509430941093f093d093c093a09380bab0ba90ba809350ba700b10931092f092e092c0510050e050c050a050805060505050309290928092709260e03092404fd092204fc0920091e04fa091c091b091909170dfe0dfd09100dfc00ae00ac0dfb090c0dfa090a04f504f304f004ee0904090204e904e7090008ff04e40df808fe08fc08fb08fa08f90df608f708f508f3009608f208f008ef08ed0df408ec009204e308e808e608e408e20df208df008e008c08de08dd08dc08db08d708d50b9f08d3060f0b9e0b9d060d060c08cf0ede08ce08cc08cb060a060908c804de0b9308c608c508c408c108bf08be08bc08ba08b80b820b8108b508b308b208b104d808b008ae04d604d508ac08a808a60b7b08a308a108a004ce089e04cc089d0606089b089a089908980896089508930891089004ad04ab0b78088e088b04a8088a0889088808860885049f007c08830882049e049c0881049a0498087f087e087c087b08790877087604960875087404920dd904910490086f048d086c086a086808650864006d08630b750b7400630861085f085d085b08590858085708560855085306040851084f0b710b70084b06030847084508420840083f083d083b0839083808360835060005ff05fe05fd082e05fb082a0488082908280484082604820824047f05fa0821081f081d05f8081608150814081208110810080f045c00440042045400400452080b04510dad0450080708050803080107ff07fe07fd05f507f607f4044b0b5707f007ee07ec07ea07e907e807e607e407e107e005f405f207dd07db044807d707d505ef07d307d107d007cf0b4607cd07cb07ca0d9007c807c607c007bd07bc07b9042407b807b707b6041a041907b2041807b007ae07aa07a9040f07a7040907a507a407a0079e079c079a0798079707950794) (by decide +kernel) (by decide +kernel))
def z353 : Cubes := (q97xInput.drop 0)
theorem z353Ok : Cover pMidFive .small 196 z353 :=
  (q97xDone.slice (offset:=0) (m:=196) (by decide +kernel)).apply (z332Ok.routeTo (v:=(q97xLeft.drop 0)) (code:=0x02c802c702c40ed20cea02b80ce802ae02ad02ac02aa0ed00ce10ecf0cdf02a702a60ecd02a00a81029f02970ecb0cd80eca0cd60efd02900cd10cd00ec80cce0ec40a7d0ec30ec20cc302860cbe0cbb0ec10285028302810cb80a790cb50cb40cb10cb0026d0a74026a0efb0256024b0eb80efa0caa0eb40ca60ca40ca30eb20a6502230c9a0ef90c930eab02190a62020f020e0208020702030ea90ea70ef80ea501cc01cb01ca01c90ea101c801c601be01ba0e9f0a5a0e9e0a580a560c8a0c840c830c820c800e9b0c7d0e9a0c7a0c780c770c750c730e980c6e0e970e960c6b0c690a470c670c650c640c610c5e0c5b019a019601940192018e0c57018c018a018801850c550c540a3d0c510c4f0170016e016b016a01680ef60e900ef50e8e0e8d0ef30ef20e8b0e880a380150014e014d014b0a36014a0e860e840e820a330e810e800a3201460e7d0a31014401420a2b0e780a290e770c3f0a260c3d0c3b0c390a1d0e750a1a0a180c330c310c300c2e0c2c0c290c270c250e730c230c220c200c1e0e71) (by decide +kernel) (by decide +kernel)) (z332Ok.routeTo (v:=(q97xRight.drop 0)) (code:=0x02c90edc0edb0ed30ceb0ce90ed102af0a850ce702ab0ce30ce20a840ce00ece0a8302a202a10cdc0eff02980cda0cd90a7f0cd70cd50cd40cd20ec90ccf0ec70cca0cc90cc80cc7062f0a7c0a7b0a7a0cba0ec0028402820cb90cb70cb60ebf0cb2062e0a750caf0a730ebc0cae024c062c0a700eb70ca90ca70ca50eb30ca20c9c0c9b0eaf0c990c940c920c900a6302100c8f02090a6102040c8e0ea80ea60c8d0ea40a5f0ea30a5e0ea20ea001c70c8b01bb06290a5b0a5905980a5706270c850a510a500c810c7f0c7e0c7c0c7b0c790a4f0c760c740a4b0c6f0c6d0a480c6c0c6a0c6806240c660a460c620c5f0c5c019b01970a420193018f0a410a40018b018901860c560a3e0c530c520c500a3c016f0a3b0a3a01690ef70c4b0e8f0ef40c4a0c490c480e8c0ef10e870c47014f0c46014c0c450a350a340e850e830c440ef00eef0e7f0e7e0c430c420eee01430a2c0e79057c0a270c400c3e0a250c3c0c3a0a1e0a1c0a1b0a190c340c320a170c2f061e0c2a0c28061c0c240a120e720c210c1f0c1d) (by decide +kernel) (by decide +kernel))
def z354 : Cubes := (q101xInput.drop 431)
theorem z354Ok : Cover pMidFive .small 10 z354 :=
  (q101xDone.slice (offset:=431) (m:=10) (by decide +kernel)).apply (z332Ok.routeTo (v:=(q101xLeft.drop 431)) (code:=0x02c102b60296027c0257025502530149014500e1) (by decide +kernel) (by decide +kernel)) (z332Ok.routeTo (v:=(q101xRight.drop 431)) (code:=0x02c502bb02ba029402930292029101c201c1013f) (by decide +kernel) (by decide +kernel))
def z355 : Cubes := z333.append 65 z334
theorem z355Ok : Cover pMidFive .small 321 z355 :=
  z333Ok.append z334Ok
def z356 : Cubes := z335.append 256 z336
theorem z356Ok : Cover pMidFive .small 289 z356 :=
  z335Ok.append z336Ok
def z357 : Cubes := z337.append 234 z338
theorem z357Ok : Cover pMidFive .small 406 z357 :=
  z337Ok.append z338Ok
def z358 : Cubes := z339.append 64 z340
theorem z358Ok : Cover pMidFive .small 141 z358 :=
  z339Ok.append z340Ok
def z359 : Cubes := z341.append 51 z342
theorem z359Ok : Cover pMidFive .small 83 z359 :=
  z341Ok.append z342Ok
def z360 : Cubes := z343.append 16 z344
theorem z360Ok : Cover pMidFive .small 29 z360 :=
  z343Ok.append z344Ok
def z361 : Cubes := z345.append 3 z346
theorem z361Ok : Cover pMidFive .small 8 z361 :=
  z345Ok.append z346Ok
def z362 : Cubes := z347.append 127 z348
theorem z362Ok : Cover pMidFive .small 572 z362 :=
  z347Ok.append z348Ok
def z363 : Cubes := z349.append 330 z350
theorem z363Ok : Cover pMidFive .small 480 z363 :=
  z349Ok.append z350Ok
def z364 : Cubes := z351.append 153 z352
theorem z364Ok : Cover pMidFive .small 665 z364 :=
  z351Ok.append z352Ok
def z365 : Cubes := z353.append 196 z354
theorem z365Ok : Cover pMidFive .small 206 z365 :=
  z353Ok.append z354Ok
def z366 : Cubes := z355.append 321 z356
theorem z366Ok : Cover pMidFive .small 610 z366 :=
  z355Ok.append z356Ok
def z367 : Cubes := z357.append 406 z358
theorem z367Ok : Cover pMidFive .small 547 z367 :=
  z357Ok.append z358Ok
def z368 : Cubes := z359.append 83 z360
theorem z368Ok : Cover pMidFive .small 112 z368 :=
  z359Ok.append z360Ok
def z369 : Cubes := z361.append 8 z362
theorem z369Ok : Cover pMidFive .small 580 z369 :=
  z361Ok.append z362Ok
def z370 : Cubes := z363.append 480 z364
theorem z370Ok : Cover pMidFive .small 1145 z370 :=
  z363Ok.append z364Ok
def z371 : Cubes := z366.append 610 z367
theorem z371Ok : Cover pMidFive .small 1157 z371 :=
  z366Ok.append z367Ok
def z372 : Cubes := z368.append 112 z369
theorem z372Ok : Cover pMidFive .small 692 z372 :=
  z368Ok.append z369Ok
def z373 : Cubes := z370.append 1145 z365
theorem z373Ok : Cover pMidFive .small 1351 z373 :=
  z370Ok.append z365Ok
def z374 : Cubes := z371.append 1157 z372
theorem z374Ok : Cover pMidFive .small 1849 z374 :=
  z371Ok.append z372Ok
def z375 : Cubes := z374.append 1849 z373
theorem z375Ok : Cover pMidFive .small 3200 z375 :=
  z374Ok.append z373Ok
def z376 : Cubes := (q26xInput.drop 33)
theorem z376Ok : Cover pMidFive .small 223 z376 :=
  (q26xDone.slice (a:=33) (m:=223) (by decide +kernel)).cover
def z377 : Cubes := (q27xInput.drop 0)
theorem z377Ok : Cover pMidFive .small 233 z377 :=
  (q27xDone.slice (a:=0) (m:=233) (by decide +kernel)).cover
def z378 : Cubes := (q51xInput.drop 172)
theorem z378Ok : Cover pMidFive .small 84 z378 :=
  (q51xDone.slice (a:=172) (m:=84) (by decide +kernel)).cover
def z379 : Cubes := (q52xInput.drop 0)
theorem z379Ok : Cover pMidFive .small 102 z379 :=
  (q52xDone.slice (a:=0) (m:=102) (by decide +kernel)).cover
def z380 : Cubes := (q57xInput.drop 77)
theorem z380Ok : Cover pMidFive .small 88 z380 :=
  (q57xDone.slice (a:=77) (m:=88) (by decide +kernel)).cover
def z381 : Cubes := (q60xInput.drop 32)
theorem z381Ok : Cover pMidFive .small 62 z381 :=
  (q60xDone.slice (a:=32) (m:=62) (by decide +kernel)).cover
def z382 : Cubes := (q63xInput.drop 116)
theorem z382Ok : Cover pMidFive .small 24 z382 :=
  (q63xDone.slice (a:=116) (m:=24) (by decide +kernel)).cover
def z383 : Cubes := (q64xInput.drop 38)
theorem z383Ok : Cover pMidFive .small 11 z383 :=
  (q64xDone.slice (a:=38) (m:=11) (by decide +kernel)).cover
def z384 : Cubes := (q67xInput.drop 11)
theorem z384Ok : Cover pMidFive .small 1 z384 :=
  (q67xDone.slice (a:=11) (m:=1) (by decide +kernel)).cover
def z385 : Cubes := (q77xInput.drop 445)
theorem z385Ok : Cover pMidFive .small 67 z385 :=
  (q77xDone.slice (offset:=445) (m:=67) (by decide +kernel)).apply (z375Ok.routeTo (v:=(q77xLeft.drop 445)) (code:=0x04ba076e02a602a404af04ad04ab029f029b076a0294028d028a028804f304f2052b052a052904a60407040502810764027f0403093104f1040204ed04ec051a0519075d051804fc04fb075c049f049d049b040107590930027104e8049a0499049704950752075004f5074b03fc03fb091e05060505048b03f80504073a048a048804fd0485) (by decide +kernel) (by decide +kernel)) (z375Ok.routeTo (v:=(q77xRight.drop 445)) (code:=0x04c1076f02a702a504b004ae04ac0530029c076b0295028e028b02890287028604aa04a904a804a70528028502820767028f051d075e04f40277051c051b04eb0275027404a40517051604a304a5049e049c075b075a075804e904fa04f904f804980496075307510269092c092b050a0493049204910490073c0919073b0503048904870486) (by decide +kernel) (by decide +kernel))
def z386 : Cubes := (q78xInput.drop 0)
theorem z386Ok : Cover pMidFive .small 424 z386 :=
  (q78xDone.slice (offset:=0) (m:=424) (by decide +kernel)).apply (z375Ok.routeTo (v:=(q78xLeft.drop 0)) (code:=0x025f025d0c730c7f0252024e02470245024303f70238091709150c710c6f0c7e07220721022e022c0c6c0c6b0227021d021b0c7d0216021402120210020e020c020a02080206090f090e0c5b0c5a0719090b07180717090907140c5004800c4d0c4c0c4b02020c4a020101ff090709060c45090401fa01f801f601f401f201f001ee01ec0710070f090201e9090101e801e601e40c440c4201e20c41070d070c070b070a01dc01d701d301d101cd01cb01c901c70708070701bd01b901b708ff0c7b01b308fc01b101ac01a801a601a401a2019e019c0704070301980196018f018d01830181017f017d017b017501730171016f047e016c016a015f015b015708f90c3d03f1015308f508f308f108ef08ed08eb06ec03f00c3008e80c2e0c2c06e60c2a0c29014c01420140013b013908e6012f012d012801260c1d03ef01230121011e011b0117011501140c1606bf08e308e106bd0c1308de08dc08da08d808d50bfe08cd08cb0bf40bf301090107010603e7010100f500ef00ed069c00e500df00dd00d800d60472069600d400d208be08bc046f08b908b803df046b0bb808ae0bb60bb308ad0bb20bb108ac08aa08a708a60ba70ba60ba50ba400cd0b9a08a1067600ad00a800a500a200a0009d0b720b71088908880b6f04d40886088408820880087e0666087c066303d9087a0878087608730b4e065e008f065c0865065a0861085f085e03d3085d03d10b1c085b08590b160b150855084a0077006c00690066006400620838045a03c704540a9b0a9a06410a93063e0a8e063d0831082b082a03bc082800530048061e004100400037081d0a1903ab08160814039c039b039503940031002f002d0028002605f70802001e05f5080007f9039005e7038c038a05e505e3038603780375037403710370036905c407e1001405c0000e07db07d607d507d407d305b50360043105b107d105b0035f07ce035b07ca05a203520347034603450343033b059407ba033907b704dd032d032b032a000305890426032204230973031b07a3057c03150311079b030c0303030004cf02ff0791079005720787078602e902e8095602e402dc02da02d902d804ce02d604ca04c802d0041002cf02c9040e0547077f040c040b0944077a053902c302bb077202b802b502b402b302b204c002ab04bf04bb) (by decide +kernel) (by decide +kernel)) (z375Ok.routeTo (v:=(q78xRight.drop 0)) (code:=0x0260025e0c7402560253024f0248024602440239024d091809160c720c7002340230022f024202410c6d02290228021e021c021a0217021502130211020f020d020b02090207091409130c660c65090d090c0912071f090a0c640c6302030c620c61071e0224071d02230200090801fe09050c7c071c01f901f701f501f301f101ef01ed01eb01ea022202210220021f01e701e509000c4301e3070e01e101e001df01de01dd01d801d401d201ce01cc01ca01c801c601c501be01ba01b80910021901b40c7a01b201ad01a901a701a501a3019f019d019b019a019901970190018e018401820180017e017c0176017401720170016e016d016b0160015c015808fa03f206ee06ed08f608f408f208f008ee08ec015208ea0c3108e90c2f0c2d06e70c2b06e5014d01430141013c013a06cf0130012e0129016906cd012501240122011f011c01180116015403ed06c008e408e20c150c140c0a08dd08db08d908d608ce0bfd08cc0bf506b5013f0108013e08ca010200f600f0012a00e700e6012700de00d900d700d506c206c100d30bcb08bd08d703e8068c03e003dc08b008af0bb708c708c60bed0bec0bb008ab08a800cf0bea0be906a806a700ce0b9b068000ae00e000a900a600a300a100da069b04e704e004df046a04d50887088508830881087f066706640b6803da087b0879087708740b4f009b0090008e0866008b0862087d0b1f03d40b1d03d703cf0875085a0b1708580856084b0078006d006a006700650063083903c903c8084c0b020b0106420a94063f0a8f03ce0832082c063203bd082900710049004300420061003806170a1a03ac0a09060a039d0033080c05fb00320030002e0029002700250023001f09e005f407fa0a0d038e038d038b05e605e4038703790376001c05d209c6036a001607e200150010000f05ea07d705de07f205dd0382038105dc05db05da05d907d007cf035c05a405a303530348036305c90344033c0009098207b907b80008032e032c0005000400000324032309750974031c057d096c03160312079c030d0304030104d0032107a80971078f0561079d02ea030f078402e502dd02db05530552055104cc04cb04c902d1056d056c02ca055b055a094c0544094a0945077b02e202c402bc077302b902b602d302d204c704c60536053504c2) (by decide +kernel) (by decide +kernel))
def z387 : Cubes := (q87xInput.drop 150)
theorem z387Ok : Cover pMidFive .small 362 z387 :=
  (q87xDone.slice (offset:=150) (m:=362) (by decide +kernel)).apply (z375Ok.routeTo (v:=(q87xLeft.drop 150)) (code:=0x04480a180a17061306120a150a140a120a110a0f0a0e060d060b03a903a803a603a406070a0706060a06060306010a04039e00340a0305fd03980a01080d09ff09fd09fb09fa09f909f7080b09f4002c09f1002b0809039109f009ee09ec080509e909e709e50024002209e2002009df05f105ef05ed05ec05eb09db038f09d809d609d409d2043c05e209d007f509cf0384038309cc037f05d707f009ca09c809c7037b037a037309c409c309c105d005cf001a001905cd09c005ca036b09be036707e90364001809bc05c609ba09b809b709b509b3001709b2036209b107e309af09ae07df09ab001305c109a609a4000d000b000a043909a309a109a007d805ba05b805b60434099e099d099b07d20999042e042c0998099607cd05ad099405a903570356099205a50990042a05a1098f07c80355098d0350034f098c034d034c034a0598098b0349098903410340033f033e07c00986098407be07bd059207bb059009810980097e058e03360334058d0331097c07b5097b07b30006000207b207b10001058a0588032907af05860327032507ad058307a909720970096e0421096d057e0319041f096a057b096909680966096503140310030e057503090307030509630799079707960794079304db04da04d9041c02fd057102fb0960057002f802f7095e02f2095c02ef056a078a095b05680566056402ed095a04150959055d095802e70954095302e6095002e302e102e002df02de02d404c404c3094d02ce054a054902c705460545054305420948094602c6053f053c053a09420940093f0776093d053802c202bd02ba053702b702b002ae02ac04bd04bc04b904b704b504b304b107700532040902a902a802a202a0029d052f029802960936052c09340290052602830933052309320520027c027804ee04a104a00513027304ea0270026b074f092e092d026702650262092909270745050907420508092309210507048e048c073d091c091a0502050004fe) (by decide +kernel) (by decide +kernel)) (z375Ok.routeTo (v:=(q87xRight.drop 150)) (code:=0x0449081a0819061408180a1606110a1306100a10060f03aa060c0609060803a703a508130a0808120605060406020a05039f003505ff05fe05fc0a0203960a0009fe09fc039305fa09f809f609f509f309f205f905f80392080609ef09ed09eb09ea09e809e609e409e30801002107ff05f207fc05ee09dd09dc05e8043f09d909d709d509d3043d07f709d107f605e1038505df09cd038005d805d609cb09c905d5037c05d405d309c5036f09c205d1036e001b05ce07eb05cc05cb036c09bf03680366036505c809bd05c709bb09b907e509b609b407e405c505c3036105c209b007e009ad09ac09aa09a909a709a505bf000c05be043a07da09a207d9043605bb05b905b70435099f05b3099c0432099a042f042d05af099705ae099505ab05aa035805a8099305a60991042b07c905a0059f059d098e0351059c059b034e059a034b059907c5098a05970342059605950988033d0987033a07bf0983059307bc05910338058f097f097d033703350333033207b6033007b4032f0007058c097a0979058b097807b00587032807ae042803260585058407aa058207a6096f04220580057f031a0420096b07a1057a07a009670578057705760964030b030a03080306079a0574079803020795096204dc07920573041d02fe02fc041b078e02fa02f9056f095f041a095d02f0056b041905690789056705650563041704160560055e055c09570413055709520951094f055605550554094e02d504c5054d054c054b02cd02cc02c8094b040d077e077d0949094705410540053d053b0943094107780777093e093c077502be093b093a093902b102af02ad04be02aa053404b804b604b404b207710533040a0938053102a302a1029e076d02990297052e052d09350291028405250524076505210763027d027904ef04a20515051405120272092f050f026a050d074d026802660263092a092809260744074303f909240922091f048f048d073e091d091b0739050104ff) (by decide +kernel) (by decide +kernel))
def z388 : Cubes := (q88xInput.drop 0)
theorem z388Ok : Cover pMidFive .small 461 z388 :=
  (q88xDone.slice (offset:=0) (m:=461) (by decide +kernel)).apply (z375Ok.routeTo (v:=(q88xLeft.drop 0)) (code:=0x02610250023a023602320723022a07200c690c67091103f60c5e0c5c071b071a0c580c560c540c520205071607150c4f0c4e0c480c4601fc01d501c301c201c001bf01bb0c3f01aa01a0019401930191018b018901870185017901770701070006fe06fc015d01590c3b0c3a06f10c380c360c340c3206ea06e806e1014a06df06dd06db06d906d706d50148014701450144013d06d0013701350c270c250c230c210c1f01320131012b06ce06cb06ca0c1b0112011006c308e50c1906be03ea0c110c0f0c0d0c0b0c070c050c030c0208d40c000bff08d108cf06b906b80bf9010d010c06b60bf606b306b106af06ad010b010408c80bf00bee01030beb06a506a300ff06a1069f00fd00fb00f900f7069d00f300f10be70be50be30be10bdf0bdd0bdb0bd90bd70bd50bd30bd10bcf0bcd00db08c108c006990697069506930691069008bb068e0bc80bc60bc4068d08b608b40bc20bc00bbe0bbc03e2068b03dd08b10bb90bb40bae0bac08a90ba90ba806870ba308a40ba10b9f0b9d06840683068100cb00c900c700c500c3067e00c100bf067c067a00bd00bb00b900b7067906780b980b960b940b920b8f0b8d0b8b0b890b8700b30b850b830b810b7f0b7d0b7b00b20b780b7500a70b73009e0b70067104d704d6066f066d0b6e04d1066a06680b6b0b690665046503d80b650b640b620b600b5e0b5c065f0b5a0b590b570b550b530b51086f009900980b4b0b490b470b450b430b410b3f0b3d0b3b0b390b370b350b330b310b2f0b2c0b2a0b280b260b24008d008900870659008500830081007f0462046006570b1e085c03d00b1a0b180b130b12045b08540b100b0f08520b0d0b0b0b090b080b07084f0b04007d007c0aff0afd08490afb0af90af70af50af3064f0af10aef0aed0aeb0ae90ae70ae50ae30ae10adf0add0adb0ad90ad70ad50ad30ad10acf0acd064c0acb0ac90ac70ac50ac30ac10abf0abd0abb0ab90ab70ab50ab30ab1006f006e0aae0aac0aaa0aa800680aa50aa30060005e005c005a0aa000580a9e03c604560a980a970a950a90083403c506390a8b0a8a0a880a860a840a820a8106350a7f0a7d0a7b0a790a7703c40a750a740a72082e0a6d0a6b03b60a690a670a650a630a610a5f0a5d0a5c0a5a0a580a5703b00a550a530a510a4f0a4d0a4b0a490a470a460a440a430a410623004a0a3e0a3c00470a3a004500440a370a3506200a32061f0a2f0a2e0a2c003f003e08230a29061c003d0a24003c08200a21003b0a1e003a00390036081e0a1b) (by decide +kernel) (by decide +kernel)) (z375Ok.routeTo (v:=(q88xRight.drop 0)) (code:=0x0c750251023b023702330231022b02260c6a0c68022504830c5f0c5d03f503f40c590c570c550c5303f302040481071307120c490c4701fd01d601c4070601c1070501bc0c4001ab01a1019507020192018c018a01880186017a01780c3e08fb06ff06fd015e015a0c3c06f306f20c390c370c350c3306eb06e906e2014b06e006de06dc06da06d806d6014906d4014606d306d206d1013801360c280c260c240c220c2001330c1e012c047b06cc0c1c06c90113011106c4047a0c1a03ec03eb0c120c100c0e0c0c0c080c060c04047604750c0108d308d208d00bfc0bfb0bfa010e06b70bf80bf706b406b206b006ae06ac010508c90bf10bef06aa06a906a606a4010006a206a000fe00fc00fa00f8069e00f400f20be80be60be40be20be00bde0bdc0bda0bd80bd60bd40bd20bd00bce00dc0473069a08bf069800d10694069203e603e5068f0bc90bc70bc5046e08b708b50bc30bc10bbf0bbd03e303e103de08b20bba0bb50baf0bad0bab0baa06890688068608a50ba20ba00b9e06850b9c068200cc00ca00c800c600c4067f00c200c0067d067b00be00bc00ba00b800b600b50b990b970b950b930b900b8e0b8c0b8a0b8800b40b860b840b820b800b7e0b7c0b7a0b790b7606740b74009f0673067204e204e10670066e066c04d203db06690b6c0b6a046704660b670b6606610b630b610b5f0b5d06600b5b08720b580b560b540b520b50009a0b4d0b4c0b4a0b480b460b440b420b400b3e0b3c0b3a0b380b360b340b320b300b2d0b2b0b290b270b25065b008a00880b23008600840082008004630461065803d503d2045d0b1b0b190b140857045c0b110655085306540b0e0b0c0b0a085108500b060b05007e0b0306520afe06510afc0afa0af80af60af406500af20af00aee0aec0aea0ae80ae60ae40ae20ae00ade0adc0ada0ad80ad60ad40ad20ad00ace03cc0acc0aca0ac80ac60ac40ac20ac00abe0abc0aba0ab80ab60ab40ab200700ab00aaf0aad0aab0aa90aa70aa60aa40aa2005f005d005b0aa10a9f0645083704570a9906430a960a910a8d083304500a8c06380a890a870a850a83063706360a800a7e0a7c0a7a0a7806340a7606330a7303c30a6e0a6c03b70a6a0a680a660a640a620a600a5e062a0a5b0a5903b203b10a560a540a520a500a4e0a4c0a4a0a4803ad0a4506240a420a40004b0a3f0a3d06220a3b06210a390a380a360a340a330a310a30061d0a2d08250a2b08240a2a0a28061b0a25061a0a230a220a200a1f06190a1d0618044a0a1c) (by decide +kernel) (by decide +kernel))
def z389 : Cubes := (q97xInput.drop 196)
theorem z389Ok : Cover pMidFive .small 283 z389 :=
  (q97xDone.slice (offset:=196) (m:=283) (by decide +kernel)).apply (z375Ok.routeTo (v:=(q97xLeft.drop 196)) (code:=0x025c025a07360734025902570731072f072d024c072a024b0249023f023d0727072502350c6e0c600c5101fb090301da01d901cf01b508fd01af01ae06fb06fa06f906f806f706f606f506f4015508f706f006ef0150014f014e013406c806c706c606c50c180c1708e008df0c0906bb010f010a0bf208c400ee00eb00e900e800e400e300e10bcc0bca08ba08b30bbb00d008a2089f089d089b0b910898089600b100b008930b7700af00ab00aa00a4088f088e088d088c088b088a04d30b6d066b06620870086d086b086a00970096009400920091008c086308600b210b200656084d0b00084708450844007b007a007900760075083f03ca083e007400730072006b083c083a00590a9d0a9c064406400a92063c063b063a082f0a710a6f082d03c206300057005603bf03be03ba03b9005503b503b403b30054005200510625004f004d004c004608210a270a26081f06160615060e0a0c0a0b0a0a081503a303a103a003990397080e002a0807080309e105f605f309de05f005e907f809da0389038809ce037e037d001d037207ec036d07e807e60012001107dc05bd05bc05b405b2035d035a035905a7059e035407c307c1098507ac097709760320031f031e031d0318031705790313096102f602f402f302f102ee02ec0562055f02eb0955078302d704cd0782078104d802cb0548053e02c502c002bf0937029a02930292028c0527052202800760027e027b027a02760757026f026e026d0494026c074e050e074c074a07480264074609250741073f) (by decide +kernel) (by decide +kernel)) (z375Ok.routeTo (v:=(q97xRight.drop 196)) (code:=0x0738025b073707350733025807320730072e072c072b0729024a0240023e072807260724022d048404820711047f01db070901d001b608fe01b00c7901680167016601650164016301620161015608f8047d047c015106e406e308e70120011d011a0119047903ee0478047703e906bc06ba06ab047408c508c300ec00ea0c780c7708c200e20471047003e4046d046c068a08a308a0089e089c089a089908970895067708940892089100ac067508900c76009c04e604e504e404e304de0469046804640871086e086c0b2e065d08690095009308680867086403d60b22045f045e084e06530848084603cd0843064e064d08420841084003cb064b064a064906480647083d083b0646045904580455083608350453045204510830044f0a70044e063103c103c0062f062e062d03bb062c03b8062b062906280627062603af03ae0050004e082708260822044d044c044b081c081b04470446081704450444081103a20600039a0810080f080a0808080404430442044107fe07fd07fb0440043e05e007f407f307f107ef037707ee07ed07ea043b07e709a807de07dd0438043704330430035e05ac07cc07cb07c707c607c407c2042904270425042407ab07a7058107a507a407a2079f079e041e078d02f5078c056e078b0788041804140785055905580550054f04120411054e0780040f077c077902c107740408076c0769076807660406040407620761075f051f051e04f004000511075607550754051003ff03fe03fd050c0749050b074703fa09200740) (by decide +kernel) (by decide +kernel))
def z390 : Cubes := (q101xInput.drop 441)
theorem z390Ok : Cover pMidFive .small 3 z390 :=
  (q101xDone.slice (offset:=441) (m:=3) (by decide +kernel)).apply (z375Ok.routeTo (v:=(q101xLeft.drop 441)) (code:=0x0254021804f6) (by decide +kernel) (by decide +kernel)) (z375Ok.routeTo (v:=(q101xRight.drop 441)) (code:=0x0255023c04f7) (by decide +kernel) (by decide +kernel))
def z391 : Cubes := z376.append 223 z377
theorem z391Ok : Cover pMidFive .small 456 z391 :=
  z376Ok.append z377Ok
def z392 : Cubes := z378.append 84 z379
theorem z392Ok : Cover pMidFive .small 186 z392 :=
  z378Ok.append z379Ok
def z393 : Cubes := z380.append 88 z381
theorem z393Ok : Cover pMidFive .small 150 z393 :=
  z380Ok.append z381Ok
def z394 : Cubes := z382.append 24 z383
theorem z394Ok : Cover pMidFive .small 35 z394 :=
  z382Ok.append z383Ok
def z395 : Cubes := z384.append 1 z385
theorem z395Ok : Cover pMidFive .small 68 z395 :=
  z384Ok.append z385Ok
def z396 : Cubes := z386.append 424 z387
theorem z396Ok : Cover pMidFive .small 786 z396 :=
  z386Ok.append z387Ok
def z397 : Cubes := z388.append 461 z389
theorem z397Ok : Cover pMidFive .small 744 z397 :=
  z388Ok.append z389Ok
def z398 : Cubes := z391.append 456 z392
theorem z398Ok : Cover pMidFive .small 642 z398 :=
  z391Ok.append z392Ok
def z399 : Cubes := z393.append 150 z394
theorem z399Ok : Cover pMidFive .small 185 z399 :=
  z393Ok.append z394Ok
def z400 : Cubes := z395.append 68 z396
theorem z400Ok : Cover pMidFive .small 854 z400 :=
  z395Ok.append z396Ok
def z401 : Cubes := z397.append 744 z390
theorem z401Ok : Cover pMidFive .small 747 z401 :=
  z397Ok.append z390Ok
def z402 : Cubes := z398.append 642 z399
theorem z402Ok : Cover pMidFive .small 827 z402 :=
  z398Ok.append z399Ok
def z403 : Cubes := z400.append 854 z401
theorem z403Ok : Cover pMidFive .small 1601 z403 :=
  z400Ok.append z401Ok
def z404 : Cubes := z402.append 827 z403
theorem z404Ok : Cover pMidFive .small 2428 z404 :=
  z402Ok.append z403Ok
def z405 : Cubes := (q27xInput.drop 233)
theorem z405Ok : Cover pMidFive .small 23 z405 :=
  (q27xDone.slice (a:=233) (m:=23) (by decide +kernel)).cover
def z406 : Cubes := q28xInput
theorem z406Ok : Cover pMidFive .small 256 z406 :=
  q28xDone.cover
def z407 : Cubes := (q29xInput.drop 0)
theorem z407Ok : Cover pMidFive .small 50 z407 :=
  (q29xDone.slice (a:=0) (m:=50) (by decide +kernel)).cover
def z408 : Cubes := (q52xInput.drop 102)
theorem z408Ok : Cover pMidFive .small 103 z408 :=
  (q52xDone.slice (a:=102) (m:=103) (by decide +kernel)).cover
def z409 : Cubes := (q57xInput.drop 165)
theorem z409Ok : Cover pMidFive .small 78 z409 :=
  (q57xDone.slice (a:=165) (m:=78) (by decide +kernel)).cover
def z410 : Cubes := (q60xInput.drop 94)
theorem z410Ok : Cover pMidFive .small 39 z410 :=
  (q60xDone.slice (a:=94) (m:=39) (by decide +kernel)).cover
def z411 : Cubes := (q63xInput.drop 140)
theorem z411Ok : Cover pMidFive .small 24 z411 :=
  (q63xDone.slice (a:=140) (m:=24) (by decide +kernel)).cover
def z412 : Cubes := (q64xInput.drop 49)
theorem z412Ok : Cover pMidFive .small 3 z412 :=
  (q64xDone.slice (a:=49) (m:=3) (by decide +kernel)).cover
def z413 : Cubes := (q78xInput.drop 424)
theorem z413Ok : Cover pMidFive .small 88 z413 :=
  (q78xDone.slice (offset:=424) (m:=88) (by decide +kernel)).apply (z404Ok.routeTo (v:=(q78xLeft.drop 424)) (code:=0x021708820210020d05800209057c02030290028f05790578057705760575038c0571056e056c01fe056a01f801f40568056701f303380564056201ee030403180560055e02fb055801eb01e902fa02f902f5028e028d0376055201e005500878054f054e036901d70874054808720871054701d4033402ea02e802e6033102e30288034c0868034b053e0867086502860349053a0864053908630862086105380532052f0284085e052e052d03420527) (by decide +kernel) (by decide +kernel)) (z404Ok.routeTo (v:=(q78xRight.drop 424)) (code:=0x030e088302110396059b020a02050204057a058c0886058b058a058902280572087d056f056d022301fb01f9021203880387038605660565056301ef030503080561055f02fc0559033703350379037802f601e801e5055501e201e105510374087701df087501d8036705490873036601d601d5054502eb02e902e7054002e40354054201cc035301cb053d053b0330053f01ca086c01c9086b01c8086a02e50533085f02df086902e202e1052c0528) (by decide +kernel) (by decide +kernel))
def z414 : Cubes := q79xInput
theorem z414Ok : Cover pMidFive .small 512 z414 :=
  q79xDone.apply (z404Ok.routeTo (v:=q79xLeft) (code:=0x012a01290128083a04c10125012301210120011e011c04c004bf04be083904bc04b80837083604b70834083204b404b204b1011a01190118011301120110010e04aa082e082c010609510827082508230821094d0820081f081d081b081908170813048f00fd00fb00f900f7080f080e080c080a00f5048b00ee00ed08060485048400e800e400e302cb02ca094307fe07fc07fa07f507f307f107f007ee07ec07ea07e807e6093f046f07da07d800dc046b00d900d707d107cf07ce07cd07cb093b093900d000cc00ca00c400c207c100b600b400b307be07bc045e093302c202c107ba07b907b807b707b407b207b007af07ae093107ad07ac07ab07aa093007a807a607a507a407a207a0079f079d079c04480799079607950792079000ab00aa00a800a600a500a400a300a1009f009d092e078b092d078a0789092b0929078607850784078307820780077e077c0928077a0927092507790098009609220443009307780092044207770441008e008c008a0084091f091d091c091b03160434076a076507630761075e075c075b075907570082075507530751074f0915074c074a0748091307460911090f074504290743090d007e007c007a0076007400700741090c073d006b006900670065006302b8041d07330731072e072c072a0728072607250723071a07180716071407120710070e070c0903070a07090900070708fe006006fc06fa06f806f6005d00590054005208f608f506eb004b00490047041008f306e506e406e3040b06e208ed08ec06e102b106dd06dc06db06da06d906d706d508eb06d206d106d006cf06ce08e806cb08e708e608e508e408e208e006ca06c908de06c806c7040306c406c208dc06c108db06c006be08d908d808d606bc06bb06ba06b906b706b506b306b108d5004106b006ae06ac06ab06aa06a806a606a403ff003a003900350033003106a306a2069b069a003006980696069403fd002d06930692068e068c068a068806860682067a067908c603f703f6067506740673067203f2067003f1066e066c066a066803f0027702750274002500230273066406620660065e08c0065b065a03ec0656065402a708b9064306420640063e03e103e008b1063b08b00265026202a5062b08ad0628062606240015061d061b08ab03d7001008a8061103d5060e0260060508a5060208a3060005fe05fc05fb025e025d05f205f105f005ef05ed089f05eb03c502580257025502530251024c05e805e705e605e505de05dd05dc05db05d905d705d505d3000705d1000305cf05cd031f000002990298089c089a0243024005c005be089505b6089205b4023d023b03ad05b105af02380236023305ad05ab05a905a7031c05a6023105a205a0059d088e022d0594088b0592058e03a2058d039f02250221021d0219) (by decide +kernel) (by decide +kernel)) (z404Ok.routeTo (v:=q79xRight) (code:=0x012b0155015404c201270126012401220153011f011d050905080507050604bd04b90838050501450835083304b504b301430142014101400114013f0111010f04ab082f082d010708290828082608240822094e094c0493081e081c081a08180814049000fe00fc00fa00f80810094b080d080b00f600f000ef048a0807094a094900e900e501050950094f094407ff07fd07fb07f607f407f2094007ef07ed07eb07e907e707e5047007db07d900dd00db00da00d807d207d0093d093c07cc0469093a00d100cd00cb00c500c307c200b700b5045f047807bd094207bb045c045b047607f907f807f707b507b307b1046d093e0932045907e307e207e107e007a907a707df07de07a307a1092f079e07dd046c079a07d507d40793079100d500d400a900a7046a00d300d200a200a0009e07ca07c907c807c7092c0788092a078707c6093807c500c90781077f077d077b0937093609260924009900c809230095009407c400c100c00921009100bf008d008b00850920091e032f032e076e0435076b076607640762075f075d0916075a075800830756075407520750074e074d074b07490914074709120910090e008107440742007f007d007b007700750071006f073f073e006c006a006800660064027e041e07340732072f072d072b0729072709070724090507190717071507130711070f070d0904070b09020901070808ff006106fd06fb06f906f7005e005a0055005306ef06ee004d004c004a00480908042109060722072108f008ef04190720071f06e006de071e071d071c071b06d806d606d406d30706070508fd070406cd06cc08fc08fb08fa08f908e308e108df070307020701070006c606c506c308dd06ff08f806fe06bf08da06bd08d706f506f406f306f206b806b606b406b206f10058005706af06f00415041406a906a706a5003c00510050003600340032041206ea06e900450044069906970695002f002e002c08d0068f068d068b068906870683067b08c808c706780677067608c508c408c303f30671002b066f066d066b0669002802780276002700260024066508c106630661065f065d065c001f001e0657065503e808c9064408b30641063f026c08b2063d063c063a0266027208ae062c062a0629062706250016061e061c08ac0012001108ba0612061008b5026106460645060308a4060105ff063308af02680267063103dc0630062f05ee05ec089e0259062e0018025602540252024d062306220621062008aa061a0619061805da05d805d605d4000e0616000d05d005ce0320000105cc031e05c6089b0244024105c105bf05bd05b705b503ae023e023c05b305b205b002390237023405ae05ac05aa05a8031d031b023205a305a10890088f022e05950593088a0888022903a1022702260222021e021a) (by decide +kernel) (by decide +kernel))
def z415 : Cubes := (q80xInput.drop 0)
theorem z415Ok : Cover pMidFive .small 82 z415 :=
  (q80xDone.slice (offset:=0) (m:=82) (by decide +kernel)).apply (z404Ok.routeTo (v:=(q80xLeft.drop 0)) (code:=0x01ba01ad01ab01a201a0019e019b0199019701950191018f02d8051d085a0858096608570510018c018a018801860180017e017c017a01780176017401720170016e016c016a015c015a0158014e014c050b01490979085202d508510850084e084c084a096408480847084504f10843096304ea04e904e504de04dd0960084104d2013604cf04ce04cd0134083f083d083c013301320131012d095e04c5012c095d095b) (by decide +kernel) (by decide +kernel)) (z404Ok.routeTo (v:=(q80xRight.drop 0)) (code:=0x01c001ae01ac01a301a1019f019c019a01980196019201900281085b051c085905140513018e018d018b019d01870181017f017d017b01790177017501730171016f016d016b015d015b0159014f014d014b014a02d60856028008550854084f084d084b084904fb085308460189084408420183018204e60169050f096104d30167016601650164016301620840083e04ca01610160015f012e097a01570156083b095c) (by decide +kernel) (by decide +kernel))
def z416 : Cubes := (q88xInput.drop 461)
theorem z416Ok : Cover pMidFive .small 51 z416 :=
  (q88xDone.slice (offset:=461) (m:=51) (by decide +kernel)).apply (z404Ok.routeTo (v:=(q88xLeft.drop 461)) (code:=0x057b038e087e0573020001fa01f50339038001ec030202fd055b037d037c0336037a02f701e60556037502ef054c054b054a086f01d2036001d002ee035a035602ec01cd0355033303320351034f034d034a034705360534053002e0034502db052a02da033c) (by decide +kernel) (by decide +kernel)) (z404Ok.routeTo (v:=(q88xRight.drop 461)) (code:=0x0390038f0574038d038a038901f601f2038101ed030302fe055c055a087a01ea037b02f801e701e3055302f0054d0368028a087001d3036101d101cf035b035702ed01ce02890541086d03520350034e02870348053705350531033b034602dc052b033e033d) (by decide +kernel) (by decide +kernel))
def z417 : Cubes := (q89xInput.drop 0)
theorem z417Ok : Cover pMidFive .small 211 z417 :=
  (q89xDone.slice (offset:=0) (m:=211) (by decide +kernel)).apply (z404Ok.routeTo (v:=(q89xLeft.drop 0)) (code:=0x01c601c501c301c101bd0526052501b801b601b401b2097801b109750973052205210971096f096d01aa01a9051e01a701a501a401930968051805170515051101840147050004fc04f904f804f604f404f2013d0962013b04eb04e804e704e304e104d704d504cb04ba010c04ac0959095709550953010b010a010804a504a30496049400f102cd0489080504860947048200ea00e60945047f047b0941047100cf00ce07c30463046200bc00ba00b807bf045d045a045704550451044b044904460317043b043904380436043304320431042f09170760042a073a0425090a042304220420041f041b041a004606e802b608f208f1040f040d08ee02b2040708e90405003d08d308d2069c027d08cf08ce069008cd08cb03f903f8027c0022002108bf03eb08bc08bb08b80650064e03e6027103dd0263001708a902a1029f060f03d203d003ce03ca060608a208a10250024b024a05e40247000a000903bd03bc0002024505c905c7029603b5089708960893023a03ab089105a503a603a50230022b022a0887021f021b039a088403990215030b031a03190309020e0394039302060392) (by decide +kernel) (by decide +kernel)) (z404Ok.routeTo (v:=(q89xRight.drop 0)) (code:=0x01c7085d01c401c201be01bc01bb01b901b701b501b30524097709760974097b085c09720970096e096c0520051f01a801a6096b01940969051909670516051201850148050104fd04fa02d404f704f504f3013e013c02d2013a0139013804e404e204d804d604cc04bb02d102d0095a09580956095404a70952010904a604a40497049500f202ce0808048804870948048300eb00e709460480047c047504720468046702c8046402c700bd00bb00b900b2093407b6045804560452044c044a0447032b043c032702c00437076c0769076804300767042c042b02bb073904240909073707360735041c073008f4041102b706e706e602b5040e040802b306df08ea04060400069e069d08d102af069103fb02ad03fa08cc08ca0684068103ef03ee02aa08be0659065806520651064f03e703e503de026403db061502a202a003d403d303d108a603cb029b05fd05f703c2089d03c10249024803c003bf03be05df03b705cb05ca05c8029703b6089805c205b803ac023503a8029403a705a4059f022c059a03a00220021c039b088502180216021408810582030a020f039502080207087f) (by decide +kernel) (by decide +kernel))
def z418 : Cubes := (q97xInput.drop 479)
theorem z418Ok : Cover pMidFive .small 33 z418 :=
  (q97xDone.slice (offset:=479) (m:=33) (by decide +kernel)).apply (z404Ok.routeTo (v:=(q97xLeft.drop 479)) (code:=0x030703060301030002ff01e40377087901de01dd01dc01db01da01d902f402f302f202f1036a03640546086e035e035c05440358053c086002de02dd034103400529) (by decide +kernel) (by decide +kernel)) (z404Ok.routeTo (v:=(q97xRight.drop 479)) (code:=0x03830382037f037e055d0557028c055403730876037203710370036f036e036d036c036b028b036503630362035f035d03590543086602850344034302830282033f) (by decide +kernel) (by decide +kernel))
def z419 : Cubes := (q98xInput.drop 0)
theorem z419Ok : Cover pMidFive .small 235 z419 :=
  (q98xDone.slice (offset:=0) (m:=235) (by decide +kernel)).apply (z404Ok.routeTo (v:=(q98xLeft.drop 0)) (code:=0x01af096a051a09650168015e0151015001460144050204fe04ef04ed04ec04df04db04d90137013504d00130012f04c604c3011b011704b001160115010d082b082a04a204a0049e049c049a04980104010301020101010000ff048d00f400f30804080308020800047d04790477047300e200e100e000df00de00d600c700c607c00461046009350453044f044d00b100b000af00ae00ad00ac078c009b009a00970090008f043f043d0086077507740772043a07710770076f091a09190918076d042d008004260078027f0315031403130740006e006d03120311090b07380062005f005c005b0056004f004e040c0409004300420040003f003e003b003706a0069f03fc0685027b067e067c027903f4002a00290666002003ea08bd065303e403e3064b0649027003e2026f026e026d026a001d001c001b001a001906340269062d061f00140013000f03d60613060c08a7060a060803cf03cd03cc03c903c803c705f8025f025c03c6025b025a000c000b024f024e05e205e00008024600060005000403b3089905c3024203b103b0023f03af05b90310030f022f088d088c0597059603a40590058f022405860584039e039c030d030c02130581020c057e088003910202020101ff01fd01fc01f701f101f0) (by decide +kernel) (by decide +kernel)) (z404Ok.routeTo (v:=(q98xRight.drop 0)) (code:=0x052302d9051b02d7050e050d0152050c050a0504050304ff04f004ee02d304e004dc04da04d404d1095f04c904c804c704c404b60831083004af04ae04ad04a904a802cf04a1049f049d049b0499081608150492049108120811048e048c0809048100ec02cc0801047e047a02c90474046e07e407dc07d707d607d30466046502c602c502c402c304540450044e079b079807970794078f078e078d009c0445044404400776008900880087032d032c0773032a032903280326032502bf02be02bd042e042804270079007300720324032302bc073c073b0322032102ba02b90418041708f70416041306ed06ec02b4040a04040402040106ad08d403fe003806a102b002ae02ac0680067f067d027a03f5066708c202ab03ed02a902a803e902a6064d064c064a08b708b60648064708b4026b03df06390638063706360635063202a403da03d903d8061702a30614060d029e060b0609029d029c06070604029a05fa05f905f608a005f505f405f303c403c305ea05e905e305e105d203bb03ba03b903b803b405c505c403b2029505bc089405bb05ba03aa03a9059e059c059905980293059103a30889058805870585033a039d0398039705830292057f020b057d02910570038b056b087c087b056903850384) (by decide +kernel) (by decide +kernel))
def z420 : Cubes := (q101xInput.drop 444)
theorem z420Ok : Cover pMidFive .small 2 z420 :=
  (q101xDone.slice (offset:=444) (m:=2) (by decide +kernel)).apply (z404Ok.routeTo (v:=(q101xLeft.drop 444)) (code:=0x01b0043e) (by decide +kernel) (by decide +kernel)) (z404Ok.routeTo (v:=(q101xRight.drop 444)) (code:=0x01bf00be) (by decide +kernel) (by decide +kernel))
def z421 : Cubes := z405.append 23 z406
theorem z421Ok : Cover pMidFive .small 279 z421 :=
  z405Ok.append z406Ok
def z422 : Cubes := z407.append 50 z408
theorem z422Ok : Cover pMidFive .small 153 z422 :=
  z407Ok.append z408Ok
def z423 : Cubes := z409.append 78 z410
theorem z423Ok : Cover pMidFive .small 117 z423 :=
  z409Ok.append z410Ok
def z424 : Cubes := z411.append 24 z412
theorem z424Ok : Cover pMidFive .small 27 z424 :=
  z411Ok.append z412Ok
def z425 : Cubes := z413.append 88 z414
theorem z425Ok : Cover pMidFive .small 600 z425 :=
  z413Ok.append z414Ok
def z426 : Cubes := z415.append 82 z416
theorem z426Ok : Cover pMidFive .small 133 z426 :=
  z415Ok.append z416Ok
def z427 : Cubes := z417.append 211 z418
theorem z427Ok : Cover pMidFive .small 244 z427 :=
  z417Ok.append z418Ok
def z428 : Cubes := z419.append 235 z420
theorem z428Ok : Cover pMidFive .small 237 z428 :=
  z419Ok.append z420Ok
def z429 : Cubes := z421.append 279 z422
theorem z429Ok : Cover pMidFive .small 432 z429 :=
  z421Ok.append z422Ok
def z430 : Cubes := z423.append 117 z424
theorem z430Ok : Cover pMidFive .small 144 z430 :=
  z423Ok.append z424Ok
def z431 : Cubes := z425.append 600 z426
theorem z431Ok : Cover pMidFive .small 733 z431 :=
  z425Ok.append z426Ok
def z432 : Cubes := z427.append 244 z428
theorem z432Ok : Cover pMidFive .small 481 z432 :=
  z427Ok.append z428Ok
def z433 : Cubes := z429.append 432 z430
theorem z433Ok : Cover pMidFive .small 576 z433 :=
  z429Ok.append z430Ok
def z434 : Cubes := z431.append 733 z432
theorem z434Ok : Cover pMidFive .small 1214 z434 :=
  z431Ok.append z432Ok
def z435 : Cubes := z433.append 576 z434
theorem z435Ok : Cover pMidFive .small 1790 z435 :=
  z433Ok.append z434Ok
def z436 : Cubes := (q29xInput.drop 50)
theorem z436Ok : Cover pMidFive .small 206 z436 :=
  (q29xDone.slice (a:=50) (m:=206) (by decide +kernel)).cover
def z437 : Cubes := (q30xInput.drop 0)
theorem z437Ok : Cover pMidFive .small 37 z437 :=
  (q30xDone.slice (a:=0) (m:=37) (by decide +kernel)).cover
def z438 : Cubes := (q52xInput.drop 205)
theorem z438Ok : Cover pMidFive .small 51 z438 :=
  (q52xDone.slice (a:=205) (m:=51) (by decide +kernel)).cover
def z439 : Cubes := (q53xInput.drop 0)
theorem z439Ok : Cover pMidFive .small 1 z439 :=
  (q53xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z440 : Cubes := (q57xInput.drop 243)
theorem z440Ok : Cover pMidFive .small 13 z440 :=
  (q57xDone.slice (a:=243) (m:=13) (by decide +kernel)).cover
def z441 : Cubes := (q58xInput.drop 0)
theorem z441Ok : Cover pMidFive .small 32 z441 :=
  (q58xDone.slice (a:=0) (m:=32) (by decide +kernel)).cover
def z442 : Cubes := (q60xInput.drop 133)
theorem z442Ok : Cover pMidFive .small 34 z442 :=
  (q60xDone.slice (a:=133) (m:=34) (by decide +kernel)).cover
def z443 : Cubes := (q63xInput.drop 164)
theorem z443Ok : Cover pMidFive .small 24 z443 :=
  (q63xDone.slice (a:=164) (m:=24) (by decide +kernel)).cover
def z444 : Cubes := (q65xInput.drop 16)
theorem z444Ok : Cover pMidFive .small 1 z444 :=
  (q65xDone.slice (a:=16) (m:=1) (by decide +kernel)).cover
def z445 : Cubes := (q68xInput.drop 2)
theorem z445Ok : Cover pMidFive .small 2 z445 :=
  (q68xDone.slice (a:=2) (m:=2) (by decide +kernel)).cover
def z446 : Cubes := (q80xInput.drop 82)
theorem z446Ok : Cover pMidFive .small 261 z446 :=
  (q80xDone.slice (offset:=82) (m:=261) (by decide +kernel)).apply (z435Ok.routeTo (v:=(q80xLeft.drop 82)) (code:=0x01470145013f05ee05ed05eb05e905e705e5013401320130012e012c05df05d905d704e301280122011c011704df01130111010f04dd04d604d5010b010400fe00fa00f700ee01fa06f300ec04bd05c601f405c405c306e906e706e50492049100e300e000dc00da06e206e006de00d500d300cc05b705b506db05b306d306d106cf00c700c406cc00c100bf05a706ca045600ba00b805a406c206bf00b100ae06bc00a200a0059d059c06bb0599042f009c009b042b06b8042906b406b206b106af009300910090008d06a9008a00880086007c007a007800760074023b007206a2069c01e40585006303b6005f0690005c005a0058022105820581068d03ae057c0050004c02310220021f0685004301a901a80040021d0578057501da036e067e002c002a00290028067b00240335002201d905670678056306770675067100180316055f01d501d2055b055a0558066806660664065f065d000e01d001ce01cd000901ca06540650054a064c054905480648064606440547019f0640019405450543063f0542063d000102c1053a05390636053706310536022b05320530062d018401be062a0626017d062301770523022801bc01bb061c0292051f051e0174051c05190618061601700614023f02820613016201610512021405110225050f050e023e026f020e0509015b05080607020a0505026405fd05fb04fd0201014c04f801b405f501b0) (by decide +kernel) (by decide +kernel)) (z435Ok.routeTo (v:=(q80xRight.drop 82)) (code:=0x01480146014005ef014405ec05ea05e805e6013501330131012f012d05e005da05d8012a01290123011d0118011601140112011004e704e5012b04e4012700ff00fb00f800ef010c05ce00ed04be06f800e805c505cf06f706e806e600e500e400f900e100f600db06f206e106df00d600e905ba05b805b606dc05b406d406d206d000c800c506cd00c200c005a806cb05a6045400b906c806c306c000b200af06bd00a300a105aa05a906c9059a0598009d00b7042c06c5059606c106b306be06b000b0009200ad00aa06aa00a7008900a6007d007b007900770075023c007301ee069d01af0586006403b700600691005d005b00590222058b058a069b0587057d0051004d0061069406930686004401ae01ad0041021e057e05760574056f067f0049002b00480047057900420023003f0569056805650564056106760672001906700560055e066d055c030a05590669066706650660065e000f02ff065a000d000a0552066c0651054b0663065c0649065b06470645055401a106410195054605440659065806560007022e053b02c00637053806320630022c05330531052f018502bc062b0627017e062401780524022902a80176052d061b061a01830182052c051a062505180171061505260525061e01630219061d0226060c021a051002740273050b020f060b015c06090608020b05060153050305fc05f70202014d04f904fa04f104ef) (by decide +kernel) (by decide +kernel))
def z447 : Cubes := (q89xInput.drop 211)
theorem z447Ok : Cover pMidFive .small 220 z447 :=
  (q89xDone.slice (offset:=211) (m:=220) (by decide +kernel)).apply (z435Ok.routeTo (v:=(q89xLeft.drop 211)) (code:=0x0141013d013b013905e305e101380137013604e604e10126010d04db05d104d804d7010a010901070105010200fc00f400f200ea01f704b606ea049c049a06e304970495049300e200df00d801f100cf00cd0477047500cb00ca06da06d500bb045a04590457045501ef04520450043b043900ac00ab00a8059b06b9009e059701e901e604270420041e041c0400009406ae03fd03fb03f903f703ed03eb008e03ea03e903e7008c007e03dd03db03d906a406a3058e06a0058c03d803c303c1007003b9022301ac01dc03a203a0039a03980688038e00520385038403810683037f037c037b036b03690343002d0026056a067905660017066e01d3030b066a065701cb02f202f1055002ef0652054c01c5064d064a0642019b019a000501920541053f063b063900030002022f01c3053c06380633018c018a062e0188018702a602a40186062c01bf062906280621061f017b0179021b052102930619051b028e0285016b0611060f01690216060d0210050c02720270050a026d026c026a01590605015706030601020d05ff0208015401b5026502630261050105f904fb04f704f50200014905f60251025001ff05f305f104eb04ea) (by decide +kernel) (by decide +kernel)) (z435Ok.routeTo (v:=(q89xRight.drop 211)) (code:=0x014204e9013c013a05e405e206fd06fb04e805d604e204e0010e04dc04da04d905d004d404d301080106010304c400f500f300eb01f804b706eb06e4049b04990498049604940490048f00d906dd00d000ce05b9047605b2047405b006d600bc05ac05ab045805a501f004530451043c043a04340433043101ed06ba042e009a01ea01e704280421041f041d040103ff008f03fe03fc03fa03f803ee03ec06ad06ac06ab03e803e603de06a603dc03da06a5023a023906a10237069e03c403c203bb0697023201de01dd03a303a1039b039906890687038d0386057306840380057205710570036c036a067d002e0027056b033301d8066f055d01d401d1066b02f501cc0655055101c8054f02ee064f01c6064e064b0643019c02d600060193063e0540063c063a02c802c7000001c4053d02bf063402b5018b062f018901c102a702a502a3052e01c001bd02a0062206200296017a021c02950520051d028f01b90286051706120610016a0217060e0211050d023d0271015d01b7060a026b015a0606015806040602015606000209015501b605fe05040262025d05fa014b025904f60258014a025204f401b2024505f405f205f00240) (by decide +kernel) (by decide +kernel))
def z448 : Cubes := (q98xInput.drop 235)
theorem z448Ok : Cover pMidFive .small 277 z448 :=
  (q98xDone.slice (offset:=235) (m:=277) (by decide +kernel)).apply (z435Ok.routeTo (v:=(q98xLeft.drop 235)) (code:=0x03f303f103ef03e4008b03e10087008500830081007f06fc058d069f03d703d6058803d403d303d203d0058303cd03cb03c903c703c503bf007103bd03bc006f006d006b00690067006506960695069203b403b2005e03af068f068e0224068c0580057f03ac03ab03aa03a803a603a4039e039c068b0395039303910057005600550053004e01ab01aa038b03890046004505770382037d03790377037503730371036f036d06820366036403620360035e035c068103590357035503530351034f034d003e06800349003d0346056d003b003a0038003600350033003200310030002f033d056c033b002503380336002103320330032e032d032b067403280326032403230321031f031d002001a7001f001e001d001c001a031503130311030f00160014030c055603080306066206610555030101a601a401a20012001002fe02fc02fa0553000c02f6000b000802f0054d065302ec02ea02e802e602e402e202e002de02dc02da01a002d7019d0198019602d402d202d002ce02cc02ca000402c502c4023002c201910190018f02ba02b8018e018d053502b202b002af02ad02ab022d022a02a1029e01810180017f052b017c0298052802970227029401750173028d028b028902870172016f016d016c0281027f0515027c027b0167016501640218015f0215021302760212015e02680266020c015201510150014f014e020705f80206020502040203025702550253024e024c024a024804f204f002460243024201fe04ec) (by decide +kernel) (by decide +kernel)) (z435Ok.routeTo (v:=(q98xRight.drop 235)) (code:=0x03f403f203f003e503e303e203e003df00840082008006a80238023601e5058901e303d5069a058403d103cf03ce03cc03ca03c803c603c0069903be069803ba006e006c006a0068006603b8006201e203b503b303b103b002350234023301e101e001df03ad057b057a03a903a703a5039f039d0397039603940392068a0390038f0054004f004b004a038c038a0388038701db0383037e037a03780376037403720370056e03680367036503630361035f035d035b035a03580356035403520350034e034c034b034a034803470345003c03440039003703420034067c03410340033f033e067a033c033a03390337033401d70331032f0562032c032a032903270325067303220320031e031c031b031a031903180317001b01d6031403120310030e0015030d0557030903070305030403030302030001a501a30013001101cf02fd02fb02f902f802f702f402f301c9054e01c702ed02eb02e902e702e502e302e102df02dd02db02d902d8019e0199019702d502d302d102cf02cd02cb02c902c6053e02c301c202be063502bd02bb02b902b702b602b402b302b1053402ae02ac02aa02a902a2029f029d029c029b029a0299052a05290527052201ba0291029001b8028c028a028806170284016e028305160280027e027d051401680166027a016005130279027802770275026e0269026705070260025f025e0502050004ff04fe04fc025c025b025a01b302560254024f024d024b024904f3024701b1024404ee04ed0241) (by decide +kernel) (by decide +kernel))
def z449 : Cubes := (q99xInput.drop 0)
theorem z449Ok : Cover pMidFive .small 135 z449 :=
  (q99xDone.slice (offset:=0) (m:=135) (by decide +kernel)).apply (z435Ok.routeTo (v:=(q99xLeft.drop 0)) (code:=0x05dd05db06fa01240120011e011b0119011505d405d204d104cf04cd010104ca04c8010004c600fd06f506f400f100f004c001f904bc05cd04b904b805cc05cb04b405c804b306ef04b106ed04af05c205c105c006ec04ac05bd04aa04a804a604a404a304a1049f00e700e600de00dd048b048905bb0486048404820480047e047c00d700d400d200d104730471047006d705af046e046c046a0468046600c9046300c60460045e045d00c300be00bd06c7044f06c6044c05a1044a044805a004450443044100b600b4043e00b304370435059e00a900a40430042d042a042504230422041a059306b70418041706b50591041404120410040e040d040b040900990098009700960403009503f5) (by decide +kernel) (by decide +kernel)) (z435Ok.routeTo (v:=(q99xRight.drop 0)) (code:=0x05de05dc01fd01250121011f05d5011a04de06f905d304d204d004ce04cc04cb04c904c706f604c501fc01fb04c304c204c104bf06f104bb04ba06f001f604b505ca05c905c704b206ee01f504b001f301f204ae05bf04ad05be04ab04a904a704a505bc04a204a0049e049d048e048d048c048a04880487048504830481047f047d047b047a0479047805b1047206d906d8046f05ae046d046b046904670465046404620461045f06ce05ad045c045b05a305a2044e044d044b06c404490447044604440442044000b5043f043d04380436059f043200a501ec01eb01e8042604240595041b05940419059206b604160415059004130411040f058f040c040a04080407040604050404040203f6) (by decide +kernel) (by decide +kernel))
def z450 : Cubes := (q101xInput.drop 446)
theorem z450Ok : Cover pMidFive .small 2 z450 :=
  (q101xDone.slice (offset:=446) (m:=2) (by decide +kernel)).apply (z435Ok.routeTo (v:=(q101xLeft.drop 446)) (code:=0x013e06a7) (by decide +kernel) (by decide +kernel)) (z435Ok.routeTo (v:=(q101xRight.drop 446)) (code:=0x0143009f) (by decide +kernel) (by decide +kernel))
def z451 : Cubes := z436.append 206 z437
theorem z451Ok : Cover pMidFive .small 243 z451 :=
  z436Ok.append z437Ok
def z452 : Cubes := z438.append 51 z439
theorem z452Ok : Cover pMidFive .small 52 z452 :=
  z438Ok.append z439Ok
def z453 : Cubes := z440.append 13 z441
theorem z453Ok : Cover pMidFive .small 45 z453 :=
  z440Ok.append z441Ok
def z454 : Cubes := z442.append 34 z443
theorem z454Ok : Cover pMidFive .small 58 z454 :=
  z442Ok.append z443Ok
def z455 : Cubes := z444.append 1 z445
theorem z455Ok : Cover pMidFive .small 3 z455 :=
  z444Ok.append z445Ok
def z456 : Cubes := z446.append 261 z447
theorem z456Ok : Cover pMidFive .small 481 z456 :=
  z446Ok.append z447Ok
def z457 : Cubes := z448.append 277 z449
theorem z457Ok : Cover pMidFive .small 412 z457 :=
  z448Ok.append z449Ok
def z458 : Cubes := z451.append 243 z452
theorem z458Ok : Cover pMidFive .small 295 z458 :=
  z451Ok.append z452Ok
def z459 : Cubes := z453.append 45 z454
theorem z459Ok : Cover pMidFive .small 103 z459 :=
  z453Ok.append z454Ok
def z460 : Cubes := z455.append 3 z456
theorem z460Ok : Cover pMidFive .small 484 z460 :=
  z455Ok.append z456Ok
def z461 : Cubes := z457.append 412 z450
theorem z461Ok : Cover pMidFive .small 414 z461 :=
  z457Ok.append z450Ok
def z462 : Cubes := z458.append 295 z459
theorem z462Ok : Cover pMidFive .small 398 z462 :=
  z458Ok.append z459Ok
def z463 : Cubes := z460.append 484 z461
theorem z463Ok : Cover pMidFive .small 898 z463 :=
  z460Ok.append z461Ok
def z464 : Cubes := z462.append 398 z463
theorem z464Ok : Cover pMidFive .small 1296 z464 :=
  z462Ok.append z463Ok
def z465 : Cubes := (q30xInput.drop 37)
theorem z465Ok : Cover pMidFive .small 118 z465 :=
  (q30xDone.slice (a:=37) (m:=118) (by decide +kernel)).cover
def z466 : Cubes := (q53xInput.drop 1)
theorem z466Ok : Cover pMidFive .small 13 z466 :=
  (q53xDone.slice (a:=1) (m:=13) (by decide +kernel)).cover
def z467 : Cubes := (q58xInput.drop 32)
theorem z467Ok : Cover pMidFive .small 42 z467 :=
  (q58xDone.slice (a:=32) (m:=42) (by decide +kernel)).cover
def z468 : Cubes := (q60xInput.drop 167)
theorem z468Ok : Cover pMidFive .small 34 z468 :=
  (q60xDone.slice (a:=167) (m:=34) (by decide +kernel)).cover
def z469 : Cubes := (q63xInput.drop 188)
theorem z469Ok : Cover pMidFive .small 18 z469 :=
  (q63xDone.slice (a:=188) (m:=18) (by decide +kernel)).cover
def z470 : Cubes := (q68xInput.drop 4)
theorem z470Ok : Cover pMidFive .small 1 z470 :=
  (q68xDone.slice (a:=4) (m:=1) (by decide +kernel)).cover
def z471 : Cubes := (q80xInput.drop 343)
theorem z471Ok : Cover pMidFive .small 146 z471 :=
  (q80xDone.slice (offset:=343) (m:=146) (by decide +kernel)).apply (z464Ok.routeTo (v:=(q80xLeft.drop 343)) (code:=0x00f103710293050f00e800e6028f028e036c036a0369028c00de00da00d8028b028a00d500d200cb00c700c500c300c100bf00bd00bb00ae036503640361035f035d035c00a500a40151035604ed04e504e00269034f009300850345014c03410340033b006f023f023e03330063032c049a03230321031f031e0059005700500319047a0049004400420457045501420215003b003a00390038017301720171012602080027002502f9016d02f301ef011e011d011c01e601e503df00090008018502eb02e901e0011601140112011002e00184017f000101350133013201c701c601c4010901c20107010602c701be016702c503a603a50104010202c202bf01ab01aa015e015d015b02b702b400f500f400f3029e029c019203760191029a02980296) (by decide +kernel) (by decide +kernel)) (z464Ok.routeTo (v:=(q80xRight.drop 343)) (code:=0x00f2029400ef00ee00e900e702900370036d036b00e000df00e500db00d900d700d600e400e300e200c800c600c400c200c000be00bc00af027c028703680360035e027700b300b2027204ef04ee04e6026a04df035000a000860346025c034803470344007002400334033e0077032d049b0324032203200231006e00580051031a018d004a045f0043021704560476022200480047004600450458030f021a030e0305002800260413016e01fa01f900170016012101f300130010000a000f000e03dc02ea02e8011701150113011102e100050180000202d901ce02d202d801cc010f010e03be010b010a02d30000016802ce01b601b50105010301b402c800fa0165015f0176015c02b802b500f602a9019502a2029d0378037702a0029f03720297) (by decide +kernel) (by decide +kernel))
def z472 : Cubes := (q89xInput.drop 431)
theorem z472Ok : Cover pMidFive .small 81 z472 :=
  (q89xDone.slice (offset:=431) (m:=81) (by decide +kernel)).apply (z464Ok.routeTo (v:=(q89xLeft.drop 431)) (code:=0x017e016903bf03bd03bb03b903b703b503b4017d017c017a013001c301c103b003ae03ad03ab03aa02c901bc0178016601bb03a701b7012c03a403a203a103a00100039e039d00fd00fb01ad039c039a02bd03980397039502bb03920163016101a8039101a7016002b901a301a2015a019e038c02b002ad038b01580155012802a7038901980387038501970382038002a1037f037d018f029b037b037903740373) (by decide +kernel) (by decide +kernel)) (z464Ok.routeTo (v:=(q89xRight.drop 431)) (code:=0x01cf016a03c001c903bc03ba03b803b602d401c803b3017b013102cd02cb03b103af01bf03ac02ca03a901bd03a80177012f01ba01b8012d02c103a301b301b20101039f01af00fe00fc01ae01ac039b02be039902bc0396039403930164016201a902ba039001a6038f01a402b601a102b3038d019d02ae02ab019c0156012902a8038a01990388038603840383038101940193037e01900127037c037a03750299) (by decide +kernel) (by decide +kernel))
def z473 : Cubes := (q90xInput.drop 0)
theorem z473Ok : Cover pMidFive .small 283 z473 :=
  (q90xDone.slice (offset:=0) (m:=283) (by decide +kernel)).apply (z464Ok.routeTo (v:=(q90xLeft.drop 0)) (code:=0x00ec00ea00e1036e00dc00d100cf00c900b9050c028500b802820508050600b0027d00aa00a800a6027b050303620279050104ff04fd027604fa00a1035904f804f6009f0271009d018e014f026f04f204f004eb04e9026e026c04e704e204e104dd04db04d904d8026604d60095009104d404d2026104cf04cd025f025e025d04c9008d008b0088025a025804c704c504c404c204c002560255025404bc0082008104ba025204b60078024f024d024b014a04b5033c04b304b104af04ad0249024804a904a70076007504a504a30244006900670148024104a1023d006600640332049f0145032f049d04980496049404920238023702360235048c048a048800610060005f005d03290486048404820230022d047e047c00520229050e0227004e004d03180317031503140478047404720470046e046c046a04680466046302210460021f021e045c003f003e04590143021604530451044f044d044b0449044704460213044200370210020f043f020d020c003201750174043d0207043c0302043b043904370435043404320430042e042c042a04280426042402050421041f0030041c0419041704150204012302000411040f00220020001f001d001c001b0019040d040b04090407040504030401040003fe03fc03fa03f903f7001203f5001101f201f103f301ed01eb03f003ee03ec01e903e903e703e603e403e202f101e401e303de02ed01df03d903d801dd03d701da03d503d302e603d003cd03cb01d401d203c903c703c602de03c40183018203c2) (by decide +kernel) (by decide +kernel)) (z464Ok.routeTo (v:=(q90xRight.drop 0)) (code:=0x00ed00eb036f028d00dd028900d000ca00ba050d0286050b050a0509050700b1027e00ab00a900a7015305040363027a0502050004fe04fc04fb00a2035a04f904f7027304f5009e04f40150035704f304f104ec04ea04e8026d026b04e3035504de04dc04da0268026704d70263009204d504d304d104d004ce026004cc04cb04ca008e008c034a025b025904c804c6034304c304c1025704bf04be04bd0083025304bb04b904b70079033f024e024c014b024a033d04b404b204b004ae04ac04ab04aa04a80247024604a6024504a20243006801490242033504a0023c00650062023a01460330049e049904970495049304910490048f048e048d048b0489023402330232005e005c04870485048304810480047f047d022b022a047b0228004f0226004c018c018904790224047504730471046f046d046b046904670464046204610220045e045d0040021b045a0144030d045404520450044e044c044a0448030804440443021202110441044000340033020b003101870140013f030403030301043a04380436020604330431042f042d042b042904270425042304220420041e041d041a0418041602fb012404140412041001ff002101fe001e01fd040e001a02f7040c01f7040804060404040201f603ff03fd03fb01f403f802f603f603f4013b02f401f002f201ec03f103ef03ed01ea03ea03e801e703e503e303e103e002f002ee013703db03da01de02e701dc01db03d603d403d203d103ce03cc01d501d303ca03c801d102df03c501d003c302da) (by decide +kernel) (by decide +kernel))
def z474 : Cubes := (q99xInput.drop 135)
theorem z474Ok : Cover pMidFive .small 136 z474 :=
  (q99xDone.slice (offset:=135) (m:=136) (by decide +kernel)).apply (z464Ok.routeTo (v:=(q99xLeft.drop 135)) (code:=0x00f0029100d300cd00cc02840283036600b500b4027f05050278027500a3035804e403530351009b009a0098009700960094008f0089034b008702510080007e007d007b03390338007400720071006c006a023b0239032e032a03270325005b005a022c00550053031b0225031604770312004b0465021d00410218030b0309003c0445021400360035020a020902ff02fd041b002f0125002e002d002b002901220170016f01fc02f801fb01f800180120016c02f503f2011f000d011b016b02ef01e203dd01e101d803cf011a011901180007000602dc0181000301cd03c101ca010d010c01c502cf03b20108017901b902c301b100ff01a5038e019f00f900f800f701590157019a02a502a30154) (by decide +kernel) (by decide +kernel)) (z464Ok.routeTo (v:=(q99xRight.drop 135)) (code:=0x0295029200d400ce028800b700b603670281028000ad00ac0152035b02740270014e035403520265034e00990264034d0262034c008a014d034904b80250007f0342007c033a04a4033700730336006d006b03310147049c032b03280326022f022e031d00560054031c018b018a0223031303110310045b021c0219030c030a003d03070306043e020e01880141030002fe02fc02030202020102fa002c002a002400230186013e013d013c040a01f500150014013a01ee03eb01e8000c000b0139013802ec013601d901d702e502e401d602e302e202dd000402db013401cb02d702d602d502d102d002cc01c002c602c4012e02c001b0012b012a01a002b202b102af02ac02aa019b02a602a40196) (by decide +kernel) (by decide +kernel))
def z475 : Cubes := (q101xInput.drop 448)
theorem z475Ok : Cover pMidFive .small 2 z475 :=
  (q101xDone.slice (offset:=448) (m:=2) (by decide +kernel)).apply (z464Ok.routeTo (v:=(q101xLeft.drop 448)) (code:=0x0090007a) (by decide +kernel) (by decide +kernel)) (z464Ok.routeTo (v:=(q101xRight.drop 448)) (code:=0x009c0084) (by decide +kernel) (by decide +kernel))
def z476 : Cubes := z465.append 118 z466
theorem z476Ok : Cover pMidFive .small 131 z476 :=
  z465Ok.append z466Ok
def z477 : Cubes := z467.append 42 z468
theorem z477Ok : Cover pMidFive .small 76 z477 :=
  z467Ok.append z468Ok
def z478 : Cubes := z469.append 18 z470
theorem z478Ok : Cover pMidFive .small 19 z478 :=
  z469Ok.append z470Ok
def z479 : Cubes := z471.append 146 z472
theorem z479Ok : Cover pMidFive .small 227 z479 :=
  z471Ok.append z472Ok
def z480 : Cubes := z473.append 283 z474
theorem z480Ok : Cover pMidFive .small 419 z480 :=
  z473Ok.append z474Ok
def z481 : Cubes := z476.append 131 z477
theorem z481Ok : Cover pMidFive .small 207 z481 :=
  z476Ok.append z477Ok
def z482 : Cubes := z478.append 19 z479
theorem z482Ok : Cover pMidFive .small 246 z482 :=
  z478Ok.append z479Ok
def z483 : Cubes := z480.append 419 z475
theorem z483Ok : Cover pMidFive .small 421 z483 :=
  z480Ok.append z475Ok
def z484 : Cubes := z481.append 207 z482
theorem z484Ok : Cover pMidFive .small 453 z484 :=
  z481Ok.append z482Ok
def z485 : Cubes := z484.append 453 z483
theorem z485Ok : Cover pMidFive .small 874 z485 :=
  z484Ok.append z483Ok
def z486 : Cubes := (q30xInput.drop 155)
theorem z486Ok : Cover pMidFive .small 80 z486 :=
  (q30xDone.slice (a:=155) (m:=80) (by decide +kernel)).cover
def z487 : Cubes := (q53xInput.drop 14)
theorem z487Ok : Cover pMidFive .small 1 z487 :=
  (q53xDone.slice (a:=14) (m:=1) (by decide +kernel)).cover
def z488 : Cubes := (q58xInput.drop 74)
theorem z488Ok : Cover pMidFive .small 23 z488 :=
  (q58xDone.slice (a:=74) (m:=23) (by decide +kernel)).cover
def z489 : Cubes := (q60xInput.drop 201)
theorem z489Ok : Cover pMidFive .small 6 z489 :=
  (q60xDone.slice (a:=201) (m:=6) (by decide +kernel)).cover
def z490 : Cubes := (q63xInput.drop 206)
theorem z490Ok : Cover pMidFive .small 3 z490 :=
  (q63xDone.slice (a:=206) (m:=3) (by decide +kernel)).cover
def z491 : Cubes := (q65xInput.drop 17)
theorem z491Ok : Cover pMidFive .small 3 z491 :=
  (q65xDone.slice (a:=17) (m:=3) (by decide +kernel)).cover
def z492 : Cubes := (q68xInput.drop 5)
theorem z492Ok : Cover pMidFive .small 1 z492 :=
  (q68xDone.slice (a:=5) (m:=1) (by decide +kernel)).cover
def z493 : Cubes := (q80xInput.drop 489)
theorem z493Ok : Cover pMidFive .small 23 z493 :=
  (q80xDone.slice (offset:=489) (m:=23) (by decide +kernel)).apply (z485Ok.routeTo (v:=(q80xLeft.drop 489)) (code:=0x019901970195008c01920190008a008900880076018402e302e201830182018102e10180017f017e017d02e00178) (by decide +kernel) (by decide +kernel)) (z485Ok.routeTo (v:=(q80xRight.drop 489)) (code:=0x019a0198019601940193019102eb018e018d0077018c02e8018b02e7018a02e6018902e50188018702e40186017c) (by decide +kernel) (by decide +kernel))
def z494 : Cubes := (q81xInput.drop 0)
theorem z494Ok : Cover pMidFive .small 229 z494 :=
  (q81xDone.slice (offset:=0) (m:=229) (by decide +kernel)).apply (z485Ok.routeTo (v:=(q81xLeft.drop 0)) (code:=0x0074006f006202de016f005f005e005d005c005b005a005900560055005302dc01660165036502da02d9036302d8004d015e015d015a02cc02ca02c9015402c702c602c502c402c3035a0041035902c20040003f02c002bf02be02b702b502b302b002ae02ac03550353035102aa034f02a602a402a202a1029f029d029c028a0289028602840283028202810280027f027e027d027c0345027a0344034302790342034101410340033f0030027302720270026f033d033c02690267026502630261033b025e03390259025703370255013503360334002703330022024c001b012e012d023502340233032902320230022f022e0327022d022c001300110010000f03220222021f0320021c021a02190217021502130211020f020d031d0208031a0318011f020500cd01ff01fe000b000900cb00c801ed030d01ec01eb030c01ea01e901e801e701e601e5030b01e401e3030a0309030801e201e101e0000501df01de011500c200c101d901d701d501d301d10302030002ff02fd01ce010b010a01cb01c901c801c602fa00d400ba0092010502f402f3007c02f201b601b501b402f101b301b201b101b002f001af01ae01ad00b7008f01ab01aa01a902ed02ec01a201a0019d019b) (by decide +kernel) (by decide +kernel)) (z485Ok.routeTo (v:=(q81xRight.drop 0)) (code:=0x00750070006302df006d0060006a0069006800670066006500570064005402dd0050004f01620161004e036401600058004900480047004202d602d502d4036002d302d2035f02d1035e004502d001580044004302c102cf02ce02b802b602b402b102af02ad035603540352035002a902a702a502a3034e02a0029e034c029b029a0299029802970296029502940293029202910290028e028d034a0349028c0348034700380346036800360274013e0271013d026e026b026a02680266026402620260025f033a025a02580338025601360254033500280251002300e0001c02490330024802470246024502440242032e02410131023f023e0014001900180017023803210220021e021d021b031f02180216021402120210020e0209031c031b03190207020600ce0200000d000c000a022300c90313031201fd01fc031101fb01fa01f901f801f701f601f501f401f30310030f030e01f201f101f0000701ef01ee000600c700c601da01d801d601d401d20303030101d002fe01cf01cd000101cc01ca02fc01c702fb00d500bb01c502f902f801c2007d02f701c101c002f602f501bf01be01bd01bc01bb01ba01b900d300b901ac00fa02ef02ee01a501a401a301a1019e019c) (by decide +kernel) (by decide +kernel))
def z495 : Cubes := (q90xInput.drop 283)
theorem z495Ok : Cover pMidFive .small 105 z495 :=
  (q90xDone.slice (offset:=283) (m:=105) (by decide +kernel)).apply (z485Ok.routeTo (v:=(q90xLeft.drop 283)) (code:=0x00720071006e006b01710061016c005200510163004600ac0361035c0156035b0152015002bc02b9014d00a90357014a003d003c003b00a6003900a501450035028701420275013f026c013b002c025b013901370026024d00df024302400130001e032b009f012b0231032500160015012702240221020c020a0120031600dd011e00cc0314011c011a011700c50004000300d900bf01dd03060304011000d700bc01c30093010100b600b500b300f800f6019f00f200b200b100b000af00ad00ee02ea018500eb00e90179017600e40174) (by decide +kernel) (by decide +kernel)) (z485Ok.routeTo (v:=(q90xRight.drop 283)) (code:=0x007301730367006c0172016e016d016702db0164015902d70362035d02cb00ab01530151035802ba014e00aa014c014b014802a80369034b0146028f00a4028800a3028500a20140026d013c002d002b013a0138013400210332032f032d023d012f032c00a0023603280326012a01290128000e0099031e020b012103170008031500dc0098011d011b011800da01160114011300c00097030701120111010900bd01c40094010200d100d000b400f900f700f400f300f100cf00f000ef00ae018f0078008b00ec00ea00e1017700e50175) (by decide +kernel) (by decide +kernel))
def z496 : Cubes := (q99xInput.drop 271)
theorem z496Ok : Cover pMidFive .small 80 z496 :=
  (q99xDone.slice (offset:=271) (m:=80) (by decide +kernel)).apply (z485Ok.routeTo (v:=(q99xLeft.drop 271)) (code:=0x0170016a0168004b004a015b02cd02c802bd02bb02b202ab034d003a003701430034027700320031033e002f002e0029025201330025002401320331024a023b023a001a032a012c022a0228032403230226001201260124012301220203020100ca008200c400c301dc030500810080007f007e00be00d601070106010401030100007b007a00fc007900b800f501a701a602e9017a00e800e700e600e300e2) (by decide +kernel) (by decide +kernel)) (z485Ok.routeTo (v:=(q99xRight.drop 271)) (code:=0x0366016b0169004c015f015c01570155014f003e00a8014900a70147028b0144027b02780033027600a1025d025c002a02530250024f024e0020001f024b023c001d02390237009e022b0229009d009c0227022500de0125009b009a0204020200db0119000200d8009601db010f010e010d010c0000010800950091009001b801b700ff00fe00fd00fb00d2008e01a8008d00ed017b00870086008500840083) (by decide +kernel) (by decide +kernel))
def z497 : Cubes := z486.append 80 z487
theorem z497Ok : Cover pMidFive .small 81 z497 :=
  z486Ok.append z487Ok
def z498 : Cubes := z488.append 23 z489
theorem z498Ok : Cover pMidFive .small 29 z498 :=
  z488Ok.append z489Ok
def z499 : Cubes := z490.append 3 z491
theorem z499Ok : Cover pMidFive .small 6 z499 :=
  z490Ok.append z491Ok
def z500 : Cubes := z492.append 1 z493
theorem z500Ok : Cover pMidFive .small 24 z500 :=
  z492Ok.append z493Ok
def z501 : Cubes := z494.append 229 z495
theorem z501Ok : Cover pMidFive .small 334 z501 :=
  z494Ok.append z495Ok
def z502 : Cubes := z497.append 81 z498
theorem z502Ok : Cover pMidFive .small 110 z502 :=
  z497Ok.append z498Ok
def z503 : Cubes := z499.append 6 z500
theorem z503Ok : Cover pMidFive .small 30 z503 :=
  z499Ok.append z500Ok
def z504 : Cubes := z501.append 334 z496
theorem z504Ok : Cover pMidFive .small 414 z504 :=
  z501Ok.append z496Ok
def z505 : Cubes := z502.append 110 z503
theorem z505Ok : Cover pMidFive .small 140 z505 :=
  z502Ok.append z503Ok
def z506 : Cubes := z505.append 140 z504
theorem z506Ok : Cover pMidFive .small 554 z506 :=
  z505Ok.append z504Ok
def z507 : Cubes := (q30xInput.drop 235)
theorem z507Ok : Cover pMidFive .small 21 z507 :=
  (q30xDone.slice (a:=235) (m:=21) (by decide +kernel)).cover
def z508 : Cubes := (q31xInput.drop 0)
theorem z508Ok : Cover pMidFive .small 5 z508 :=
  (q31xDone.slice (a:=0) (m:=5) (by decide +kernel)).cover
def z509 : Cubes := (q58xInput.drop 97)
theorem z509Ok : Cover pMidFive .small 11 z509 :=
  (q58xDone.slice (a:=97) (m:=11) (by decide +kernel)).cover
def z510 : Cubes := (q65xInput.drop 20)
theorem z510Ok : Cover pMidFive .small 1 z510 :=
  (q65xDone.slice (a:=20) (m:=1) (by decide +kernel)).cover
def z511 : Cubes := (q68xInput.drop 6)
theorem z511Ok : Cover pMidFive .small 1 z511 :=
  (q68xDone.slice (a:=6) (m:=1) (by decide +kernel)).cover
def z512 : Cubes := (q81xInput.drop 229)
theorem z512Ok : Cover pMidFive .small 50 z512 :=
  (q81xDone.slice (offset:=229) (m:=50) (by decide +kernel)).apply (z506Ok.routeTo (v:=(q81xLeft.drop 229)) (code:=0x004e00480041003f016e01d4016b0038016401d1022602250033003201c9014601c301c001ba021800250216021301b2020e002101ae01a501a4001902000015005c019d01fa000a00090198000801f900d6005901f5018c01e10054017c005100820176) (by decide +kernel) (by decide +kernel)) (z506Ok.routeTo (v:=(q81xRight.drop 229)) (code:=0x004f004900420040003e01d6003d003c003b01d2015900350034003601cd01cc021f01c101bd00290028021b021401b3020f0022002001ac01ab001c0208001b01fd019e01fb000b001401a0001301ff01fe0197018d01f401e20180017d0179017801e0) (by decide +kernel) (by decide +kernel))
def z513 : Cubes := (q90xInput.drop 388)
theorem z513Ok : Cover pMidFive .small 105 z513 :=
  (q90xDone.slice (offset:=388) (m:=105) (by decide +kernel)).apply (z506Ok.routeTo (v:=(q90xLeft.drop 388)) (code:=0x004b004a016f00470045016201610227015f015a0157015601550152014c01490147007300300141021e013b013900720071002d002b01bb0130002701240122011c0026011a011901170116010c01060105001e010201ad020b01a901a8010100ff005e020600fa0202001a0201001600df0011000f00dc000c00d700d400c900c700c5019400c20006019301f6000300bd00b500b301f201f00001006c018a01890000006b0069018800a800a701ea00a500a3009f01e70095009301e3008c0052008500830076005001df01de01dc01da) (by decide +kernel) (by decide +kernel)) (z506Ok.routeTo (v:=(q90xRight.drop 388)) (code:=0x017001d901d801d70046006701d302280160015b01580224022301ca014d014a01480220003101c4013d013c013a013201be002e002c00620131021901250123011d021701b701b601180215010d01070212001f001d020d020c01aa020a02090100005f01a700fb020300f3001800f100e000120010000e00d8000700d500ca00c800c600c400c300c1000501f70004000200b600b401f301f100b0006f00ab01ef01ee006e006a01ed018701ec01eb00a601e900a001e8005500940092008d005301770084007700740175017401dd01db) (by decide +kernel) (by decide +kernel))
def z514 : Cubes := (q99xInput.drop 351)
theorem z514Ok : Cover pMidFive .small 122 z514 :=
  (q99xDone.slice (offset:=351) (m:=122) (by decide +kernel)).apply (z506Ok.routeTo (v:=(q99xLeft.drop 351)) (code:=0x004c00430229016c01690167003a00390037015e015c01ce015402220150014e014b014401c70143014201c2013e00660138013701350133002f0063002a021a012f012e012c012a012801260120011e00240115011401120110010e01b0010a0108010402100023020700fe00fc00f800f601a200f402050204001700ef00ee01fc00ed00eb00e900e700e500e300e1019b00dd00da000d019900d200d100cf00cd00cb01f800bf00be019000bc006d018e00bb00b900b700b200b100ae00ac00a900a400a1009d009b01e501e4009800960184006801810090008e017f00890087017e017a0080007e007c007a007801730171) (by decide +kernel) (by decide +kernel)) (z506Ok.routeTo (v:=(q99xRight.drop 351)) (code:=0x004d004401d5016d016a016801660165016301d0015d01cf01cb01530151014f01c80145022101c601c50140013f01bf0065006401360134021d021c01bc006101b901b8012d012b012901270121011f011b01b501b401130111010f01b1010b0109021101af0103006001a600fd00f900f701a300f501a1005d00f200f0005b005a019f00ec00ea00e800e600e400e2019c00de00db00d9019a00d3019600d000ce00cc019500c0019201910070018f0058018b00ba00b80057005600af00ad00aa018600a2009e009c01e6009a009900970185018301820091008f008b008a00880086017b0081007f007d007b007900750172) (by decide +kernel) (by decide +kernel))
def z515 : Cubes := z507.append 21 z508
theorem z515Ok : Cover pMidFive .small 26 z515 :=
  z507Ok.append z508Ok
def z516 : Cubes := z509.append 11 z510
theorem z516Ok : Cover pMidFive .small 12 z516 :=
  z509Ok.append z510Ok
def z517 : Cubes := z511.append 1 z512
theorem z517Ok : Cover pMidFive .small 51 z517 :=
  z511Ok.append z512Ok
def z518 : Cubes := z513.append 105 z514
theorem z518Ok : Cover pMidFive .small 227 z518 :=
  z513Ok.append z514Ok
def z519 : Cubes := z515.append 26 z516
theorem z519Ok : Cover pMidFive .small 38 z519 :=
  z515Ok.append z516Ok
def z520 : Cubes := z517.append 51 z518
theorem z520Ok : Cover pMidFive .small 278 z520 :=
  z517Ok.append z518Ok
def z521 : Cubes := z519.append 38 z520
theorem z521Ok : Cover pMidFive .small 316 z521 :=
  z519Ok.append z520Ok
def z522 : Cubes := (q31xInput.drop 5)
theorem z522Ok : Cover pMidFive .small 18 z522 :=
  (q31xDone.slice (a:=5) (m:=18) (by decide +kernel)).cover
def z523 : Cubes := (q58xInput.drop 108)
theorem z523Ok : Cover pMidFive .small 13 z523 :=
  (q58xDone.slice (a:=108) (m:=13) (by decide +kernel)).cover
def z524 : Cubes := (q63xInput.drop 209)
theorem z524Ok : Cover pMidFive .small 2 z524 :=
  (q63xDone.slice (a:=209) (m:=2) (by decide +kernel)).cover
def z525 : Cubes := (q68xInput.drop 7)
theorem z525Ok : Cover pMidFive .small 1 z525 :=
  (q68xDone.slice (a:=7) (m:=1) (by decide +kernel)).cover
def z526 : Cubes := (q81xInput.drop 279)
theorem z526Ok : Cover pMidFive .small 45 z526 :=
  (q81xDone.slice (offset:=279) (m:=45) (by decide +kernel)).apply (z521Ok.routeTo (v:=(q81xLeft.drop 279)) (code:=0x013b0018001400bf00be0010000d00bc00b700b60130012900b000af00ab004701240006011f011e00a700a400020001009e009d0095008c0087003500780077007600750070006f001b00cb00ca002a00c90026005b005a0059) (by decide +kernel) (by decide +kernel)) (z521Ok.routeTo (v:=(q81xRight.drop 279)) (code:=0x00580019001700c100c00011000f005400500133004b00b50025000c00b200b100080007000900a80005011d0004000300a5004600960092008800390082008100e90080007a0079006d00d400d300d200d1005d005c00c300c2) (by decide +kernel) (by decide +kernel))
def z527 : Cubes := (q90xInput.drop 493)
theorem z527Ok : Cover pMidFive .small 19 z527 :=
  (q90xDone.slice (offset:=493) (m:=19) (by decide +kernel)).apply (z521Ok.routeTo (v:=(q90xLeft.drop 493)) (code:=0x00de007300dc006e006c006a00d900d700d50065002c00ce00cc0060005f002700c700c5005e) (by decide +kernel) (by decide +kernel)) (z521Ok.routeTo (v:=(q90xRight.drop 493)) (code:=0x00df007400dd00db001c006b006800d800d6001a006300cf00cd00610029002800c800c600c4) (by decide +kernel) (by decide +kernel))
def z528 : Cubes := (q91xInput.drop 0)
theorem z528Ok : Cover pMidFive .small 66 z528 :=
  (q91xDone.slice (offset:=0) (m:=66) (by decide +kernel)).apply (z521Ok.routeTo (v:=(q91xLeft.drop 0)) (code:=0x0015001200570138005201360134000e00b90131004c012e004a012c000a002201270048012501220120011c011a011801160114011301120110010e0041010b009901090108003e0097008f0105010301020100008d008b00fe003800fb00f900f700f50036008600f0003300840030002f00ee00ec00ea007c00e700e4002e00e200e0) (by decide +kernel) (by decide +kernel)) (z521Ok.routeTo (v:=(q91xRight.drop 0)) (code:=0x00160013002401390053013701350051004f0132004d012f00b4012d000b0023012800ae01260123012100a6011b0119011701150043009c0111010f0042010c009a010a0040003f0098009001060104003c010100ff003b003a001e00fc00fa00f800f600f2000000f1003400320031001d008300ed00eb007d00e800e500e3002d00e1) (by decide +kernel) (by decide +kernel))
def z529 : Cubes := (q99xInput.drop 473)
theorem z529Ok : Cover pMidFive .small 28 z529 :=
  (q99xDone.slice (offset:=473) (m:=28) (by decide +kernel)).apply (z521Ok.routeTo (v:=(q99xLeft.drop 473)) (code:=0x013a005500ba004e012b012a00ac00a900a200450044009f010d009301070091003d00fd00f400f300ef007e007b007100da006600d00062) (by decide +kernel) (by decide +kernel)) (z521Ok.routeTo (v:=(q99xRight.drop 473)) (code:=0x00bd005600bb00b800b3004900ad00aa00a300a100a00021009b00940020001f008e008a003700890085007f00e60072006900670064002b) (by decide +kernel) (by decide +kernel))
def z530 : Cubes := z522.append 18 z523
theorem z530Ok : Cover pMidFive .small 31 z530 :=
  z522Ok.append z523Ok
def z531 : Cubes := z524.append 2 z525
theorem z531Ok : Cover pMidFive .small 3 z531 :=
  z524Ok.append z525Ok
def z532 : Cubes := z526.append 45 z527
theorem z532Ok : Cover pMidFive .small 64 z532 :=
  z526Ok.append z527Ok
def z533 : Cubes := z528.append 66 z529
theorem z533Ok : Cover pMidFive .small 94 z533 :=
  z528Ok.append z529Ok
def z534 : Cubes := z530.append 31 z531
theorem z534Ok : Cover pMidFive .small 34 z534 :=
  z530Ok.append z531Ok
def z535 : Cubes := z532.append 64 z533
theorem z535Ok : Cover pMidFive .small 158 z535 :=
  z532Ok.append z533Ok
def z536 : Cubes := z534.append 34 z535
theorem z536Ok : Cover pMidFive .small 192 z536 :=
  z534Ok.append z535Ok
def z537 : Cubes := (q31xInput.drop 23)
theorem z537Ok : Cover pMidFive .small 12 z537 :=
  (q31xDone.slice (a:=23) (m:=12) (by decide +kernel)).cover
def z538 : Cubes := (q58xInput.drop 121)
theorem z538Ok : Cover pMidFive .small 8 z538 :=
  (q58xDone.slice (a:=121) (m:=8) (by decide +kernel)).cover
def z539 : Cubes := (q81xInput.drop 324)
theorem z539Ok : Cover pMidFive .small 44 z539 :=
  (q81xDone.slice (offset:=324) (m:=44) (by decide +kernel)).apply (z536Ok.routeTo (v:=(q81xLeft.drop 324)) (code:=0x000d004d0008000600a1000300bd00bc0099004400930092009100b900b800b4008800870086008500b3008400790017007400730072006f00ab001500640063006200610060005f00a8005e005800a50057005600a40055) (by decide +kernel) (by decide +kernel)) (z536Ok.routeTo (v:=(q81xRight.drop 324)) (code:=0x000f000e0009000700a3000400a0009d009c004800980097009600bb003c008e008d008c008b003900b7008a00b2007e007d00af007c007700ae006b006a0069006800aa0067006600a90065005c00a7005b00a6005a0059) (by decide +kernel) (by decide +kernel))
def z540 : Cubes := (q91xInput.drop 66)
theorem z540Ok : Cover pMidFive .small 31 z540 :=
  (q91xDone.slice (offset:=66) (m:=31) (by decide +kernel)).apply (z536Ok.routeTo (v:=(q91xLeft.drop 66)) (code:=0x001f0010000a00be00050047001d0043001b0094003d003a00b5000000180035008000b00078007500ac0070006e002f002d002b002a00530051004f0025) (by decide +kernel) (by decide +kernel)) (z536Ok.routeTo (v:=(q91xRight.drop 66)) (code:=0x00200011000b00bf0049001e009500ba0041001a003e003b00b6003700190036008100b10033007600ad003200310030002e002c005d0054005200500021) (by decide +kernel) (by decide +kernel))
def z541 : Cubes := (q99xInput.drop 501)
theorem z541Ok : Cover pMidFive .small 11 z541 :=
  (q99xDone.slice (offset:=501) (m:=11) (by decide +kernel)).apply (z536Ok.routeTo (v:=(q99xLeft.drop 501)) (code:=0x003800820034007a0071006c00280026002400230022) (by decide +kernel) (by decide +kernel)) (z536Ok.routeTo (v:=(q99xRight.drop 501)) (code:=0x00890083007f007b0016006d00290027001400130012) (by decide +kernel) (by decide +kernel))
def z542 : Cubes := (q100xInput.drop 0)
theorem z542Ok : Cover pMidFive .small 10 z542 :=
  (q100xDone.slice (offset:=0) (m:=10) (by decide +kernel)).apply (z536Ok.routeTo (v:=(q100xLeft.drop 0)) (code:=0x004e00a2004a0001009e009a0045001c003f008f) (by decide +kernel) (by decide +kernel)) (z536Ok.routeTo (v:=(q100xRight.drop 0)) (code:=0x000c004c004b0002009f009b0046004200400090) (by decide +kernel) (by decide +kernel))
def z543 : Cubes := z537.append 12 z538
theorem z543Ok : Cover pMidFive .small 20 z543 :=
  z537Ok.append z538Ok
def z544 : Cubes := z539.append 44 z540
theorem z544Ok : Cover pMidFive .small 75 z544 :=
  z539Ok.append z540Ok
def z545 : Cubes := z541.append 11 z542
theorem z545Ok : Cover pMidFive .small 21 z545 :=
  z541Ok.append z542Ok
def z546 : Cubes := z543.append 20 z544
theorem z546Ok : Cover pMidFive .small 95 z546 :=
  z543Ok.append z544Ok
def z547 : Cubes := z546.append 95 z545
theorem z547Ok : Cover pMidFive .small 116 z547 :=
  z546Ok.append z545Ok
def z548 : Cubes := (q31xInput.drop 35)
theorem z548Ok : Cover pMidFive .small 3 z548 :=
  (q31xDone.slice (a:=35) (m:=3) (by decide +kernel)).cover
def z549 : Cubes := (q58xInput.drop 129)
theorem z549Ok : Cover pMidFive .small 3 z549 :=
  (q58xDone.slice (a:=129) (m:=3) (by decide +kernel)).cover
def z550 : Cubes := (q63xInput.drop 211)
theorem z550Ok : Cover pMidFive .small 3 z550 :=
  (q63xDone.slice (a:=211) (m:=3) (by decide +kernel)).cover
def z551 : Cubes := (q65xInput.drop 21)
theorem z551Ok : Cover pMidFive .small 1 z551 :=
  (q65xDone.slice (a:=21) (m:=1) (by decide +kernel)).cover
def z552 : Cubes := (q81xInput.drop 368)
theorem z552Ok : Cover pMidFive .small 14 z552 :=
  (q81xDone.slice (offset:=368) (m:=14) (by decide +kernel)).apply (z547Ok.routeTo (v:=(q81xLeft.drop 368)) (code:=0x0003005c003d005b0070006e00000054006a003100530068004b004a) (by decide +kernel) (by decide +kernel)) (z547Ok.routeTo (v:=(q81xRight.drop 368)) (code:=0x0005003f000400720001006f001300580057006c00560052004d0066) (by decide +kernel) (by decide +kernel))
def z553 : Cubes := (q91xInput.drop 97)
theorem z553Ok : Cover pMidFive .small 21 z553 :=
  (q91xDone.slice (offset:=97) (m:=21) (by decide +kernel)).apply (z547Ok.routeTo (v:=(q91xLeft.drop 97)) (code:=0x0009003e0002003a00370036006b00510030002e002c002a004c002500490022001f006200410061005f) (by decide +kernel) (by decide +kernel)) (z547Ok.routeTo (v:=(q91xRight.drop 97)) (code:=0x005e0073003c005a0038006d003200690050002f002d002b002900260065001100200063004200400060) (by decide +kernel) (by decide +kernel))
def z554 : Cubes := (q100xInput.drop 10)
theorem z554Ok : Cover pMidFive .small 23 z554 :=
  (q100xDone.slice (offset:=10) (m:=23) (by decide +kernel)).apply (z547Ok.routeTo (v:=(q100xLeft.drop 10)) (code:=0x000a005d00060071003900350033004f006700270023006400210046001e001d001b001a00440018001600140043) (by decide +kernel) (by decide +kernel)) (z547Ok.routeTo (v:=(q100xRight.drop 10)) (code:=0x000b00080007003b0059005500340012004e00280024004800100047000f000e001c0045000d001900170015000c) (by decide +kernel) (by decide +kernel))
def z555 : Cubes := z548.append 3 z549
theorem z555Ok : Cover pMidFive .small 6 z555 :=
  z548Ok.append z549Ok
def z556 : Cubes := z550.append 3 z551
theorem z556Ok : Cover pMidFive .small 4 z556 :=
  z550Ok.append z551Ok
def z557 : Cubes := z552.append 14 z553
theorem z557Ok : Cover pMidFive .small 35 z557 :=
  z552Ok.append z553Ok
def z558 : Cubes := z555.append 6 z556
theorem z558Ok : Cover pMidFive .small 10 z558 :=
  z555Ok.append z556Ok
def z559 : Cubes := z557.append 35 z554
theorem z559Ok : Cover pMidFive .small 58 z559 :=
  z557Ok.append z554Ok
def z560 : Cubes := z558.append 10 z559
theorem z560Ok : Cover pMidFive .small 68 z560 :=
  z558Ok.append z559Ok
def z561 : Cubes := (q31xInput.drop 38)
theorem z561Ok : Cover pMidFive .small 4 z561 :=
  (q31xDone.slice (a:=38) (m:=4) (by decide +kernel)).cover
def z562 : Cubes := (q58xInput.drop 132)
theorem z562Ok : Cover pMidFive .small 2 z562 :=
  (q58xDone.slice (a:=132) (m:=2) (by decide +kernel)).cover
def z563 : Cubes := (q63xInput.drop 214)
theorem z563Ok : Cover pMidFive .small 2 z563 :=
  (q63xDone.slice (a:=214) (m:=2) (by decide +kernel)).cover
def z564 : Cubes := (q81xInput.drop 382)
theorem z564Ok : Cover pMidFive .small 5 z564 :=
  (q81xDone.slice (offset:=382) (m:=5) (by decide +kernel)).apply (z560Ok.routeTo (v:=(q81xLeft.drop 382)) (code:=0x002b00170029003b001e) (by decide +kernel) (by decide +kernel)) (z560Ok.routeTo (v:=(q81xRight.drop 382)) (code:=0x00420000002a00250020) (by decide +kernel) (by decide +kernel))
def z565 : Cubes := (q91xInput.drop 118)
theorem z565Ok : Cover pMidFive .small 19 z565 :=
  (q91xDone.slice (offset:=118) (m:=19) (by decide +kernel)).apply (z560Ok.routeTo (v:=(q91xLeft.drop 118)) (code:=0x000800070015001400120009003d000e0004003c0022003a0038003700340032002f001b0018) (by decide +kernel) (by decide +kernel)) (z560Ok.routeTo (v:=(q91xRight.drop 118)) (code:=0x0043002c00160040003f0027003e000f000d00240023000b0039001d003500330030002e0019) (by decide +kernel) (by decide +kernel))
def z566 : Cubes := (q100xInput.drop 33)
theorem z566Ok : Cover pMidFive .small 10 z566 :=
  (q100xDone.slice (offset:=33) (m:=10) (by decide +kernel)).apply (z560Ok.routeTo (v:=(q100xLeft.drop 33)) (code:=0x00010006000500110010000c000a00360031001a) (by decide +kernel) (by decide +kernel)) (z560Ok.routeTo (v:=(q100xRight.drop 33)) (code:=0x000200410013002800260021001f001c0003002d) (by decide +kernel) (by decide +kernel))
def z567 : Cubes := z561.append 4 z562
theorem z567Ok : Cover pMidFive .small 6 z567 :=
  z561Ok.append z562Ok
def z568 : Cubes := z563.append 2 z564
theorem z568Ok : Cover pMidFive .small 7 z568 :=
  z563Ok.append z564Ok
def z569 : Cubes := z565.append 19 z566
theorem z569Ok : Cover pMidFive .small 29 z569 :=
  z565Ok.append z566Ok
def z570 : Cubes := z567.append 6 z568
theorem z570Ok : Cover pMidFive .small 13 z570 :=
  z567Ok.append z568Ok
def z571 : Cubes := z570.append 13 z569
theorem z571Ok : Cover pMidFive .small 42 z571 :=
  z570Ok.append z569Ok
def z572 : Cubes := (q31xInput.drop 42)
theorem z572Ok : Cover pMidFive .small 1 z572 :=
  (q31xDone.slice (a:=42) (m:=1) (by decide +kernel)).cover
def z573 : Cubes := (q58xInput.drop 134)
theorem z573Ok : Cover pMidFive .small 1 z573 :=
  (q58xDone.slice (a:=134) (m:=1) (by decide +kernel)).cover
def z574 : Cubes := (q63xInput.drop 216)
theorem z574Ok : Cover pMidFive .small 3 z574 :=
  (q63xDone.slice (a:=216) (m:=3) (by decide +kernel)).cover
def z575 : Cubes := (q81xInput.drop 387)
theorem z575Ok : Cover pMidFive .small 9 z575 :=
  (q81xDone.slice (offset:=387) (m:=9) (by decide +kernel)).apply (z571Ok.routeTo (v:=(q81xLeft.drop 387)) (code:=0x0003001e001d00010027001200220004000d) (by decide +kernel) (by decide +kernel)) (z571Ok.routeTo (v:=(q81xRight.drop 387)) (code:=0x0007001f0028000200000014002300210020) (by decide +kernel) (by decide +kernel))
def z576 : Cubes := (q91xInput.drop 137)
theorem z576Ok : Cover pMidFive .small 3 z576 :=
  (q91xDone.slice (offset:=137) (m:=3) (by decide +kernel)).apply (z571Ok.routeTo (v:=(q91xLeft.drop 137)) (code:=0x00060009000e) (by decide +kernel) (by decide +kernel)) (z571Ok.routeTo (v:=(q91xRight.drop 137)) (code:=0x00290024000f) (by decide +kernel) (by decide +kernel))
def z577 : Cubes := (q100xInput.drop 43)
theorem z577Ok : Cover pMidFive .small 9 z577 :=
  (q100xDone.slice (offset:=43) (m:=9) (by decide +kernel)).apply (z571Ok.routeTo (v:=(q100xLeft.drop 43)) (code:=0x000b000a0026000500250017001500130010) (by decide +kernel) (by decide +kernel)) (z571Ok.routeTo (v:=(q100xRight.drop 43)) (code:=0x000c001c001b001a00190018001600080011) (by decide +kernel) (by decide +kernel))
def z578 : Cubes := z572.append 1 z573
theorem z578Ok : Cover pMidFive .small 2 z578 :=
  z572Ok.append z573Ok
def z579 : Cubes := z574.append 3 z575
theorem z579Ok : Cover pMidFive .small 12 z579 :=
  z574Ok.append z575Ok
def z580 : Cubes := z576.append 3 z577
theorem z580Ok : Cover pMidFive .small 12 z580 :=
  z576Ok.append z577Ok
def z581 : Cubes := z578.append 2 z579
theorem z581Ok : Cover pMidFive .small 14 z581 :=
  z578Ok.append z579Ok
def z582 : Cubes := z581.append 14 z580
theorem z582Ok : Cover pMidFive .small 26 z582 :=
  z581Ok.append z580Ok
def z583 : Cubes := (q63xInput.drop 219)
theorem z583Ok : Cover pMidFive .small 3 z583 :=
  (q63xDone.slice (a:=219) (m:=3) (by decide +kernel)).cover
def z584 : Cubes := (q81xInput.drop 396)
theorem z584Ok : Cover pMidFive .small 4 z584 :=
  (q81xDone.slice (offset:=396) (m:=4) (by decide +kernel)).apply (z582Ok.routeTo (v:=(q81xLeft.drop 396)) (code:=0x000c0002000a0011) (by decide +kernel) (by decide +kernel)) (z582Ok.routeTo (v:=(q81xRight.drop 396)) (code:=0x0010000300000012) (by decide +kernel) (by decide +kernel))
def z585 : Cubes := (q91xInput.drop 140)
theorem z585Ok : Cover pMidFive .small 5 z585 :=
  (q91xDone.slice (offset:=140) (m:=5) (by decide +kernel)).apply (z582Ok.routeTo (v:=(q91xLeft.drop 140)) (code:=0x0004000b000900160014) (by decide +kernel) (by decide +kernel)) (z582Ok.routeTo (v:=(q91xRight.drop 140)) (code:=0x000d0019001800170015) (by decide +kernel) (by decide +kernel))
def z586 : Cubes := (q100xInput.drop 52)
theorem z586Ok : Cover pMidFive .small 4 z586 :=
  (q100xDone.slice (offset:=52) (m:=4) (by decide +kernel)).apply (z582Ok.routeTo (v:=(q100xLeft.drop 52)) (code:=0x000f0007000e0005) (by decide +kernel) (by decide +kernel)) (z582Ok.routeTo (v:=(q100xRight.drop 52)) (code:=0x0013000800060001) (by decide +kernel) (by decide +kernel))
def z587 : Cubes := z583.append 3 z584
theorem z587Ok : Cover pMidFive .small 7 z587 :=
  z583Ok.append z584Ok
def z588 : Cubes := z585.append 5 z586
theorem z588Ok : Cover pMidFive .small 9 z588 :=
  z585Ok.append z586Ok
def z589 : Cubes := z587.append 7 z588
theorem z589Ok : Cover pMidFive .small 16 z589 :=
  z587Ok.append z588Ok
def z590 : Cubes := (q81xInput.drop 400)
theorem z590Ok : Cover pMidFive .small 4 z590 :=
  (q81xDone.slice (offset:=400) (m:=4) (by decide +kernel)).apply (z589Ok.routeTo (v:=(q81xLeft.drop 400)) (code:=0x00010008000f000c) (by decide +kernel) (by decide +kernel)) (z589Ok.routeTo (v:=(q81xRight.drop 400)) (code:=0x000200090007000d) (by decide +kernel) (by decide +kernel))
def z591 : Cubes := (q91xInput.drop 145)
theorem z591Ok : Cover pMidFive .small 2 z591 :=
  (q91xDone.slice (offset:=145) (m:=2) (by decide +kernel)).apply (z589Ok.routeTo (v:=(q91xLeft.drop 145)) (code:=0x00040003) (by decide +kernel) (by decide +kernel)) (z589Ok.routeTo (v:=(q91xRight.drop 145)) (code:=0x000a000e) (by decide +kernel) (by decide +kernel))
def z592 : Cubes := (q100xInput.drop 56)
theorem z592Ok : Cover pMidFive .small 2 z592 :=
  (q100xDone.slice (offset:=56) (m:=2) (by decide +kernel)).apply (z589Ok.routeTo (v:=(q100xLeft.drop 56)) (code:=0x00000005) (by decide +kernel) (by decide +kernel)) (z589Ok.routeTo (v:=(q100xRight.drop 56)) (code:=0x000b0006) (by decide +kernel) (by decide +kernel))
def z593 : Cubes := z590.append 4 z591
theorem z593Ok : Cover pMidFive .small 6 z593 :=
  z590Ok.append z591Ok
def z594 : Cubes := z593.append 6 z592
theorem z594Ok : Cover pMidFive .small 8 z594 :=
  z593Ok.append z592Ok
def z595 : Cubes := (q63xInput.drop 222)
theorem z595Ok : Cover pMidFive .small 2 z595 :=
  (q63xDone.slice (a:=222) (m:=2) (by decide +kernel)).cover
def z596 : Cubes := (q81xInput.drop 404)
theorem z596Ok : Cover pMidFive .small 4 z596 :=
  (q81xDone.slice (offset:=404) (m:=4) (by decide +kernel)).apply (z594Ok.routeTo (v:=(q81xLeft.drop 404)) (code:=0x0007000500010000) (by decide +kernel) (by decide +kernel)) (z594Ok.routeTo (v:=(q81xRight.drop 404)) (code:=0x0003000600020004) (by decide +kernel) (by decide +kernel))
def z597 : Cubes := z595.append 2 z596
theorem z597Ok : Cover pMidFive .small 6 z597 :=
  z595Ok.append z596Ok
def z598 : Cubes := (q63xInput.drop 224)
theorem z598Ok : Cover pMidFive .small 1 z598 :=
  (q63xDone.slice (a:=224) (m:=1) (by decide +kernel)).cover
def z599 : Cubes := (q81xInput.drop 408)
theorem z599Ok : Cover pMidFive .small 3 z599 :=
  (q81xDone.slice (offset:=408) (m:=3) (by decide +kernel)).apply (z597Ok.routeTo (v:=(q81xLeft.drop 408)) (code:=0x000000040002) (by decide +kernel) (by decide +kernel)) (z597Ok.routeTo (v:=(q81xRight.drop 408)) (code:=0x000100050003) (by decide +kernel) (by decide +kernel))
def z600 : Cubes := z598.append 1 z599
theorem z600Ok : Cover pMidFive .small 4 z600 :=
  z598Ok.append z599Ok
def z601 : Cubes := (q81xInput.drop 411)
theorem z601Ok : Cover pMidFive .small 2 z601 :=
  (q81xDone.slice (offset:=411) (m:=2) (by decide +kernel)).apply (z600Ok.routeTo (v:=(q81xLeft.drop 411)) (code:=0x00030001) (by decide +kernel) (by decide +kernel)) (z600Ok.routeTo (v:=(q81xRight.drop 411)) (code:=0x00000002) (by decide +kernel) (by decide +kernel))
def z602 : Cubes := (q63xInput.drop 225)
theorem z602Ok : Cover pMidFive .small 1 z602 :=
  (q63xDone.slice (a:=225) (m:=1) (by decide +kernel)).cover
def z603 : Cubes := (q81xInput.drop 413)
theorem z603Ok : Cover pMidFive .small 1 z603 :=
  (q81xDone.slice (offset:=413) (m:=1) (by decide +kernel)).apply (z601Ok.routeTo (v:=(q81xLeft.drop 413)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z601Ok.routeTo (v:=(q81xRight.drop 413)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z604 : Cubes := z602.append 1 z603
theorem z604Ok : Cover pMidFive .small 2 z604 :=
  z602Ok.append z603Ok
def z605 : Cubes := (q81xInput.drop 414)
theorem z605Ok : Cover pMidFive .small 1 z605 :=
  (q81xDone.slice (offset:=414) (m:=1) (by decide +kernel)).apply (z604Ok.routeTo (v:=(q81xLeft.drop 414)) (code:=0x0001) (by decide +kernel) (by decide +kernel)) (z604Ok.routeTo (v:=(q81xRight.drop 414)) (code:=0x0000) (by decide +kernel) (by decide +kernel))
theorem complete : Certified pMidFive .small (start pMidFive .small) :=
  z605Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenFiveSmall
