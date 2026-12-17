import FreeOrder.FullInfo.ThreeSmall.B0001
import FreeOrder.FullInfo.ThreeSmall.B0002
import FreeOrder.FullInfo.ThreeSmall.B0003
import FreeOrder.FullInfo.ThreeSmall.B0004
import FreeOrder.FullInfo.ThreeSmall.B0005
import FreeOrder.FullInfo.ThreeSmall.B0006
import FreeOrder.FullInfo.ThreeSmall.B0007
import FreeOrder.FullInfo.ThreeSmall.B0008
import FreeOrder.FullInfo.ThreeSmall.B0009
import FreeOrder.FullInfo.ThreeSmall.B0010
import FreeOrder.FullInfo.ThreeSmall.B0011
import FreeOrder.FullInfo.ThreeSmall.B0012
import FreeOrder.FullInfo.ThreeSmall.B0013
import FreeOrder.FullInfo.ThreeSmall.B0014
import FreeOrder.FullInfo.ThreeSmall.B0015
import FreeOrder.FullInfo.ThreeSmall.B0016
import FreeOrder.FullInfo.ThreeSmall.B0017
import FreeOrder.FullInfo.ThreeSmall.B0018
import FreeOrder.FullInfo.ThreeSmall.B0019
import FreeOrder.FullInfo.ThreeSmall.B0020
import FreeOrder.FullInfo.ThreeSmall.B0021
import FreeOrder.FullInfo.ThreeSmall.B0022
import FreeOrder.FullInfo.ThreeSmall.B0023
import FreeOrder.FullInfo.ThreeSmall.B0024
import FreeOrder.FullInfo.ThreeSmall.B0025
import FreeOrder.FullInfo.ThreeSmall.B0026
import FreeOrder.FullInfo.ThreeSmall.B0027
import FreeOrder.FullInfo.ThreeSmall.B0028
import FreeOrder.FullInfo.ThreeSmall.B0029
import FreeOrder.FullInfo.ThreeSmall.B0030
import FreeOrder.FullInfo.ThreeSmall.B0031
import FreeOrder.FullInfo.ThreeSmall.B0032
import FreeOrder.FullInfo.ThreeSmall.B0033
import FreeOrder.FullInfo.ThreeSmall.B0034
import FreeOrder.FullInfo.ThreeSmall.B0035
import FreeOrder.FullInfo.ThreeSmall.B0036
import FreeOrder.FullInfo.ThreeSmall.B0037
import FreeOrder.FullInfo.ThreeSmall.B0038
import FreeOrder.FullInfo.ThreeSmall.B0039
import FreeOrder.FullInfo.ThreeSmall.B0040
import FreeOrder.FullInfo.ThreeSmall.B0041
import FreeOrder.FullInfo.ThreeSmall.B0042
import FreeOrder.FullInfo.ThreeSmall.Raw000
import FreeOrder.FullInfo.MiddleThree
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenThreeSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q30xInput.drop 0)
theorem z1Ok : Cover pMiddleThree .small 2 z1 :=
  (q30xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z2 : Cubes := (q35xInput.drop 0)
theorem z2Ok : Cover pMiddleThree .small 5 z2 :=
  (q35xDone.slice (a:=0) (m:=5) (by decide +kernel)).cover
def z3 : Cubes := (q37xInput.drop 0)
theorem z3Ok : Cover pMiddleThree .small 3 z3 :=
  (q37xDone.slice (a:=0) (m:=3) (by decide +kernel)).cover
def z4 : Cubes := z1.append 2 z2
theorem z4Ok : Cover pMiddleThree .small 7 z4 :=
  z1Ok.append z2Ok
def z5 : Cubes := z4.append 7 z3
theorem z5Ok : Cover pMiddleThree .small 10 z5 :=
  z4Ok.append z3Ok
def z6 : Cubes := (q30xInput.drop 2)
theorem z6Ok : Cover pMiddleThree .small 9 z6 :=
  (q30xDone.slice (a:=2) (m:=9) (by decide +kernel)).cover
def z7 : Cubes := (q35xInput.drop 5)
theorem z7Ok : Cover pMiddleThree .small 22 z7 :=
  (q35xDone.slice (a:=5) (m:=22) (by decide +kernel)).cover
def z8 : Cubes := (q37xInput.drop 3)
theorem z8Ok : Cover pMiddleThree .small 14 z8 :=
  (q37xDone.slice (a:=3) (m:=14) (by decide +kernel)).cover
def z9 : Cubes := (q43xInput.drop 0)
theorem z9Ok : Cover pMiddleThree .small 2 z9 :=
  (q43xDone.slice (offset:=0) (m:=2) (by decide +kernel)).apply (z5Ok.routeTo (v:=(q43xLeft.drop 0)) (code:=0x00060005) (by decide +kernel) (by decide +kernel)) (z5Ok.routeTo (v:=(q43xRight.drop 0)) (code:=0x00010000) (by decide +kernel) (by decide +kernel))
def z10 : Cubes := (q54xInput.drop 0)
theorem z10Ok : Cover pMiddleThree .small 3 z10 :=
  (q54xDone.slice (offset:=0) (m:=3) (by decide +kernel)).apply (z5Ok.routeTo (v:=(q54xLeft.drop 0)) (code:=0x000400030002) (by decide +kernel) (by decide +kernel)) (z5Ok.routeTo (v:=(q54xRight.drop 0)) (code:=0x000900080007) (by decide +kernel) (by decide +kernel))
def z11 : Cubes := z6.append 9 z7
theorem z11Ok : Cover pMiddleThree .small 31 z11 :=
  z6Ok.append z7Ok
def z12 : Cubes := z8.append 14 z9
theorem z12Ok : Cover pMiddleThree .small 16 z12 :=
  z8Ok.append z9Ok
def z13 : Cubes := z11.append 31 z12
theorem z13Ok : Cover pMiddleThree .small 47 z13 :=
  z11Ok.append z12Ok
def z14 : Cubes := z13.append 47 z10
theorem z14Ok : Cover pMiddleThree .small 50 z14 :=
  z13Ok.append z10Ok
def z15 : Cubes := (q30xInput.drop 11)
theorem z15Ok : Cover pMiddleThree .small 12 z15 :=
  (q30xDone.slice (a:=11) (m:=12) (by decide +kernel)).cover
def z16 : Cubes := (q35xInput.drop 27)
theorem z16Ok : Cover pMiddleThree .small 1 z16 :=
  (q35xDone.slice (a:=27) (m:=1) (by decide +kernel)).cover
def z17 : Cubes := (q37xInput.drop 17)
theorem z17Ok : Cover pMiddleThree .small 16 z17 :=
  (q37xDone.slice (a:=17) (m:=16) (by decide +kernel)).cover
def z18 : Cubes := (q43xInput.drop 2)
theorem z18Ok : Cover pMiddleThree .small 2 z18 :=
  (q43xDone.slice (offset:=2) (m:=2) (by decide +kernel)).apply (z14Ok.routeTo (v:=(q43xLeft.drop 2)) (code:=0x00180017) (by decide +kernel) (by decide +kernel)) (z14Ok.routeTo (v:=(q43xRight.drop 2)) (code:=0x002e002d) (by decide +kernel) (by decide +kernel))
def z19 : Cubes := (q54xInput.drop 3)
theorem z19Ok : Cover pMiddleThree .small 14 z19 :=
  (q54xDone.slice (offset:=3) (m:=14) (by decide +kernel)).apply (z14Ok.routeTo (v:=(q54xLeft.drop 3)) (code:=0x0016001500140013001200110010000f000e000d000c000b000a0009) (by decide +kernel) (by decide +kernel)) (z14Ok.routeTo (v:=(q54xRight.drop 3)) (code:=0x002c002b002a0029002800270026002500240023002200210020001f) (by decide +kernel) (by decide +kernel))
def z20 : Cubes := (q58xInput.drop 0)
theorem z20Ok : Cover pMiddleThree .small 9 z20 :=
  (q58xDone.slice (offset:=0) (m:=9) (by decide +kernel)).apply (z14Ok.routeTo (v:=(q58xLeft.drop 0)) (code:=0x001e001d001c001b001a001900310030002f) (by decide +kernel) (by decide +kernel)) (z14Ok.routeTo (v:=(q58xRight.drop 0)) (code:=0x000500040003000200010000000800070006) (by decide +kernel) (by decide +kernel))
def z21 : Cubes := z15.append 12 z16
theorem z21Ok : Cover pMiddleThree .small 13 z21 :=
  z15Ok.append z16Ok
def z22 : Cubes := z17.append 16 z18
theorem z22Ok : Cover pMiddleThree .small 18 z22 :=
  z17Ok.append z18Ok
def z23 : Cubes := z19.append 14 z20
theorem z23Ok : Cover pMiddleThree .small 23 z23 :=
  z19Ok.append z20Ok
def z24 : Cubes := z21.append 13 z22
theorem z24Ok : Cover pMiddleThree .small 31 z24 :=
  z21Ok.append z22Ok
def z25 : Cubes := z24.append 31 z23
theorem z25Ok : Cover pMiddleThree .small 54 z25 :=
  z24Ok.append z23Ok
def z26 : Cubes := (q30xInput.drop 23)
theorem z26Ok : Cover pMiddleThree .small 14 z26 :=
  (q30xDone.slice (a:=23) (m:=14) (by decide +kernel)).cover
def z27 : Cubes := (q35xInput.drop 28)
theorem z27Ok : Cover pMiddleThree .small 5 z27 :=
  (q35xDone.slice (a:=28) (m:=5) (by decide +kernel)).cover
def z28 : Cubes := (q37xInput.drop 33)
theorem z28Ok : Cover pMiddleThree .small 2 z28 :=
  (q37xDone.slice (a:=33) (m:=2) (by decide +kernel)).cover
def z29 : Cubes := (q43xInput.drop 4)
theorem z29Ok : Cover pMiddleThree .small 6 z29 :=
  (q43xDone.slice (offset:=4) (m:=6) (by decide +kernel)).apply (z25Ok.routeTo (v:=(q43xLeft.drop 4)) (code:=0x00210020001f002f002e002d) (by decide +kernel) (by decide +kernel)) (z25Ok.routeTo (v:=(q43xRight.drop 4)) (code:=0x001200110010000f000e000d) (by decide +kernel) (by decide +kernel))
def z30 : Cubes := (q54xInput.drop 17)
theorem z30Ok : Cover pMiddleThree .small 9 z30 :=
  (q54xDone.slice (offset:=17) (m:=9) (by decide +kernel)).apply (z25Ok.routeTo (v:=(q54xLeft.drop 17)) (code:=0x000c003500340033003200310030001e001d) (by decide +kernel) (by decide +kernel)) (z25Ok.routeTo (v:=(q54xRight.drop 17)) (code:=0x001c001b001a001900180017001600150014) (by decide +kernel) (by decide +kernel))
def z31 : Cubes := (q58xInput.drop 9)
theorem z31Ok : Cover pMiddleThree .small 12 z31 :=
  (q58xDone.slice (offset:=9) (m:=12) (by decide +kernel)).apply (z25Ok.routeTo (v:=(q58xLeft.drop 9)) (code:=0x0013002c002b002a00290028002700260025002400230022) (by decide +kernel) (by decide +kernel)) (z25Ok.routeTo (v:=(q58xRight.drop 9)) (code:=0x000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z32 : Cubes := z26.append 14 z27
theorem z32Ok : Cover pMiddleThree .small 19 z32 :=
  z26Ok.append z27Ok
def z33 : Cubes := z28.append 2 z29
theorem z33Ok : Cover pMiddleThree .small 8 z33 :=
  z28Ok.append z29Ok
def z34 : Cubes := z30.append 9 z31
theorem z34Ok : Cover pMiddleThree .small 21 z34 :=
  z30Ok.append z31Ok
def z35 : Cubes := z32.append 19 z33
theorem z35Ok : Cover pMiddleThree .small 27 z35 :=
  z32Ok.append z33Ok
def z36 : Cubes := z35.append 27 z34
theorem z36Ok : Cover pMiddleThree .small 48 z36 :=
  z35Ok.append z34Ok
def z37 : Cubes := (q30xInput.drop 37)
theorem z37Ok : Cover pMiddleThree .small 15 z37 :=
  (q30xDone.slice (a:=37) (m:=15) (by decide +kernel)).cover
def z38 : Cubes := (q35xInput.drop 33)
theorem z38Ok : Cover pMiddleThree .small 28 z38 :=
  (q35xDone.slice (a:=33) (m:=28) (by decide +kernel)).cover
def z39 : Cubes := (q37xInput.drop 35)
theorem z39Ok : Cover pMiddleThree .small 21 z39 :=
  (q37xDone.slice (a:=35) (m:=21) (by decide +kernel)).cover
def z40 : Cubes := (q43xInput.drop 10)
theorem z40Ok : Cover pMiddleThree .small 2 z40 :=
  (q43xDone.slice (offset:=10) (m:=2) (by decide +kernel)).apply (z36Ok.routeTo (v:=(q43xLeft.drop 10)) (code:=0x002e000e) (by decide +kernel) (by decide +kernel)) (z36Ok.routeTo (v:=(q43xRight.drop 10)) (code:=0x002f000f) (by decide +kernel) (by decide +kernel))
def z41 : Cubes := (q49xInput.drop 0)
theorem z41Ok : Cover pMiddleThree .small 8 z41 :=
  (q49xDone.slice (offset:=0) (m:=8) (by decide +kernel)).apply (z36Ok.routeTo (v:=(q49xLeft.drop 0)) (code:=0x002c002a002800260024001900170015) (by decide +kernel) (by decide +kernel)) (z36Ok.routeTo (v:=(q49xRight.drop 0)) (code:=0x002d002b002900270025001a00180016) (by decide +kernel) (by decide +kernel))
def z42 : Cubes := (q58xInput.drop 21)
theorem z42Ok : Cover pMiddleThree .small 14 z42 :=
  (q58xDone.slice (offset:=21) (m:=14) (by decide +kernel)).apply (z36Ok.routeTo (v:=(q58xLeft.drop 21)) (code:=0x0023002200210020001f001e001d001c001b00120014001300110010) (by decide +kernel) (by decide +kernel)) (z36Ok.routeTo (v:=(q58xRight.drop 21)) (code:=0x000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z43 : Cubes := z37.append 15 z38
theorem z43Ok : Cover pMiddleThree .small 43 z43 :=
  z37Ok.append z38Ok
def z44 : Cubes := z39.append 21 z40
theorem z44Ok : Cover pMiddleThree .small 23 z44 :=
  z39Ok.append z40Ok
def z45 : Cubes := z41.append 8 z42
theorem z45Ok : Cover pMiddleThree .small 22 z45 :=
  z41Ok.append z42Ok
def z46 : Cubes := z43.append 43 z44
theorem z46Ok : Cover pMiddleThree .small 66 z46 :=
  z43Ok.append z44Ok
def z47 : Cubes := z46.append 66 z45
theorem z47Ok : Cover pMiddleThree .small 88 z47 :=
  z46Ok.append z45Ok
def z48 : Cubes := (q1xInput.drop 0)
theorem z48Ok : Cover pMiddleThree .small 7 z48 :=
  (q1xDone.slice (a:=0) (m:=7) (by decide +kernel)).cover
def z49 : Cubes := (q30xInput.drop 52)
theorem z49Ok : Cover pMiddleThree .small 3 z49 :=
  (q30xDone.slice (a:=52) (m:=3) (by decide +kernel)).cover
def z50 : Cubes := (q35xInput.drop 61)
theorem z50Ok : Cover pMiddleThree .small 8 z50 :=
  (q35xDone.slice (a:=61) (m:=8) (by decide +kernel)).cover
def z51 : Cubes := (q37xInput.drop 56)
theorem z51Ok : Cover pMiddleThree .small 16 z51 :=
  (q37xDone.slice (a:=56) (m:=16) (by decide +kernel)).cover
def z52 : Cubes := (q43xInput.drop 12)
theorem z52Ok : Cover pMiddleThree .small 1 z52 :=
  (q43xDone.slice (offset:=12) (m:=1) (by decide +kernel)).apply (z47Ok.routeTo (v:=(q43xLeft.drop 12)) (code:=0x0024) (by decide +kernel) (by decide +kernel)) (z47Ok.routeTo (v:=(q43xRight.drop 12)) (code:=0x004e) (by decide +kernel) (by decide +kernel))
def z53 : Cubes := (q49xInput.drop 8)
theorem z53Ok : Cover pMiddleThree .small 8 z53 :=
  (q49xDone.slice (offset:=8) (m:=8) (by decide +kernel)).apply (z47Ok.routeTo (v:=(q49xLeft.drop 8)) (code:=0x00560054005200500041004c004a000f) (by decide +kernel) (by decide +kernel)) (z47Ok.routeTo (v:=(q49xRight.drop 8)) (code:=0x0057005500530051004f004d004b0040) (by decide +kernel) (by decide +kernel))
def z54 : Cubes := (q54xInput.drop 26)
theorem z54Ok : Cover pMiddleThree .small 20 z54 :=
  (q54xDone.slice (offset:=26) (m:=20) (by decide +kernel)).apply (z47Ok.routeTo (v:=(q54xLeft.drop 26)) (code:=0x00490048004700460045004400430023002200210020001f001e001d001c0042001b001a00190018) (by decide +kernel) (by decide +kernel)) (z47Ok.routeTo (v:=(q54xRight.drop 26)) (code:=0x003e003d003c003b003a0039003800370036003500340033003200310030002f002e002d002c002b) (by decide +kernel) (by decide +kernel))
def z55 : Cubes := (q58xInput.drop 35)
theorem z55Ok : Cover pMiddleThree .small 15 z55 :=
  (q58xDone.slice (offset:=35) (m:=15) (by decide +kernel)).apply (z47Ok.routeTo (v:=(q58xLeft.drop 35)) (code:=0x002a002900280027003f0026002500170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z47Ok.routeTo (v:=(q58xRight.drop 35)) (code:=0x000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z56 : Cubes := z48.append 7 z49
theorem z56Ok : Cover pMiddleThree .small 10 z56 :=
  z48Ok.append z49Ok
def z57 : Cubes := z50.append 8 z51
theorem z57Ok : Cover pMiddleThree .small 24 z57 :=
  z50Ok.append z51Ok
def z58 : Cubes := z52.append 1 z53
theorem z58Ok : Cover pMiddleThree .small 9 z58 :=
  z52Ok.append z53Ok
def z59 : Cubes := z54.append 20 z55
theorem z59Ok : Cover pMiddleThree .small 35 z59 :=
  z54Ok.append z55Ok
def z60 : Cubes := z56.append 10 z57
theorem z60Ok : Cover pMiddleThree .small 34 z60 :=
  z56Ok.append z57Ok
def z61 : Cubes := z58.append 9 z59
theorem z61Ok : Cover pMiddleThree .small 44 z61 :=
  z58Ok.append z59Ok
def z62 : Cubes := z60.append 34 z61
theorem z62Ok : Cover pMiddleThree .small 78 z62 :=
  z60Ok.append z61Ok
def z63 : Cubes := (q1xInput.drop 7)
theorem z63Ok : Cover pMiddleThree .small 32 z63 :=
  (q1xDone.slice (a:=7) (m:=32) (by decide +kernel)).cover
def z64 : Cubes := (q30xInput.drop 55)
theorem z64Ok : Cover pMiddleThree .small 13 z64 :=
  (q30xDone.slice (a:=55) (m:=13) (by decide +kernel)).cover
def z65 : Cubes := (q35xInput.drop 69)
theorem z65Ok : Cover pMiddleThree .small 4 z65 :=
  (q35xDone.slice (a:=69) (m:=4) (by decide +kernel)).cover
def z66 : Cubes := (q37xInput.drop 72)
theorem z66Ok : Cover pMiddleThree .small 22 z66 :=
  (q37xDone.slice (a:=72) (m:=22) (by decide +kernel)).cover
def z67 : Cubes := (q43xInput.drop 13)
theorem z67Ok : Cover pMiddleThree .small 18 z67 :=
  (q43xDone.slice (offset:=13) (m:=18) (by decide +kernel)).apply (z62Ok.routeTo (v:=(q43xLeft.drop 13)) (code:=0x00110010000f000e003e003d003c000d000b000a003b003a003900380005000300010007) (by decide +kernel) (by decide +kernel)) (z62Ok.routeTo (v:=(q43xRight.drop 13)) (code:=0x004d004c004b004a0049001b001a00480047002200190018001700160006000400020000) (by decide +kernel) (by decide +kernel))
def z68 : Cubes := (q49xInput.drop 16)
theorem z68Ok : Cover pMiddleThree .small 10 z68 :=
  (q49xDone.slice (offset:=16) (m:=10) (by decide +kernel)).apply (z62Ok.routeTo (v:=(q49xLeft.drop 16)) (code:=0x0036003400320030002d002b004500430041003f) (by decide +kernel) (by decide +kernel)) (z62Ok.routeTo (v:=(q49xRight.drop 16)) (code:=0x0037003500330031002e002c0046004400420040) (by decide +kernel) (by decide +kernel))
def z69 : Cubes := (q54xInput.drop 46)
theorem z69Ok : Cover pMiddleThree .small 8 z69 :=
  (q54xDone.slice (offset:=46) (m:=8) (by decide +kernel)).apply (z62Ok.routeTo (v:=(q54xLeft.drop 46)) (code:=0x002a0029002800270026001400240023) (by decide +kernel) (by decide +kernel)) (z62Ok.routeTo (v:=(q54xRight.drop 46)) (code:=0x0020001f001e001d001c001500130012) (by decide +kernel) (by decide +kernel))
def z70 : Cubes := (q58xInput.drop 50)
theorem z70Ok : Cover pMiddleThree .small 3 z70 :=
  (q58xDone.slice (offset:=50) (m:=3) (by decide +kernel)).apply (z62Ok.routeTo (v:=(q58xLeft.drop 50)) (code:=0x000c002f0025) (by decide +kernel) (by decide +kernel)) (z62Ok.routeTo (v:=(q58xRight.drop 50)) (code:=0x002100090008) (by decide +kernel) (by decide +kernel))
def z71 : Cubes := z63.append 32 z64
theorem z71Ok : Cover pMiddleThree .small 45 z71 :=
  z63Ok.append z64Ok
def z72 : Cubes := z65.append 4 z66
theorem z72Ok : Cover pMiddleThree .small 26 z72 :=
  z65Ok.append z66Ok
def z73 : Cubes := z67.append 18 z68
theorem z73Ok : Cover pMiddleThree .small 28 z73 :=
  z67Ok.append z68Ok
def z74 : Cubes := z69.append 8 z70
theorem z74Ok : Cover pMiddleThree .small 11 z74 :=
  z69Ok.append z70Ok
def z75 : Cubes := z71.append 45 z72
theorem z75Ok : Cover pMiddleThree .small 71 z75 :=
  z71Ok.append z72Ok
def z76 : Cubes := z73.append 28 z74
theorem z76Ok : Cover pMiddleThree .small 39 z76 :=
  z73Ok.append z74Ok
def z77 : Cubes := z75.append 71 z76
theorem z77Ok : Cover pMiddleThree .small 110 z77 :=
  z75Ok.append z76Ok
def z78 : Cubes := (q1xInput.drop 39)
theorem z78Ok : Cover pMiddleThree .small 117 z78 :=
  (q1xDone.slice (a:=39) (m:=117) (by decide +kernel)).cover
def z79 : Cubes := (q30xInput.drop 68)
theorem z79Ok : Cover pMiddleThree .small 23 z79 :=
  (q30xDone.slice (a:=68) (m:=23) (by decide +kernel)).cover
def z80 : Cubes := (q35xInput.drop 73)
theorem z80Ok : Cover pMiddleThree .small 25 z80 :=
  (q35xDone.slice (a:=73) (m:=25) (by decide +kernel)).cover
def z81 : Cubes := (q37xInput.drop 94)
theorem z81Ok : Cover pMiddleThree .small 4 z81 :=
  (q37xDone.slice (a:=94) (m:=4) (by decide +kernel)).cover
def z82 : Cubes := (q43xInput.drop 31)
theorem z82Ok : Cover pMiddleThree .small 19 z82 :=
  (q43xDone.slice (offset:=31) (m:=19) (by decide +kernel)).apply (z77Ok.routeTo (v:=(q43xLeft.drop 31)) (code:=0x0030006c006b002f002e001e00230022001800130011000f000d000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z77Ok.routeTo (v:=(q43xRight.drop 31)) (code:=0x0028003a003900640063001f001d001a0019001400120010000e000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z83 : Cubes := (q49xInput.drop 26)
theorem z83Ok : Cover pMiddleThree .small 9 z83 :=
  (q49xDone.slice (offset:=26) (m:=9) (by decide +kernel)).apply (z77Ok.routeTo (v:=(q49xLeft.drop 26)) (code:=0x0052004d004b001b004a0015004900480047) (by decide +kernel) (by decide +kernel)) (z77Ok.routeTo (v:=(q49xRight.drop 26)) (code:=0x0053004e004c001c001700160021000c0020) (by decide +kernel) (by decide +kernel))
def z84 : Cubes := (q54xInput.drop 54)
theorem z84Ok : Cover pMiddleThree .small 19 z84 :=
  (q54xDone.slice (offset:=54) (m:=19) (by decide +kernel)).apply (z77Ok.routeTo (v:=(q54xLeft.drop 54)) (code:=0x00580057005600550051006d0050004f006200610060005f005e005d005c005b005a0059002d) (by decide +kernel) (by decide +kernel)) (z77Ok.routeTo (v:=(q54xRight.drop 54)) (code:=0x0046004500440043004200410040003f003e003d003c003b0037003600350034003300320031) (by decide +kernel) (by decide +kernel))
def z85 : Cubes := (q58xInput.drop 53)
theorem z85Ok : Cover pMiddleThree .small 8 z85 :=
  (q58xDone.slice (offset:=53) (m:=8) (by decide +kernel)).apply (z77Ok.routeTo (v:=(q58xLeft.drop 53)) (code:=0x006a0069006800670066005400650038) (by decide +kernel) (by decide +kernel)) (z77Ok.routeTo (v:=(q58xRight.drop 53)) (code:=0x002c002b002a00290027002600250024) (by decide +kernel) (by decide +kernel))
def z86 : Cubes := z78.append 117 z79
theorem z86Ok : Cover pMiddleThree .small 140 z86 :=
  z78Ok.append z79Ok
def z87 : Cubes := z80.append 25 z81
theorem z87Ok : Cover pMiddleThree .small 29 z87 :=
  z80Ok.append z81Ok
def z88 : Cubes := z82.append 19 z83
theorem z88Ok : Cover pMiddleThree .small 28 z88 :=
  z82Ok.append z83Ok
def z89 : Cubes := z84.append 19 z85
theorem z89Ok : Cover pMiddleThree .small 27 z89 :=
  z84Ok.append z85Ok
def z90 : Cubes := z86.append 140 z87
theorem z90Ok : Cover pMiddleThree .small 169 z90 :=
  z86Ok.append z87Ok
def z91 : Cubes := z88.append 28 z89
theorem z91Ok : Cover pMiddleThree .small 55 z91 :=
  z88Ok.append z89Ok
def z92 : Cubes := z90.append 169 z91
theorem z92Ok : Cover pMiddleThree .small 224 z92 :=
  z90Ok.append z91Ok
def z93 : Cubes := (q1xInput.drop 156)
theorem z93Ok : Cover pMiddleThree .small 36 z93 :=
  (q1xDone.slice (a:=156) (m:=36) (by decide +kernel)).cover
def z94 : Cubes := (q2xInput.drop 0)
theorem z94Ok : Cover pMiddleThree .small 112 z94 :=
  (q2xDone.slice (a:=0) (m:=112) (by decide +kernel)).cover
def z95 : Cubes := (q17xInput.drop 0)
theorem z95Ok : Cover pMiddleThree .small 6 z95 :=
  (q17xDone.slice (a:=0) (m:=6) (by decide +kernel)).cover
def z96 : Cubes := (q30xInput.drop 91)
theorem z96Ok : Cover pMiddleThree .small 45 z96 :=
  (q30xDone.slice (a:=91) (m:=45) (by decide +kernel)).cover
def z97 : Cubes := (q35xInput.drop 98)
theorem z97Ok : Cover pMiddleThree .small 3 z97 :=
  (q35xDone.slice (a:=98) (m:=3) (by decide +kernel)).cover
def z98 : Cubes := (q37xInput.drop 98)
theorem z98Ok : Cover pMiddleThree .small 10 z98 :=
  (q37xDone.slice (a:=98) (m:=10) (by decide +kernel)).cover
def z99 : Cubes := (q43xInput.drop 50)
theorem z99Ok : Cover pMiddleThree .small 61 z99 :=
  (q43xDone.slice (offset:=50) (m:=61) (by decide +kernel)).apply (z92Ok.routeTo (v:=(q43xLeft.drop 50)) (code:=0x00bb00a400a300a200a100a0009f009e009d009c009b009a0099009800970096009500940093009200910090008c0087006c0085008300820081005a007f0055007e004e0046003f007d003d007c0039003700350033007b007a0028007900230021001f001700150013000f0075000c00090007000400020000) (by decide +kernel) (by decide +kernel)) (z92Ok.routeTo (v:=(q43xRight.drop 50)) (code:=0x008b00d700d600d500d400d300d200d100d000cf00ce00cd00cc00cb00ca00c900c800c700c600b800b700c500a50073006d006a006700660063005b005900560054004f0047004000b2003e003b003a0038003600340032002f002900270024002200200018001600140010000e000d000a0008000500030001) (by decide +kernel) (by decide +kernel))
def z100 : Cubes := (q49xInput.drop 35)
theorem z100Ok : Cover pMiddleThree .small 39 z100 :=
  (q49xDone.slice (offset:=35) (m:=39) (by decide +kernel)).apply (z92Ok.routeTo (v:=(q49xLeft.drop 35)) (code:=0x00de00dc00da00b900d8006b00690068006400610060005e005c005700520050004c004a004800c1004300b300bf00b100b00030002d002b00af002500ae001d001c001a00ad00ac00ab00aa00a9) (by decide +kernel) (by decide +kernel)) (z92Ok.routeTo (v:=(q49xRight.drop 35)) (code:=0x00df00dd00db00ba00d9008600b60084006500620080005f005d005800530051004d004b00490045004400420041003c00be0031002e002c002a002600bc001e0077001b001900760011000b0006) (by decide +kernel) (by decide +kernel))
def z101 : Cubes := (q54xInput.drop 73)
theorem z101Ok : Cover pMiddleThree .small 3 z101 :=
  (q54xDone.slice (offset:=73) (m:=3) (by decide +kernel)).apply (z92Ok.routeTo (v:=(q54xLeft.drop 73)) (code:=0x008f008e008d) (by decide +kernel) (by decide +kernel)) (z92Ok.routeTo (v:=(q54xRight.drop 73)) (code:=0x00a800a700a6) (by decide +kernel) (by decide +kernel))
def z102 : Cubes := (q58xInput.drop 61)
theorem z102Ok : Cover pMiddleThree .small 9 z102 :=
  (q58xDone.slice (offset:=61) (m:=9) (by decide +kernel)).apply (z92Ok.routeTo (v:=(q58xLeft.drop 61)) (code:=0x00c400c300c20072006f006e00b400bd0012) (by decide +kernel) (by decide +kernel)) (z92Ok.routeTo (v:=(q58xRight.drop 61)) (code:=0x008a0089008800740071007000b500c00078) (by decide +kernel) (by decide +kernel))
def z103 : Cubes := z93.append 36 z94
theorem z103Ok : Cover pMiddleThree .small 148 z103 :=
  z93Ok.append z94Ok
def z104 : Cubes := z95.append 6 z96
theorem z104Ok : Cover pMiddleThree .small 51 z104 :=
  z95Ok.append z96Ok
def z105 : Cubes := z97.append 3 z98
theorem z105Ok : Cover pMiddleThree .small 13 z105 :=
  z97Ok.append z98Ok
def z106 : Cubes := z99.append 61 z100
theorem z106Ok : Cover pMiddleThree .small 100 z106 :=
  z99Ok.append z100Ok
def z107 : Cubes := z101.append 3 z102
theorem z107Ok : Cover pMiddleThree .small 12 z107 :=
  z101Ok.append z102Ok
def z108 : Cubes := z103.append 148 z104
theorem z108Ok : Cover pMiddleThree .small 199 z108 :=
  z103Ok.append z104Ok
def z109 : Cubes := z105.append 13 z106
theorem z109Ok : Cover pMiddleThree .small 113 z109 :=
  z105Ok.append z106Ok
def z110 : Cubes := z108.append 199 z109
theorem z110Ok : Cover pMiddleThree .small 312 z110 :=
  z108Ok.append z109Ok
def z111 : Cubes := z110.append 312 z107
theorem z111Ok : Cover pMiddleThree .small 324 z111 :=
  z110Ok.append z107Ok
def z112 : Cubes := (q2xInput.drop 112)
theorem z112Ok : Cover pMiddleThree .small 80 z112 :=
  (q2xDone.slice (a:=112) (m:=80) (by decide +kernel)).cover
def z113 : Cubes := (q3xInput.drop 0)
theorem z113Ok : Cover pMiddleThree .small 149 z113 :=
  (q3xDone.slice (a:=0) (m:=149) (by decide +kernel)).cover
def z114 : Cubes := (q17xInput.drop 6)
theorem z114Ok : Cover pMiddleThree .small 56 z114 :=
  (q17xDone.slice (a:=6) (m:=56) (by decide +kernel)).cover
def z115 : Cubes := (q30xInput.drop 136)
theorem z115Ok : Cover pMiddleThree .small 51 z115 :=
  (q30xDone.slice (a:=136) (m:=51) (by decide +kernel)).cover
def z116 : Cubes := (q35xInput.drop 101)
theorem z116Ok : Cover pMiddleThree .small 1 z116 :=
  (q35xDone.slice (a:=101) (m:=1) (by decide +kernel)).cover
def z117 : Cubes := (q37xInput.drop 108)
theorem z117Ok : Cover pMiddleThree .small 12 z117 :=
  (q37xDone.slice (a:=108) (m:=12) (by decide +kernel)).cover
def z118 : Cubes := (q40xInput.drop 0)
theorem z118Ok : Cover pMiddleThree .small 1 z118 :=
  (q40xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z119 : Cubes := (q43xInput.drop 111)
theorem z119Ok : Cover pMiddleThree .small 58 z119 :=
  (q43xDone.slice (offset:=111) (m:=58) (by decide +kernel)).apply (z111Ok.routeTo (v:=(q43xLeft.drop 111)) (code:=0x013600c900c70093009700920091009000b9008d00890132008601300084012f012e012b0072012a0129012801270126005501230122004a004800400120003d00e6011e011d011a0033002d002a0027011701160020001e011300db0019001700140011000e00090007009b0004009a000100d4) (by decide +kernel) (by decide +kernel)) (z111Ok.routeTo (v:=(q43xRight.drop 111)) (code:=0x00d000fa00c800990098009600950094008f008e008a00f800870131008500830082012c007600750070006f006d005e00560054004c004b0049004100eb00e7003c003a0039003600340032002b0028011800230021001f001d001c001a001800150012000f000a000800060005000300020000) (by decide +kernel) (by decide +kernel))
def z120 : Cubes := (q49xInput.drop 74)
theorem z120Ok : Cover pMiddleThree .small 70 z120 :=
  (q49xDone.slice (offset:=74) (m:=70) (by decide +kernel)).apply (z111Ok.routeTo (v:=(q49xLeft.drop 74)) (code:=0x010c010a010801060104008b00f9008800f600f500f40080007e007d007b007900770074007300f200f100f000ef006b006a00680066006400620060005f005c005b00ee005800520051004f004d0046004400ed00ea00e900e800e500e4003800e3003700e200e10030002e00e000df0025002400de00dd00dc013b00da00d900d8009c00d7001300d6000c) (by decide +kernel) (by decide +kernel)) (z111Ok.routeTo (v:=(q49xRight.drop 74)) (code:=0x010d010b010901070105008c00b800f700b400b300b20081007f012d007c007a007800b100f300b0007100af006e006c00ae0069006700650063006100ad005d00ac005900aa005300a90050004e00470045004200a7003f003e003b00a5011c011b00a400a300350031002f002c0029002600a0011500220114009f009e001b0112009d001601110010000d) (by decide +kernel) (by decide +kernel))
def z121 : Cubes := (q54xInput.drop 76)
theorem z121Ok : Cover pMiddleThree .small 19 z121 :=
  (q54xDone.slice (offset:=76) (m:=19) (by decide +kernel)).apply (z111Ok.routeTo (v:=(q54xLeft.drop 76)) (code:=0x01370135014301420141013401330140013f013e005a01240057004300ec011f013c0119000b) (by decide +kernel) (by decide +kernel)) (z111Ok.routeTo (v:=(q54xRight.drop 76)) (code:=0x00d100cf00ce00cd00cc00cb00ca00b700b600b5012500ab013d012100a800a600a200a100d5) (by decide +kernel) (by decide +kernel))
def z122 : Cubes := (q58xInput.drop 70)
theorem z122Ok : Cover pMiddleThree .small 15 z122 :=
  (q58xDone.slice (offset:=70) (m:=15) (by decide +kernel)).apply (z111Ok.routeTo (v:=(q58xLeft.drop 70)) (code:=0x00d2010f010e010301020101010000ff00fe00fd00fc00fb013a01390138) (by decide +kernel) (by decide +kernel)) (z111Ok.routeTo (v:=(q58xRight.drop 70)) (code:=0x00c6011000d300c500c400c300c200c100c000bf00be00bd00bc00bb00ba) (by decide +kernel) (by decide +kernel))
def z123 : Cubes := z112.append 80 z113
theorem z123Ok : Cover pMiddleThree .small 229 z123 :=
  z112Ok.append z113Ok
def z124 : Cubes := z114.append 56 z115
theorem z124Ok : Cover pMiddleThree .small 107 z124 :=
  z114Ok.append z115Ok
def z125 : Cubes := z116.append 1 z117
theorem z125Ok : Cover pMiddleThree .small 13 z125 :=
  z116Ok.append z117Ok
def z126 : Cubes := z118.append 1 z119
theorem z126Ok : Cover pMiddleThree .small 59 z126 :=
  z118Ok.append z119Ok
def z127 : Cubes := z120.append 70 z121
theorem z127Ok : Cover pMiddleThree .small 89 z127 :=
  z120Ok.append z121Ok
def z128 : Cubes := z123.append 229 z124
theorem z128Ok : Cover pMiddleThree .small 336 z128 :=
  z123Ok.append z124Ok
def z129 : Cubes := z125.append 13 z126
theorem z129Ok : Cover pMiddleThree .small 72 z129 :=
  z125Ok.append z126Ok
def z130 : Cubes := z127.append 89 z122
theorem z130Ok : Cover pMiddleThree .small 104 z130 :=
  z127Ok.append z122Ok
def z131 : Cubes := z128.append 336 z129
theorem z131Ok : Cover pMiddleThree .small 408 z131 :=
  z128Ok.append z129Ok
def z132 : Cubes := z131.append 408 z130
theorem z132Ok : Cover pMiddleThree .small 512 z132 :=
  z131Ok.append z130Ok
def z133 : Cubes := (q3xInput.drop 149)
theorem z133Ok : Cover pMiddleThree .small 43 z133 :=
  (q3xDone.slice (a:=149) (m:=43) (by decide +kernel)).cover
def z134 : Cubes := q4xInput
theorem z134Ok : Cover pMiddleThree .small 192 z134 :=
  q4xDone.cover
def z135 : Cubes := q5xInput
theorem z135Ok : Cover pMiddleThree .small 192 z135 :=
  q5xDone.cover
def z136 : Cubes := (q6xInput.drop 0)
theorem z136Ok : Cover pMiddleThree .small 13 z136 :=
  (q6xDone.slice (a:=0) (m:=13) (by decide +kernel)).cover
def z137 : Cubes := (q17xInput.drop 62)
theorem z137Ok : Cover pMiddleThree .small 96 z137 :=
  (q17xDone.slice (a:=62) (m:=96) (by decide +kernel)).cover
def z138 : Cubes := (q30xInput.drop 187)
theorem z138Ok : Cover pMiddleThree .small 5 z138 :=
  (q30xDone.slice (a:=187) (m:=5) (by decide +kernel)).cover
def z139 : Cubes := (q31xInput.drop 0)
theorem z139Ok : Cover pMiddleThree .small 67 z139 :=
  (q31xDone.slice (a:=0) (m:=67) (by decide +kernel)).cover
def z140 : Cubes := (q35xInput.drop 102)
theorem z140Ok : Cover pMiddleThree .small 11 z140 :=
  (q35xDone.slice (a:=102) (m:=11) (by decide +kernel)).cover
def z141 : Cubes := (q37xInput.drop 120)
theorem z141Ok : Cover pMiddleThree .small 8 z141 :=
  (q37xDone.slice (a:=120) (m:=8) (by decide +kernel)).cover
def z142 : Cubes := (q40xInput.drop 1)
theorem z142Ok : Cover pMiddleThree .small 1 z142 :=
  (q40xDone.slice (a:=1) (m:=1) (by decide +kernel)).cover
def z143 : Cubes := (q43xInput.drop 169)
theorem z143Ok : Cover pMiddleThree .small 104 z143 :=
  (q43xDone.slice (offset:=169) (m:=104) (by decide +kernel)).apply (z132Ok.routeTo (v:=(q43xLeft.drop 169)) (code:=0x01f001ef01ee01eb01ea011a0118011601140111010f00e200de010200fd00fa00f800f600f400f200ef00ed00eb00e900d900d700d500e500d100c6014500c3014400c000bd00ba00b7014000b4013f00af00ac00aa00a700a2009f009900930091008c008a0089008700850080007b007800750073007101340060005f005b00540052004c01c501c3012d01bd01b901b7003d017b01b501b4003601b1012800330031002f002b01ad00290024002101a8001f001d01a4001401a0000c0120011f01630004011e0160011d015d0000) (by decide +kernel) (by decide +kernel)) (z132Ok.routeTo (v:=(q43xRight.drop 169)) (code:=0x01ff0157015601550154011b01190117011501120110010e0104010300fe00fb00f900f700f500f300f000ee00ec00ea00e800d800d600e600d200c700c500c400c200c100be00bb00b800b600b500b100b000ad00ab00a800a300a0009a00940092008d008b01e8008800860081007c007900760074007201d000610064005c00550053004d01c601c4004501be01ba01b8003e017c01b601e3003701b201e1003400320030002c01ae002a0025002201a90023001e01a5001501a1000d000a01640008000501620161015f00020001) (by decide +kernel) (by decide +kernel))
def z144 : Cubes := (q49xInput.drop 144)
theorem z144Ok : Cover pMiddleThree .small 97 z144 :=
  (q49xDone.slice (offset:=144) (m:=97) (by decide +kernel)).apply (z132Ok.routeTo (v:=(q49xLeft.drop 144)) (code:=0x00e401fd01fb01f901f701f501f301f101500113010c010b010901080106010000db00d400e700cf00ce00cc00cb00ca00c900c800bf00bc00b900b200ae00a900a600a400a1009d009b009700950090008e018d00820138007e018b00770189006f006d006c006a00690067006501cc00620130005d01850050004e004a00490048004700440043012b00420041017f003b003901e200350173017201710170001b00190124016d0012016c016a01690010019b016701660165000b000900060003) (by decide +kernel) (by decide +kernel)) (z132Ok.routeTo (v:=(q49xRight.drop 144)) (code:=0x011c01fe01fc01fa01f801f601f401f2019500e3010d00e1010a00e00107010100dc014c00d300d0014b00cd014a01480147014601430142014100b3018e013e013d00a501d8009e009c0098009601e9008f008400830139007f007a018a0070013501d201d101cf01ce00680066013301cb0131005e005a0051004f01c201c101c001bf01e601bc012c01e501bb01e4003c003a012a017901aa002001a701a6001c001a012501a200130011016b019e019c0168000f01210199019801de0007015e) (by decide +kernel) (by decide +kernel))
def z145 : Cubes := (q54xInput.drop 95)
theorem z145Ok : Cover pMiddleThree .small 48 z145 :=
  (q54xDone.slice (offset:=95) (m:=48) (by decide +kernel)).apply (z132Ok.routeTo (v:=(q54xLeft.drop 95)) (code:=0x019701520196010500ff00fc0192019100f1018f01d701e7018c007d01d501d4006e0187006b006301ca005901c900570183005601c7004b00460040003f003801b30177002e002d0175002801ab0027002601df001800170016019f019d000e) (by decide +kernel) (by decide +kernel)) (z132Ok.routeTo (v:=(q54xRight.drop 95)) (code:=0x01580153015100df0194019300dd00da01900149013c013b013a01d601370136018801d3018601cd01320184012f005801c80182012e01810180017e017d017a0129017801b0017601af01ac0127017401e00126016f016e01a301230122019a) (by decide +kernel) (by decide +kernel))
def z146 : Cubes := (q58xInput.drop 85)
theorem z146Ok : Cover pMiddleThree .small 7 z146 :=
  (q58xDone.slice (offset:=85) (m:=7) (by decide +kernel)).apply (z132Ok.routeTo (v:=(q58xLeft.drop 85)) (code:=0x01dd01dc01db01ed01ec01da01d9) (by decide +kernel) (by decide +kernel)) (z132Ok.routeTo (v:=(q58xRight.drop 85)) (code:=0x015c015b015a014f014e0159014d) (by decide +kernel) (by decide +kernel))
def z147 : Cubes := z133.append 43 z134
theorem z147Ok : Cover pMiddleThree .small 235 z147 :=
  z133Ok.append z134Ok
def z148 : Cubes := z135.append 192 z136
theorem z148Ok : Cover pMiddleThree .small 205 z148 :=
  z135Ok.append z136Ok
def z149 : Cubes := z137.append 96 z138
theorem z149Ok : Cover pMiddleThree .small 101 z149 :=
  z137Ok.append z138Ok
def z150 : Cubes := z139.append 67 z140
theorem z150Ok : Cover pMiddleThree .small 78 z150 :=
  z139Ok.append z140Ok
def z151 : Cubes := z141.append 8 z142
theorem z151Ok : Cover pMiddleThree .small 9 z151 :=
  z141Ok.append z142Ok
def z152 : Cubes := z143.append 104 z144
theorem z152Ok : Cover pMiddleThree .small 201 z152 :=
  z143Ok.append z144Ok
def z153 : Cubes := z145.append 48 z146
theorem z153Ok : Cover pMiddleThree .small 55 z153 :=
  z145Ok.append z146Ok
def z154 : Cubes := z147.append 235 z148
theorem z154Ok : Cover pMiddleThree .small 440 z154 :=
  z147Ok.append z148Ok
def z155 : Cubes := z149.append 101 z150
theorem z155Ok : Cover pMiddleThree .small 179 z155 :=
  z149Ok.append z150Ok
def z156 : Cubes := z151.append 9 z152
theorem z156Ok : Cover pMiddleThree .small 210 z156 :=
  z151Ok.append z152Ok
def z157 : Cubes := z154.append 440 z155
theorem z157Ok : Cover pMiddleThree .small 619 z157 :=
  z154Ok.append z155Ok
def z158 : Cubes := z156.append 210 z153
theorem z158Ok : Cover pMiddleThree .small 265 z158 :=
  z156Ok.append z153Ok
def z159 : Cubes := z157.append 619 z158
theorem z159Ok : Cover pMiddleThree .small 884 z159 :=
  z157Ok.append z158Ok
def z160 : Cubes := (q6xInput.drop 13)
theorem z160Ok : Cover pMiddleThree .small 179 z160 :=
  (q6xDone.slice (a:=13) (m:=179) (by decide +kernel)).cover
def z161 : Cubes := q7xInput
theorem z161Ok : Cover pMiddleThree .small 192 z161 :=
  q7xDone.cover
def z162 : Cubes := (q8xInput.drop 0)
theorem z162Ok : Cover pMiddleThree .small 143 z162 :=
  (q8xDone.slice (a:=0) (m:=143) (by decide +kernel)).cover
def z163 : Cubes := (q17xInput.drop 158)
theorem z163Ok : Cover pMiddleThree .small 34 z163 :=
  (q17xDone.slice (a:=158) (m:=34) (by decide +kernel)).cover
def z164 : Cubes := (q18xInput.drop 0)
theorem z164Ok : Cover pMiddleThree .small 188 z164 :=
  (q18xDone.slice (a:=0) (m:=188) (by decide +kernel)).cover
def z165 : Cubes := (q31xInput.drop 67)
theorem z165Ok : Cover pMiddleThree .small 71 z165 :=
  (q31xDone.slice (a:=67) (m:=71) (by decide +kernel)).cover
def z166 : Cubes := (q35xInput.drop 113)
theorem z166Ok : Cover pMiddleThree .small 6 z166 :=
  (q35xDone.slice (a:=113) (m:=6) (by decide +kernel)).cover
def z167 : Cubes := (q37xInput.drop 128)
theorem z167Ok : Cover pMiddleThree .small 11 z167 :=
  (q37xDone.slice (a:=128) (m:=11) (by decide +kernel)).cover
def z168 : Cubes := (q43xInput.drop 273)
theorem z168Ok : Cover pMiddleThree .small 174 z168 :=
  (q43xDone.slice (offset:=273) (m:=174) (by decide +kernel)).apply (z159Ok.routeTo (v:=(q43xLeft.drop 273)) (code:=0x01b7021301b601b202680267026602650264026302620261026001b0020b01af020301ab020001fe01fb01f602d401a6033302d201ee019e01eb01e901e701e5019b01dc0196019502cd02ca019101cd018a036401cb018701c80186018502c5018301c202560180025502540179017801ba01b80171016f01660164015f015b03290152014e014c0326014601440141013d013b024e0137013201300125024b0112010b032101060104010000fe00fc00fa032002b700f700f400f200ef00eb024600dc02b600d9031f00d6031e0244031c00cd031a00c6031900c300c100b300a700a500a200a0009e023f0361023e031202a502a102a00085007e007a00780235007403040303006a00630230029a0300005d005b005902fd02fb02f902f6004f004c0046022b02f3003d028a0289003a0036003400320225034300270025002302e9001e001c033e0013021a02e0000e000a0005000300020000) (by decide +kernel) (by decide +kernel)) (z159Ok.routeTo (v:=(q43xRight.drop 273)) (code:=0x02170214033c020f037303720371036e036d033a0339026c036a01b1020c020a02040202020101ff01fc01fd01f901a702d301f001ef01ed01ec01ea01e801e601e101dd01d8036901d401d201cf01ce02c902c801cc02c601c901c701c601c502c401c3018e032b018d017d02c301c101bb01b901720170016701650160015c0155017a014f014d0327014701450142013e013c0325013801330131012603230113010c010801070105010100ff00fd00fb02b800f900f800f500f300f000ec00ea00dd00db00da02b500d700d5031d02b000ce00ca00c702ae00c400c200b400a800a600a300a1009f02a6009500b000ac00ab02a2008a0086007f007b0079007500870309029d006b00640060029b005f005e005c005a02fe02fc02fa02f70050004d0047004302f4003e028b003c003b003700350033028602ed0028002600240340001f001d02e5001402e4033d000f000b0006027400110001) (by decide +kernel) (by decide +kernel))
def z169 : Cubes := (q49xInput.drop 241)
theorem z169Ok : Cover pMiddleThree .small 197 z169 :=
  (q49xDone.slice (offset:=241) (m:=197) (by decide +kernel)).apply (z159Ok.routeTo (v:=(q49xLeft.drop 241)) (code:=0x021501b501b401b302d9036f02d7020d020902080207020502d601f701a902d501f501f401f201f101a102d102d001e201e001df01de01db032e01d901d702ce0367036601d302cb01d0018b018801ca01c401bf018202c202c10181017e017b02c0017501bd01bc02bf016d016c016a016801620161015d01590157015601530328015001480143013f013901350134012e012c012b0129012701230121011f011d011c011a011801160115011402bc0110010f010e0322010d0109010200f600f100ed00e800e600e400e200e000de02b400d802b200d200d1031b00cf00cb00c800c500c000bf031600bd00bb00b900b700b600b500b1031400ae02aa024000a902a902a7009c009a0098009600930091023b0090008f035f02a4008c008800830080007c03060076007300710070029e006f006d0068006703570065006102990056029502f80054034f0051004e004a004800440292034d028e034b003f00380030034902880285002b002a028202200281021e0022034202800021002002e800180016027d0275) (by decide +kernel) (by decide +kernel)) (z159Ok.routeTo (v:=(q49xRight.drop 241)) (code:=0x021602120211021002da037002d8020e01ae01ad01ac020601fa01f801aa01a801a501a401f301a301a201a0019f01e3019a01990198032f019701da02cf01940193019202cc032c01d1018c018902c7018401c0025a025902580257017f017c01770176017401730253016e0252016b016901630251015e015a015802500154024f0151014903630140013a0136024d012f012d024c012a0128012401220120011e0324011b0119011702be02bd024a011102bb02ba024902b9010a01030248024700ee00e900e700e500e300e100df024502b300d400d302b100d002af00cc00c90243031802ad031700be00bc00ba00b802ac02ab00b2031500af00ad024100aa00a402a8009d009b0099009700940092023c036003110310008e02a300890084035a007d0307035902340072023303580231006e0069029c030103530062005703500296022d005502f5034e022c004b004900450042028f02f2028d004000390031034a002f03440284022402ef02210029021f02ec02eb02ea0341027f001b00190017000d0273) (by decide +kernel) (by decide +kernel))
def z170 : Cubes := (q54xInput.drop 143)
theorem z170Ok : Cover pMiddleThree .small 66 z170 :=
  (q54xDone.slice (offset:=143) (m:=66) (by decide +kernel)).apply (z159Ok.routeTo (v:=(q54xLeft.drop 143)) (code:=0x033b0338033703360335033403320331033001d601d5018f036501be014a03620313008d008b035e030d035d035c035b00820081029f00770305006c03550066005803510298029700530052029102900041034c028c002e002d03470345002c028302ee02e7027e001a033f001500120010000c02de027a000900080278000702760004) (by decide +kernel) (by decide +kernel)) (z159Ok.routeTo (v:=(q54xRight.drop 143)) (code:=0x02720270026f026e026d026b019d019c01e4032d03680190025b032a014b0242023d030f030e023a02390238030c0237030b030a02360308023203020356035402ff0352022f022e02940293022a022902f102280227034802870226034602f002230222021d021c02e6021b02e302e202e102df027c027b02dd027902190277021802dc) (by decide +kernel) (by decide +kernel))
def z171 : Cubes := (q58xInput.drop 92)
theorem z171Ok : Cover pMiddleThree .small 5 z171 :=
  (q58xDone.slice (offset:=92) (m:=5) (by decide +kernel)).apply (z159Ok.routeTo (v:=(q58xLeft.drop 92)) (code:=0x02db036c0269036b0271) (by decide +kernel) (by decide +kernel)) (z159Ok.routeTo (v:=(q58xRight.drop 92)) (code:=0x025f025e026a025d025c) (by decide +kernel) (by decide +kernel))
def z172 : Cubes := z160.append 179 z161
theorem z172Ok : Cover pMiddleThree .small 371 z172 :=
  z160Ok.append z161Ok
def z173 : Cubes := z162.append 143 z163
theorem z173Ok : Cover pMiddleThree .small 177 z173 :=
  z162Ok.append z163Ok
def z174 : Cubes := z164.append 188 z165
theorem z174Ok : Cover pMiddleThree .small 259 z174 :=
  z164Ok.append z165Ok
def z175 : Cubes := z166.append 6 z167
theorem z175Ok : Cover pMiddleThree .small 17 z175 :=
  z166Ok.append z167Ok
def z176 : Cubes := z168.append 174 z169
theorem z176Ok : Cover pMiddleThree .small 371 z176 :=
  z168Ok.append z169Ok
def z177 : Cubes := z170.append 66 z171
theorem z177Ok : Cover pMiddleThree .small 71 z177 :=
  z170Ok.append z171Ok
def z178 : Cubes := z172.append 371 z173
theorem z178Ok : Cover pMiddleThree .small 548 z178 :=
  z172Ok.append z173Ok
def z179 : Cubes := z174.append 259 z175
theorem z179Ok : Cover pMiddleThree .small 276 z179 :=
  z174Ok.append z175Ok
def z180 : Cubes := z176.append 371 z177
theorem z180Ok : Cover pMiddleThree .small 442 z180 :=
  z176Ok.append z177Ok
def z181 : Cubes := z178.append 548 z179
theorem z181Ok : Cover pMiddleThree .small 824 z181 :=
  z178Ok.append z179Ok
def z182 : Cubes := z181.append 824 z180
theorem z182Ok : Cover pMiddleThree .small 1266 z182 :=
  z181Ok.append z180Ok
def z183 : Cubes := (q8xInput.drop 143)
theorem z183Ok : Cover pMiddleThree .small 49 z183 :=
  (q8xDone.slice (a:=143) (m:=49) (by decide +kernel)).cover
def z184 : Cubes := q9xInput
theorem z184Ok : Cover pMiddleThree .small 192 z184 :=
  q9xDone.cover
def z185 : Cubes := q10xInput
theorem z185Ok : Cover pMiddleThree .small 192 z185 :=
  q10xDone.cover
def z186 : Cubes := (q11xInput.drop 0)
theorem z186Ok : Cover pMiddleThree .small 63 z186 :=
  (q11xDone.slice (a:=0) (m:=63) (by decide +kernel)).cover
def z187 : Cubes := (q18xInput.drop 188)
theorem z187Ok : Cover pMiddleThree .small 4 z187 :=
  (q18xDone.slice (a:=188) (m:=4) (by decide +kernel)).cover
def z188 : Cubes := q19xInput
theorem z188Ok : Cover pMiddleThree .small 192 z188 :=
  q19xDone.cover
def z189 : Cubes := (q20xInput.drop 0)
theorem z189Ok : Cover pMiddleThree .small 45 z189 :=
  (q20xDone.slice (a:=0) (m:=45) (by decide +kernel)).cover
def z190 : Cubes := (q31xInput.drop 138)
theorem z190Ok : Cover pMiddleThree .small 54 z190 :=
  (q31xDone.slice (a:=138) (m:=54) (by decide +kernel)).cover
def z191 : Cubes := (q32xInput.drop 0)
theorem z191Ok : Cover pMiddleThree .small 46 z191 :=
  (q32xDone.slice (a:=0) (m:=46) (by decide +kernel)).cover
def z192 : Cubes := (q35xInput.drop 119)
theorem z192Ok : Cover pMiddleThree .small 6 z192 :=
  (q35xDone.slice (a:=119) (m:=6) (by decide +kernel)).cover
def z193 : Cubes := (q37xInput.drop 139)
theorem z193Ok : Cover pMiddleThree .small 8 z193 :=
  (q37xDone.slice (a:=139) (m:=8) (by decide +kernel)).cover
def z194 : Cubes := (q39xInput.drop 0)
theorem z194Ok : Cover pMiddleThree .small 2 z194 :=
  (q39xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z195 : Cubes := (q43xInput.drop 447)
theorem z195Ok : Cover pMiddleThree .small 65 z195 :=
  (q43xDone.slice (offset:=447) (m:=65) (by decide +kernel)).apply (z182Ok.routeTo (v:=(q43xLeft.drop 447)) (code:=0x02fb04d704d504d30416006204150060005e02fa041202f9040e040c0059035f035a0358040904060404004d035500490354040100420040003f035204c604c5003c003a0036034a03f904c003f60028002604bb02ea03f103f003ef03ed034403eb001f0343001c034204ba001904b603400013000e04b404b20007000500020000) (by decide +kernel) (by decide +kernel)) (z182Ok.routeTo (v:=(q43xRight.drop 447)) (code:=0x04d904d804d604d40064006303640067041304d003630411005d005b005a040b035b035900520051004f004e004a040300480044004300410353040003ff0351003d003b00370030002f002d04bd0029002703f3034803f50347002a03ee03ec00210020001e001d001b03ea001a001600150014000f04b504b30008000600030001) (by decide +kernel) (by decide +kernel))
def z196 : Cubes := (q44xInput.drop 0)
theorem z196Ok : Cover pMiddleThree .small 248 z196 :=
  (q44xDone.slice (offset:=0) (m:=248) (by decide +kernel)).apply (z182Ok.routeTo (v:=(q44xLeft.drop 0)) (code:=0x02de02da02d102cf02cc02c802c602c102bf02b802b402b202b002ae02ac01fb032c032b032a0329032802a801f802a201f7029f029d029b0299029601f60293029101f5028a0289028701f4028502840281027f031f01f101f001ef031e01ed02740273027101eb026d026b01ea01e801e70265026301e60260025e025b0259025701e20253031d01df04a101de0250049f024701dc024301db01da01d8049b049a023901d50497023601d30234023101d1049401d001ce03c9022c04e504e4022a049301ca01c8049201c601c401c301c201c001be01bc01bb048e048d048b04e2048904870216048603be01b403bb01ae03ba03b9020e01ad01aa01a9020901a7048001a301a1019f019b0199019701920190047d018d01850181017c01760170047904770165016204760160015f015e015c015a015803ab0155014f03aa014904740472014701450143013f03a80470013a03a7013303a6046e046c03a5046b01130111039f0467039e010c010a010801040103039d00ff00fd00fb00f9039a0464030d039900ee00ec046100eb045e00e9030c045800cd00cb045200c400c2044e0394044d044c038a00b80388030500b6038700b10386044800ab0446037a030004dd0438008b043404320085008400830081042b042a007c042900730422041f04da0070041b006d006b041a) (by decide +kernel) (by decide +kernel)) (z182Ok.routeTo (v:=(q44xRight.drop 0)) (code:=0x02df02db02d202d002d502c902c702c202c002b902b502b302b102af02ad03e204eb04ea04e904e803da02a902a402a302a102a0029e029c029a02970295029402920298028e028d0288028c0286028b0282028001f2027b027a027901ee0278027503d7027201ec026e026c026a026802670266026402620261025f025c025a025801e3025401e004a2025204a00251024f024802460244049c01e103d1049e049d024004990498023d0235023c023204960495022f01cf023b022d04e603c6022b0229022801c90226049101c50223022201c101bf01bd0490048f021e048c04e3048a048802170215021201b50211048404830210020f03b80482020b020a01a801a601a401a201a0019c019a019801930191018f018e0186018201b301770171047a0478016601630161019601950194015d015b01590157015601500184018304750473014801460144014003a90471013b01390134017e0127046d0122011c0114011203a0010e010d0466010b01090105013e0100039c00fe00fc00fa046500f8046300f700ef00ed04620460045f00ea012100db00ce00cc00c600c500c300c000bf00be00bc00b9044b0389044a00b700b300b2044900af00ac00a4043a043903780377008c0435043300aa00a900a800820443009b007d043e0074042d0420041c0086006f006e006c0068) (by decide +kernel) (by decide +kernel))
def z197 : Cubes := (q49xInput.drop 438)
theorem z197Ok : Cover pMiddleThree .small 74 z197 :=
  (q49xDone.slice (offset:=438) (m:=74) (by decide +kernel)).apply (z182Ok.routeTo (v:=(q49xLeft.drop 438)) (code:=0x00a200a0009c03840098009600950380043b042f0087007f037503740079007703730371042604240423036e0072036c042104db036a0369006904180366006104cf040f04cd0057036002f6035d035c005304cb04c90357035604c7004b004502f304c302ef00380350034e0032003103fa034b04c104be002b04bc03f200240346034504b70011001003e7033c000c033b0004) (by decide +kernel) (by decide +kernel)) (z182Ok.routeTo (v:=(q49xRight.drop 438)) (code:=0x00a300a1009d009a0099009703040093037c0376042c0080007e007b007a00780075037204270425036f02fe04dc036d02fd041d036b006a02fc0368036703650410036104ce0058005602f7035e00550054040a04ca0408040704c8004c004602f402f202f000390034034f003302ed034d034c03f704bf002c03f402eb00250023002202e9001202e6033d02e504b0000a0338) (by decide +kernel) (by decide +kernel))
def z198 : Cubes := (q50xInput.drop 0)
theorem z198Ok : Cover pMiddleThree .small 129 z198 :=
  (q50xDone.slice (offset:=0) (m:=129) (by decide +kernel)).apply (z182Ok.routeTo (v:=(q50xLeft.drop 0)) (code:=0x02d803e502d302c302bd02bc02ba02b601fd01fc04aa02aa04f004ed02a603d802a5028f0283027d04a30276026f0269025d025503d5024d024b024902450241023e03d0023a0238023702330230022e01cc03c5022702240220021f021c021b021a03c2021803bf0213048501b004e001ab01a5019d018b01890187017f03b3017d017a0179017801740172016e016c016b016903af03ae02050203020201530151014d014b014a03140141013c013701350130012e012c012a012801250123011f011d011b01190117011503a201100106010100f500f3039800f000e800e700e500e300dd00dc00d900d700d300d100cf039500c7038f038d00b4038500ad00a5) (by decide +kernel) (by decide +kernel)) (z182Ok.routeTo (v:=(q50xRight.drop 0)) (code:=0x02d9020102d4020002be01ff02bb02b701fe032002ab03e404f104ee02a701fa01f9029001f3027e027c0277027001e903d6025601dd024e024c024a03d20242023f01d903cf03cc01d401d203cb03ca01cd01cb01c70225022103c4021d03c301ba01b903c001b6021401b201b101af01ac031b019e018c018a01880180031803b1017b047c03b001750173016f016d047b016a0168016704df03ac016401540152014e014c031603150142013d013801360131012f012d012b0129012601240120011e0313011a0311031003a304de0107010200f600f400f200f10397045d00e600e400de030b00da00d800d400d200d000c900c80390038e00b500b000ae00a6) (by decide +kernel) (by decide +kernel))
def z199 : Cubes := (q54xInput.drop 209)
theorem z199Ok : Cover pMiddleThree .small 111 z199 :=
  (q54xDone.slice (offset:=209) (m:=111) (by decide +kernel)).apply (z182Ok.routeTo (v:=(q54xLeft.drop 209)) (code:=0x02dc02d602cd02ca02c404a904a704ef03e103e003df04a503de03dd03dc03db032701e403d303ce03cd03c7021901b704e103bc020d020c020802070206047f047e03b202040132046a01180116010f03a1039b00e200e100e000df00d600d5039600ca0454045300c10450044f039200bd00bb00ba00a7009f009e038200940441009204400091037e037d043c0090008f008e008d008a00890088007603700071041900660065005f0362005c04cc00500047003e04c403fc04c20035002e034904b8034100180017033f000d04b104af04ae000b04ab03e6033a0009) (by decide +kernel) (by decide +kernel)) (z182Ok.routeTo (v:=(q54xRight.drop 209)) (code:=0x02dd02d702ce02cb02c503e304a80337033603350334033203310330032f032e032d01e503d401d701d603c803c101b8031c03bd03b703b603b503b40481031a0319031703ad046f031203a404690468030f030e045c045b045a045904570456030a04550309030804510307030603930391038c038b044704450444038303810442037f0303043f03020301043d037b03790437043604310430042e042802ff041e04d204d10417041402f8040d02f50405040203fe03fd02f102ee03fb03f802ec04b902e803e903e802e7033e02e402e302e204ad04ac02e102e00339) (by decide +kernel) (by decide +kernel))
def z200 : Cubes := (q58xInput.drop 97)
theorem z200Ok : Cover pMiddleThree .small 6 z200 :=
  (q58xDone.slice (offset:=97) (m:=6) (by decide +kernel)).apply (z182Ok.routeTo (v:=(q58xLeft.drop 97)) (code:=0x04ec04a6033304a403d904e7) (by decide +kernel) (by decide +kernel)) (z182Ok.routeTo (v:=(q58xRight.drop 97)) (code:=0x032603250324032303220321) (by decide +kernel) (by decide +kernel))
def z201 : Cubes := z183.append 49 z184
theorem z201Ok : Cover pMiddleThree .small 241 z201 :=
  z183Ok.append z184Ok
def z202 : Cubes := z185.append 192 z186
theorem z202Ok : Cover pMiddleThree .small 255 z202 :=
  z185Ok.append z186Ok
def z203 : Cubes := z187.append 4 z188
theorem z203Ok : Cover pMiddleThree .small 196 z203 :=
  z187Ok.append z188Ok
def z204 : Cubes := z189.append 45 z190
theorem z204Ok : Cover pMiddleThree .small 99 z204 :=
  z189Ok.append z190Ok
def z205 : Cubes := z191.append 46 z192
theorem z205Ok : Cover pMiddleThree .small 52 z205 :=
  z191Ok.append z192Ok
def z206 : Cubes := z193.append 8 z194
theorem z206Ok : Cover pMiddleThree .small 10 z206 :=
  z193Ok.append z194Ok
def z207 : Cubes := z195.append 65 z196
theorem z207Ok : Cover pMiddleThree .small 313 z207 :=
  z195Ok.append z196Ok
def z208 : Cubes := z197.append 74 z198
theorem z208Ok : Cover pMiddleThree .small 203 z208 :=
  z197Ok.append z198Ok
def z209 : Cubes := z199.append 111 z200
theorem z209Ok : Cover pMiddleThree .small 117 z209 :=
  z199Ok.append z200Ok
def z210 : Cubes := z201.append 241 z202
theorem z210Ok : Cover pMiddleThree .small 496 z210 :=
  z201Ok.append z202Ok
def z211 : Cubes := z203.append 196 z204
theorem z211Ok : Cover pMiddleThree .small 295 z211 :=
  z203Ok.append z204Ok
def z212 : Cubes := z205.append 52 z206
theorem z212Ok : Cover pMiddleThree .small 62 z212 :=
  z205Ok.append z206Ok
def z213 : Cubes := z207.append 313 z208
theorem z213Ok : Cover pMiddleThree .small 516 z213 :=
  z207Ok.append z208Ok
def z214 : Cubes := z210.append 496 z211
theorem z214Ok : Cover pMiddleThree .small 791 z214 :=
  z210Ok.append z211Ok
def z215 : Cubes := z212.append 62 z213
theorem z215Ok : Cover pMiddleThree .small 578 z215 :=
  z212Ok.append z213Ok
def z216 : Cubes := z214.append 791 z215
theorem z216Ok : Cover pMiddleThree .small 1369 z216 :=
  z214Ok.append z215Ok
def z217 : Cubes := z216.append 1369 z209
theorem z217Ok : Cover pMiddleThree .small 1486 z217 :=
  z216Ok.append z209Ok
def z218 : Cubes := (q11xInput.drop 63)
theorem z218Ok : Cover pMiddleThree .small 129 z218 :=
  (q11xDone.slice (a:=63) (m:=129) (by decide +kernel)).cover
def z219 : Cubes := q12xInput
theorem z219Ok : Cover pMiddleThree .small 192 z219 :=
  q12xDone.cover
def z220 : Cubes := q13xInput
theorem z220Ok : Cover pMiddleThree .small 192 z220 :=
  q13xDone.cover
def z221 : Cubes := (q14xInput.drop 0)
theorem z221Ok : Cover pMiddleThree .small 31 z221 :=
  (q14xDone.slice (a:=0) (m:=31) (by decide +kernel)).cover
def z222 : Cubes := (q20xInput.drop 45)
theorem z222Ok : Cover pMiddleThree .small 147 z222 :=
  (q20xDone.slice (a:=45) (m:=147) (by decide +kernel)).cover
def z223 : Cubes := q21xInput
theorem z223Ok : Cover pMiddleThree .small 192 z223 :=
  q21xDone.cover
def z224 : Cubes := (q22xInput.drop 0)
theorem z224Ok : Cover pMiddleThree .small 123 z224 :=
  (q22xDone.slice (a:=0) (m:=123) (by decide +kernel)).cover
def z225 : Cubes := (q32xInput.drop 46)
theorem z225Ok : Cover pMiddleThree .small 108 z225 :=
  (q32xDone.slice (a:=46) (m:=108) (by decide +kernel)).cover
def z226 : Cubes := (q35xInput.drop 125)
theorem z226Ok : Cover pMiddleThree .small 39 z226 :=
  (q35xDone.slice (a:=125) (m:=39) (by decide +kernel)).cover
def z227 : Cubes := (q37xInput.drop 147)
theorem z227Ok : Cover pMiddleThree .small 11 z227 :=
  (q37xDone.slice (a:=147) (m:=11) (by decide +kernel)).cover
def z228 : Cubes := (q39xInput.drop 2)
theorem z228Ok : Cover pMiddleThree .small 16 z228 :=
  (q39xDone.slice (a:=2) (m:=16) (by decide +kernel)).cover
def z229 : Cubes := (q40xInput.drop 2)
theorem z229Ok : Cover pMiddleThree .small 1 z229 :=
  (q40xDone.slice (a:=2) (m:=1) (by decide +kernel)).cover
def z230 : Cubes := (q41xInput.drop 0)
theorem z230Ok : Cover pMiddleThree .small 2 z230 :=
  (q41xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z231 : Cubes := (q44xInput.drop 248)
theorem z231Ok : Cover pMiddleThree .small 244 z231 :=
  (q44xDone.slice (offset:=248) (m:=244) (by decide +kernel)).apply (z217Ok.routeTo (v:=(q44xLeft.drop 248)) (code:=0x02dd02db048d02c901ee02be02bc01eb02b905c402b805c302b601e90485054f01e601e5054c05c005bc034902a8054a01e202a201d9033a02870280027e027a026a01c301c10458045502570251024f024d0247024401bb0242023c023a01b702370235053b0538022701ab01a7033602170214019802120335042d0195033401920190018e018b020b0187017d017b017901730170016d016a0168016401620160015e015c052b0528020505af01560152014f014d05220148014601410201040c013a013705a8013305a7051c012805160513011305110111010f050c01f801f6050a01f30100050903ef0506050500f003e4050004ff04fd04fb00ea04f904f700e3032300e100df00dd00db00da00d801f100ce00cc04ed03c904e904e7059c04e504e3059800c004e1059404de059104dc00b500b2030e00af00ab00a6009d04d804d6058a04d304d1009a04cf057d057b00940091008d0089008603a304cc04ca04c804c704c504c304c1007d04be007804bb057604b9057400720071006e006c006a00680061005f04b604b504af04ad04ab04aa0057005500530051004e02f3004a04a8004700440042003e056c003c0039003704a304a0049e049d002702ef02ec049a036c049804960022001d056300180011000c000a000802e1048e035300000345) (by decide +kernel) (by decide +kernel)) (z217Ok.routeTo (v:=(q44xRight.drop 248)) (code:=0x02de02dc02da02ca02c502bf02bd01ec0489055602c4048a02c005550486055005c205c1035105cd05cb05b7047802a7054802a301df01d702880281027f027b026b025b01c202750259025802520250024e0248024501bc0243023d023b01b802380236053c022b022801b101a801a50218021501990213022602100196019401930191018f018c020c0188017e017c017a01740171016e016b0169016501630161015f0208052c05290206015a015701530150014e014c0149014705210202040d04090138013501340130051d012905170514011405120112011005a901fa01f7050b01f4051f051b05080507012600f105020501051a04fe04fc00eb04fa04f800e403fd00e200e000de00dc04f300d901f203d300cd04ee04eb04ea04e8059d04e604e4059900c104e2059504df059204dd00b600b300b100b000ac00a7009e058c04d7058b04d404d2009b0581057e057c00950092008e008a03a503a404d5058404c90579057a04c404cd00930577039804bc039204ba0575008c008b006f0088006b00690062006004b70571057004ae04ac056f0058005600540052004f004c004b056e004800450043003f056d003d003a0038056904a1049f0568037300260567049c036f049b0497002a001e0564001900120354000b000900060005000400010346) (by decide +kernel) (by decide +kernel))
def z232 : Cubes := (q50xInput.drop 129)
theorem z232Ok : Cover pMiddleThree .small 232 z232 :=
  (q50xDone.slice (offset:=129) (m:=232) (by decide +kernel)).apply (z217Ok.routeTo (v:=(q50xLeft.drop 129)) (code:=0x048c02cd02cb048b048702b102b002af02ae047f02ac047e05bd05ba05b80479034a05c8034801e30476047502980296029101dc01da0290028f028e0469028c0465028602840279026801cb046201c8026504600260025f01c4025d0451023e0239044e0233023201b201b0044605b5022a022901a2043f05b302210220021b019e019c0430042e05300189018501830180017f017701750424016f016c015d042105b1015801550151014a0144014204160414020001ff05ac013e01fc05aa013c040701360131032d012a0401011f011d011b01190115010e010d01f9010801060104010201f503f900fc03f000f900f8032803e903e800ee03e200e700e604f5032103db03da01f000d400d200d100cb031a03ce00c800c600c400c304e003c000be00bc00bb03bd00b900b8058f058d03b700ad03b300a903b200a400a203af009f00990582009803ab03a7008f03a6008503a000810300039d039c039700750393039000660064038e038c0572005e04b40386005b0050004900460041004002f003780376056b056a003b00330031002f002802ed036b00240366002303640020001f001c001b05660565035f035d001702e804940493035b0561035900130560055f000e000d000700030002) (by decide +kernel) (by decide +kernel)) (z217Ok.routeTo (v:=(q50xRight.drop 129)) (code:=0x02d202ce02cc02c101ea02b2048304820481048002ad02aa05be05bb05b9034d034c05c9034b01e4047701e1029902970292033b01db046c01d8046a01d5028d01d301d2028501d101cc046301ca01c901c701c6026101c5045f025e024c01b9033901b6023401b501b3044a01ae044301ad01ac01a301a105b4043d043c021c019f019d05b2042f0197018a0186018401810333017801760172033204230422015b041d015903300523014b0145014305ae04150413041205ad013f01fd05ab032f013904060132032e012b01270120011e011c011a01160510050f010a010901070105010305a500ff03f503f100fa03ed032900f300f203e300ed03e003de04f6032203dc059f00d5031d00d303d503d0031b03cf03c800c700c503c4059703c100bf00bd03bf03be03bb03ba0590058e0311030d04db00aa00a800a500a300a0030b05860583058003ac03a80090008703a100830082030104c204bf007700760394007000670065006302f9038a0389038704b202f50380037f037c037b037a02f104a7037704a604a50375003400320030036d02ee0499036803670365002103630362036102ea03600495001a035e035c02e9001602e60015035a049200140491000f05590358035703560355) (by decide +kernel) (by decide +kernel))
def z233 : Cubes := (q54xInput.drop 320)
theorem z233Ok : Cover pMiddleThree .small 192 z233 :=
  (q54xDone.slice (offset:=320) (m:=192) (by decide +kernel)).apply (z217Ok.routeTo (v:=(q54xLeft.drop 320)) (code:=0x025502530452024b024a02460241023f05b6044d0231044b022f04480447022e053d022d0442022c0441044002250223022205370536043a021f04390438021e021d021a043505320433021902160211020f052f020e052e020d052d0427020a02090166041f0207041e05b0041b041a02040524020301540411041001fe01fb013d013b0408012f012e012d012c012401230121051905a603ff05150117010b050d03fb03fa03f800fe00fd03f300fb03ee03ec00f700f600f403e700ef03e505a400ec00e803df00e505a205a104f204f105a003d803d700d600d000cf03d203d1059e00ca00c903ca04ec03c703c603c5059b059a00c20596059300ba00b700b403b603b500ae03b103b000a1009c05890588058704d0058503ad057f0097009604ce03a200840080007f04c60578007e007c007b007a0079007403950073006d038f0573038d038b005d04b3005c04b003850383005a0059004d037d037900360035002e002d002c002b00290025036905620010055d048f055c055b055a) (by decide +kernel) (by decide +kernel)) (z217Ok.routeTo (v:=(q54xRight.drop 320)) (code:=0x0453025401bd04500540044f01ba0240033801b4053f044c0230044901af0445053e0444053a0539033701aa01a9022401a601a4043e043b0535053401a0043705330436019b0434019a043205310431042c018d042b042a0429042801820426042501670420052a05270331041c0526041905250418041701400520040f040e040b040a051e0405040404030402012504000122032c032b0518011803fe010c050e03fc0101032a03f703f603f403f20504032703eb03ea00f5050303e60326032503e100e9032403dd05a304f4032000d7031f03d9031e03d604f003d404ef031c031903cd03cc03cb031803170316031503c3031403c20313031203bc03b903b80310030f03b4030c04da04d903ae030a03090308030703060305030403aa03a90303030204cb039f039e02ff02fe04c0039b039a04bd0399039602fd039104b802fc02fb02fa02f8038802f704b102f602f403840382038104a9037e02f2037404a404a2037203710370036e036a02eb02e70490055e02e502e402e302e2) (by decide +kernel) (by decide +kernel))
def z234 : Cubes := (q55xInput.drop 0)
theorem z234Ok : Cover pMiddleThree .small 65 z234 :=
  (q55xDone.slice (offset:=0) (m:=65) (by decide +kernel)).apply (z217Ok.routeTo (v:=(q55xLeft.drop 0)) (code:=0x02df02d802d602d405c702d0055802c6055705c602c205c502ba02b702b502b4055204840551054e054d05cc05ca054b054902a6047302a502a40470046f02a1046d029e029c029b0293046b028b0467028a02890282027c027802760274027302710270026e026c02690544026402620543025c045b054204590457025a04560256) (by decide +kernel) (by decide +kernel)) (z217Ok.routeTo (v:=(q55xRight.drop 0)) (code:=0x02e002d902d702d501ef02d102cf02c7034401ed02c3034302bb04880554055301e802b301e7033d02ab0350034f034e033c047401e00472047101de01dd046e02a0029f029d0547029401d6046801d4046605460283027d0464054501d001cf027201ce026f026d01cd026604610263045e045d045c01c0045a01bf054101be0454) (by decide +kernel) (by decide +kernel))
def z235 : Cubes := (q58xInput.drop 103)
theorem z235Ok : Cover pMiddleThree .small 10 z235 :=
  (q58xDone.slice (offset:=103) (m:=10) (by decide +kernel)).apply (z217Ok.routeTo (v:=(q58xLeft.drop 103)) (code:=0x02c805bf047d047c047b047a0347029a02770249) (by decide +kernel) (by decide +kernel)) (z217Ok.routeTo (v:=(q58xRight.drop 103)) (code:=0x02d30352034203410340033f033e02a902950267) (by decide +kernel) (by decide +kernel))
def z236 : Cubes := z218.append 129 z219
theorem z236Ok : Cover pMiddleThree .small 321 z236 :=
  z218Ok.append z219Ok
def z237 : Cubes := z220.append 192 z221
theorem z237Ok : Cover pMiddleThree .small 223 z237 :=
  z220Ok.append z221Ok
def z238 : Cubes := z222.append 147 z223
theorem z238Ok : Cover pMiddleThree .small 339 z238 :=
  z222Ok.append z223Ok
def z239 : Cubes := z224.append 123 z225
theorem z239Ok : Cover pMiddleThree .small 231 z239 :=
  z224Ok.append z225Ok
def z240 : Cubes := z226.append 39 z227
theorem z240Ok : Cover pMiddleThree .small 50 z240 :=
  z226Ok.append z227Ok
def z241 : Cubes := z228.append 16 z229
theorem z241Ok : Cover pMiddleThree .small 17 z241 :=
  z228Ok.append z229Ok
def z242 : Cubes := z230.append 2 z231
theorem z242Ok : Cover pMiddleThree .small 246 z242 :=
  z230Ok.append z231Ok
def z243 : Cubes := z232.append 232 z233
theorem z243Ok : Cover pMiddleThree .small 424 z243 :=
  z232Ok.append z233Ok
def z244 : Cubes := z234.append 65 z235
theorem z244Ok : Cover pMiddleThree .small 75 z244 :=
  z234Ok.append z235Ok
def z245 : Cubes := z236.append 321 z237
theorem z245Ok : Cover pMiddleThree .small 544 z245 :=
  z236Ok.append z237Ok
def z246 : Cubes := z238.append 339 z239
theorem z246Ok : Cover pMiddleThree .small 570 z246 :=
  z238Ok.append z239Ok
def z247 : Cubes := z240.append 50 z241
theorem z247Ok : Cover pMiddleThree .small 67 z247 :=
  z240Ok.append z241Ok
def z248 : Cubes := z242.append 246 z243
theorem z248Ok : Cover pMiddleThree .small 670 z248 :=
  z242Ok.append z243Ok
def z249 : Cubes := z245.append 544 z246
theorem z249Ok : Cover pMiddleThree .small 1114 z249 :=
  z245Ok.append z246Ok
def z250 : Cubes := z247.append 67 z248
theorem z250Ok : Cover pMiddleThree .small 737 z250 :=
  z247Ok.append z248Ok
def z251 : Cubes := z249.append 1114 z250
theorem z251Ok : Cover pMiddleThree .small 1851 z251 :=
  z249Ok.append z250Ok
def z252 : Cubes := z251.append 1851 z244
theorem z252Ok : Cover pMiddleThree .small 1926 z252 :=
  z251Ok.append z244Ok
def z253 : Cubes := (q14xInput.drop 31)
theorem z253Ok : Cover pMiddleThree .small 161 z253 :=
  (q14xDone.slice (a:=31) (m:=161) (by decide +kernel)).cover
def z254 : Cubes := (q15xInput.drop 0)
theorem z254Ok : Cover pMiddleThree .small 83 z254 :=
  (q15xDone.slice (a:=0) (m:=83) (by decide +kernel)).cover
def z255 : Cubes := (q22xInput.drop 123)
theorem z255Ok : Cover pMiddleThree .small 69 z255 :=
  (q22xDone.slice (a:=123) (m:=69) (by decide +kernel)).cover
def z256 : Cubes := q23xInput
theorem z256Ok : Cover pMiddleThree .small 192 z256 :=
  q23xDone.cover
def z257 : Cubes := (q24xInput.drop 0)
theorem z257Ok : Cover pMiddleThree .small 131 z257 :=
  (q24xDone.slice (a:=0) (m:=131) (by decide +kernel)).cover
def z258 : Cubes := (q32xInput.drop 154)
theorem z258Ok : Cover pMiddleThree .small 38 z258 :=
  (q32xDone.slice (a:=154) (m:=38) (by decide +kernel)).cover
def z259 : Cubes := (q33xInput.drop 0)
theorem z259Ok : Cover pMiddleThree .small 32 z259 :=
  (q33xDone.slice (a:=0) (m:=32) (by decide +kernel)).cover
def z260 : Cubes := (q35xInput.drop 164)
theorem z260Ok : Cover pMiddleThree .small 28 z260 :=
  (q35xDone.slice (a:=164) (m:=28) (by decide +kernel)).cover
def z261 : Cubes := (q36xInput.drop 0)
theorem z261Ok : Cover pMiddleThree .small 15 z261 :=
  (q36xDone.slice (a:=0) (m:=15) (by decide +kernel)).cover
def z262 : Cubes := (q37xInput.drop 158)
theorem z262Ok : Cover pMiddleThree .small 17 z262 :=
  (q37xDone.slice (a:=158) (m:=17) (by decide +kernel)).cover
def z263 : Cubes := (q39xInput.drop 18)
theorem z263Ok : Cover pMiddleThree .small 13 z263 :=
  (q39xDone.slice (a:=18) (m:=13) (by decide +kernel)).cover
def z264 : Cubes := (q40xInput.drop 3)
theorem z264Ok : Cover pMiddleThree .small 1 z264 :=
  (q40xDone.slice (a:=3) (m:=1) (by decide +kernel)).cover
def z265 : Cubes := (q41xInput.drop 2)
theorem z265Ok : Cover pMiddleThree .small 3 z265 :=
  (q41xDone.slice (a:=2) (m:=3) (by decide +kernel)).cover
def z266 : Cubes := (q44xInput.drop 492)
theorem z266Ok : Cover pMiddleThree .small 20 z266 :=
  (q44xDone.slice (offset:=492) (m:=20) (by decide +kernel)).apply (z252Ok.routeTo (v:=(q44xLeft.drop 492)) (code:=0x03f205a4048c001c0461001a059e059d059b0017049c03f00596000b0009000700020000045e045a) (by decide +kernel) (by decide +kernel)) (z252Ok.routeTo (v:=(q44xRight.drop 492)) (code:=0x05a605a5001e001d0462001b059f0019059c0018001400210597000c000a000800030001045f045b) (by decide +kernel) (by decide +kernel))
def z267 : Cubes := (q45xInput.drop 0)
theorem z267Ok : Cover pMiddleThree .small 422 z267 :=
  (q45xDone.slice (offset:=0) (m:=422) (by decide +kernel)).apply (z252Ok.routeTo (v:=(q45xLeft.drop 0)) (code:=0x03ec03e903e70779077803e403e203df03da03d8067a07750678058f077403cf03ce03cc03cb03c903c703c203c003be03bd03bc03ba03b803b603b403b203b003ae03ac03a803a603a403a203a0039e039c039b03970396039303910389038703850383021e058a076e0676021a076c021907690674037f0673037e037c037a06710670036f036d036c0369036703630361035a0358035603540350034e034c034a03480346034403420340033e033c033603340332033003280324031c031a03180316031403120218030c030603040766057e076507640480047f047c047b047a030202fc02f602f402f202170667021006650761075f044f020d02ef075d075b0758077e02e902e702e502e302e102df02dd02db02d902d502d302d102cf02cc02ca02c802c602c202c002bd02bb066302b902b70478047602b102ad02ab020c020b0205065e065c065b07540752057602a701ff01fd01fb02a502a3029f029c029a0750029702960294029302910290028e028d028b02830281074c074a027f07480572027d027b01f601f5065401f401f201f001ee01ed06520745074401e901e8064f01e6064d074307420740073f0270026f01e3073c056d073a073902680736077c073502650263056805670566026101dd01d8025d056401d501d301cf01c901c301c206470646072f072c01c0072a0727025301b601ad025001ac024e055e024b01a801a601a401a0019b01990198055c07220440019406400193063e071c071a063b0719017d017b01720171016f01640557023a015d015901540153054f0143014206350710013d013c013b070c012d01240122011c011b0540011801140234053d022a01090104061b0227010000fe00f100ee00ed06130610060d060c00e100e0060700db00d9051d060305ff06da00ca00c500c200c0050f050e06d406d306d100be00bc047500b500b2041d05ef05ed06c005eb06be05e806bd00a3009d009c04f604140099009705db05da0410040f04ed06af008b008600830081047304710080007f040e05cf05ce06a404dd007705ca006c006b006400620058046d046b005605c60698040003ff069405bf0052005003fc04c3004c049b05ba04990498046805b5003e03f8003b00390037003505b3049603f7002705a803f30494049204910463) (by decide +kernel) (by decide +kernel)) (z252Ok.routeTo (v:=(q45xRight.drop 0)) (code:=0x03ed03ea03e8077a03e603e503e303e003db03d907770776067903d1078503d003e103cd03de03ca03c803c303c103bf03dd03dc03bb03b903b703b503b303b103af03ad03a903a703a503a303a1039f039d03d7039803d603d50392038a038803860384058e077207710677021b076d076b076a06750380058d03c4037d037b067203790370036e058c036a036803640362035b0359035703550351034f034d034b03490347034503430341033f033d033703350333033103290325031d031b0319031703150313066f030d030703050487048604850484066b066a06690668077f030302fd02f702f502f3076302160211066607620760020f020e02f0075e075c075902eb02ea02e802e602e402e202e002de02dc02da02d602d402d202d002cd02cb02c902c702c302c102be02bc066402ba02b80479047702b202ae02ac066102120578065f065d02aa0755075302a902a8020001fe01fc02d802a402d7029d029b0299029802ce029502c5029202c4028f02bf028c02840282074d074b02800749027e02b4027c01f701fa065a065301f301f101ef06590658075102a601ea0651065006570289074f077d0741074e02880287073e073d026d073b026c026907370267056902660264027a06560279026201de01d9025e025a01d601d401d001ca01c40649064807310730072d0644072b0256025401b701ae02510641024f024d024c01cc01a701a501c1019c019a072507240723019701950721063f0720071d071b0248024701b0017c01730245017001650243023b015e015a018c063a0146018a07160715055a013e06340633070d012e01250123011d0240023f0119011502350230022b010a062406fb0228010100ff00f200ef022606230611060e061f00e2060b022400dc00da051e0614060005fd00f000c600c302210526052506d505f806d206e800bd00b800b600ce06db00af05ee06c104fd05ea05e905e600a4009e00bf04f704f5009a009805dc06b405d904f204ee06b0008c0087008400820474047200940093007e05d006ae06a904de007805cb04d404d3006500630059046e046c005705c705c504ce04cd05c10692005f005104c4004f004d004405bb049a0041046905b6003f003d003c003a003800360689002d0031002805b004aa0497049304950465) (by decide +kernel) (by decide +kernel))
def z268 : Cubes := (q50xInput.drop 361)
theorem z268Ok : Cover pMiddleThree .small 151 z268 :=
  (q50xDone.slice (offset:=361) (m:=151) (by decide +kernel)).apply (z252Ok.routeTo (v:=(q50xLeft.drop 361)) (code:=0x06e9022505220223022200d806e506e300d406e206e106df00d100d006dc00cb06d9051500c900c8051306d600c10424050a05f906d00509022000ba05f400b306cb06ca05f106c906c705060505041704ff00aa04fb06bb05e200a200a0009f06b906b8009b05e005de06b5009506b304ef009106b1009004eb06ac06aa04e9008d008a00880085007c04e206a604df007a06a3040704dc04db06a10079069e00750073069c04d704d500710070006e006d04d2005d005c005a046f069604cc069504ca06900054068e005304c5068d04c004bf004a00470046004500430042046a05b804ba03fa004004b805b205b1068804b40030002f0685002e046604b104b004ae068304ac04ab049d048e046404a90022001f0681059a04a7067f067d067b0010000f000600040460045c) (by decide +kernel) (by decide +kernel)) (z252Ok.routeTo (v:=(q50xRight.drop 361)) (code:=0x06090523060805210520042a06e606e400d5051b060106e000d206de06dd00cc05170516051406d806d7051205110425050b042105f706cf06ce00bb05f500b405080507041e041c06c806c606c50418050004fe04fc05e304f904f800a106ba05e104160415041204f406b604f304f104f0009206b204ec05d706ad04ea05d404e804e704e604e5007d06a804e104e006a50409040805cd06a204da06a0069f00760074040405c904d60072069b006f04030061005e04d1005b047005c405c304cb069104c9068f04c703fd04c604c204c1068c04be004804bd04bc068b04bb049e05b905b703fb04b900340033003204b604b50687068604b30684046703f505af04af04ad0682002b0490048f048d05a304a8002005a0001600150598067e067c059504a304a00005049f045d) (by decide +kernel) (by decide +kernel))
def z269 : Cubes := (q51xInput.drop 0)
theorem z269Ok : Cover pMiddleThree .small 203 z269 :=
  (q51xDone.slice (offset:=0) (m:=203) (by decide +kernel)).apply (z252Ok.routeTo (v:=(q51xLeft.drop 0)) (code:=0x03eb03d403d203c503aa03990394038f038d038b058b0586021c037703750373036b0365035f035d035c0352033a0338032e032c032a032603220320031e05820581030e030a078407820780047e047d030002fe02fa02f8057a0213057902ec02b5066202af020a020602040756020102a10575029e057302850747027401f801eb027305710570026b056a064c01e101df0734025c056301cd0562056101c701c5025802570729072801be01bc01ba01b801b401b10642024901ab01aa01a901a301a1019e055d0196071e018f018d06390717055901880186018401790177024601740558016a016602410161023e055502390554015f015b01570155055201500551014c014b0149071101470144070e02380140013f0237070a013a054b0630062f05490548013207090543012901280120011602320231053f0707053e06290705022f022d022c0700010f010d010c010b05380625010801060105053405330620061e06fd0229061c00fb052e052d06f606f4052c00f500f400f306f100eb06ef00ea00e8052800e600e500e3060a00dd0524) (by decide +kernel) (by decide +kernel)) (z252Ok.routeTo (v:=(q51xRight.drop 0)) (code:=0x0592021f03d303c603ab039a03950390038e038c04550587021d037803760374045203660360035e07670353033b0339032f032d032b032703230321031f03110310030f030b057f0783078104830482030102ff02fb02f90215021402f1075a02b602b302b00660020705770203020202a202a00574028a028601f9044d044a01ec01e701e501e4056c056b073801e201e001da0733044801ce064a01cb01c801c60259072e0560064301bf01bd01bb01b901b501b201af024a044504440443044101a2019f019d055b071f0190018e018b07180714018901870185017a017801760175016c016b01670242016205560637071201600553015c0158015601520151014f014d043e014a0148043d0145070f054e0141054d070b063206310138054a013501340133062d05450544012a05420121011702330113062a07080112070601110703022e070207010110010e0439053a0539053705360107053501030622062106fe010206fc061d00fc052f061606f706f5061500f6052b06f306f200ec0431042e060f052900e706eb00e400df00de06ea) (by decide +kernel) (by decide +kernel))
def z270 : Cubes := (q55xInput.drop 65)
theorem z270Ok : Cover pMiddleThree .small 162 z270 :=
  (q55xDone.slice (offset:=65) (m:=162) (by decide +kernel)).apply (z252Ok.routeTo (v:=(q55xLeft.drop 65)) (code:=0x077b059007730770076f05880381058405830371076803080580057d057c057b02ed07570208027707460655064e0272026e0260025f025b056501d107320645025502520726063c019101820180017e016d01680244023d023c0636014e01390136062e01310130012f012b01270126011e02360704053c053b06ff0626053206fa06f9053106f8061900fd00fa00f800f706f006ee052a00e906ec0527051f060606e700d700d6051c00d300cf051900cd051800c700c4051005fa050c05f600b706cd06cc00b100b006c406c306c200ae00ad00ac00ab06bf00a906bc00a700a600a506b7009605dd008f008e06ab008905d204e404e3007b06a705cc04d9069d006900680066006004cf069906970055069304c8004e004b004905b4068a04b205ae002c05ab0029002600250024002305a10680001300120011000e000d05940593) (by decide +kernel) (by decide +kernel)) (z252Ok.routeTo (v:=(q55xRight.drop 65)) (code:=0x045905910458045704560589038205850454037204530309048804810451045002ee044e02090278044c044b0449056f056e01dc01db064b01d701d204470446055f01b30442063d019201830181017f016e0169016307130638043f0550054c0137043c0547062c0546012c0541062b011f011a043b043a06280627043804370436061a0435043404330530061800f9061704320430042f061206ed042d042c042b04290605060404280602051a042705fe042605fc05fb04230422050d00b905f30420041f05f205f0041b041a041905ec050405030502050105e704fa00a805e505e4041305df041105d805d605d505d3040d040c040b05d1040a0406040504d8006a05c80067069a04d00402040105c205c003fe05be05bd05bc03f904b703f603f405ad05ac002a05aa05a905a705a203f1059904a604a504a404a204a103ef03ee) (by decide +kernel) (by decide +kernel))
def z271 : Cubes := (q58xInput.drop 113)
theorem z271Ok : Cover pMiddleThree .small 5 z271 :=
  (q58xDone.slice (offset:=113) (m:=5) (by decide +kernel)).apply (z252Ok.routeTo (v:=(q58xLeft.drop 113)) (code:=0x066e066d066c0271026a) (by decide +kernel) (by decide +kernel)) (z252Ok.routeTo (v:=(q58xRight.drop 113)) (code:=0x048b048a048902760275) (by decide +kernel) (by decide +kernel))
def z272 : Cubes := z253.append 161 z254
theorem z272Ok : Cover pMiddleThree .small 244 z272 :=
  z253Ok.append z254Ok
def z273 : Cubes := z255.append 69 z256
theorem z273Ok : Cover pMiddleThree .small 261 z273 :=
  z255Ok.append z256Ok
def z274 : Cubes := z257.append 131 z258
theorem z274Ok : Cover pMiddleThree .small 169 z274 :=
  z257Ok.append z258Ok
def z275 : Cubes := z259.append 32 z260
theorem z275Ok : Cover pMiddleThree .small 60 z275 :=
  z259Ok.append z260Ok
def z276 : Cubes := z261.append 15 z262
theorem z276Ok : Cover pMiddleThree .small 32 z276 :=
  z261Ok.append z262Ok
def z277 : Cubes := z263.append 13 z264
theorem z277Ok : Cover pMiddleThree .small 14 z277 :=
  z263Ok.append z264Ok
def z278 : Cubes := z265.append 3 z266
theorem z278Ok : Cover pMiddleThree .small 23 z278 :=
  z265Ok.append z266Ok
def z279 : Cubes := z267.append 422 z268
theorem z279Ok : Cover pMiddleThree .small 573 z279 :=
  z267Ok.append z268Ok
def z280 : Cubes := z269.append 203 z270
theorem z280Ok : Cover pMiddleThree .small 365 z280 :=
  z269Ok.append z270Ok
def z281 : Cubes := z272.append 244 z273
theorem z281Ok : Cover pMiddleThree .small 505 z281 :=
  z272Ok.append z273Ok
def z282 : Cubes := z274.append 169 z275
theorem z282Ok : Cover pMiddleThree .small 229 z282 :=
  z274Ok.append z275Ok
def z283 : Cubes := z276.append 32 z277
theorem z283Ok : Cover pMiddleThree .small 46 z283 :=
  z276Ok.append z277Ok
def z284 : Cubes := z278.append 23 z279
theorem z284Ok : Cover pMiddleThree .small 596 z284 :=
  z278Ok.append z279Ok
def z285 : Cubes := z280.append 365 z271
theorem z285Ok : Cover pMiddleThree .small 370 z285 :=
  z280Ok.append z271Ok
def z286 : Cubes := z281.append 505 z282
theorem z286Ok : Cover pMiddleThree .small 734 z286 :=
  z281Ok.append z282Ok
def z287 : Cubes := z283.append 46 z284
theorem z287Ok : Cover pMiddleThree .small 642 z287 :=
  z283Ok.append z284Ok
def z288 : Cubes := z286.append 734 z287
theorem z288Ok : Cover pMiddleThree .small 1376 z288 :=
  z286Ok.append z287Ok
def z289 : Cubes := z288.append 1376 z285
theorem z289Ok : Cover pMiddleThree .small 1746 z289 :=
  z288Ok.append z285Ok
def z290 : Cubes := (q15xInput.drop 83)
theorem z290Ok : Cover pMiddleThree .small 109 z290 :=
  (q15xDone.slice (a:=83) (m:=109) (by decide +kernel)).cover
def z291 : Cubes := (q16xInput.drop 0)
theorem z291Ok : Cover pMiddleThree .small 27 z291 :=
  (q16xDone.slice (a:=0) (m:=27) (by decide +kernel)).cover
def z292 : Cubes := (q24xInput.drop 131)
theorem z292Ok : Cover pMiddleThree .small 61 z292 :=
  (q24xDone.slice (a:=131) (m:=61) (by decide +kernel)).cover
def z293 : Cubes := q25xInput
theorem z293Ok : Cover pMiddleThree .small 192 z293 :=
  q25xDone.cover
def z294 : Cubes := (q26xInput.drop 0)
theorem z294Ok : Cover pMiddleThree .small 8 z294 :=
  (q26xDone.slice (a:=0) (m:=8) (by decide +kernel)).cover
def z295 : Cubes := (q33xInput.drop 32)
theorem z295Ok : Cover pMiddleThree .small 82 z295 :=
  (q33xDone.slice (a:=32) (m:=82) (by decide +kernel)).cover
def z296 : Cubes := (q36xInput.drop 15)
theorem z296Ok : Cover pMiddleThree .small 48 z296 :=
  (q36xDone.slice (a:=15) (m:=48) (by decide +kernel)).cover
def z297 : Cubes := (q37xInput.drop 175)
theorem z297Ok : Cover pMiddleThree .small 8 z297 :=
  (q37xDone.slice (a:=175) (m:=8) (by decide +kernel)).cover
def z298 : Cubes := (q39xInput.drop 31)
theorem z298Ok : Cover pMiddleThree .small 9 z298 :=
  (q39xDone.slice (a:=31) (m:=9) (by decide +kernel)).cover
def z299 : Cubes := (q41xInput.drop 5)
theorem z299Ok : Cover pMiddleThree .small 1 z299 :=
  (q41xDone.slice (a:=5) (m:=1) (by decide +kernel)).cover
def z300 : Cubes := (q45xInput.drop 422)
theorem z300Ok : Cover pMiddleThree .small 90 z300 :=
  (q45xDone.slice (offset:=422) (m:=90) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q45xLeft.drop 422)) (code:=0x0043034602e202e0028802860285050105000644064204fb04fa04f9003300320641033904f704f604f5002f063f002c04f4002902de04f20309033804f104f003070335033402d8063e0331030502d602d4028302820021032f04e804e604e5001b04e20304032b04e102d1063b04dc0639063600150013030303250302030104d904d8030c02cc000e000a000902ca027c031c031b031a031904d204d104cf0630062f04cd062b00020001000004ca02c402c2) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q45xRight.drop 422)) (code:=0x0503050202e302e1003b0645050d050c050b050a04fd04fc050606480034033c0505004904f8064000310030002e002d002b002a02df003e003d003c033700280336002604ef02d904eb0332030602d702d5002500220330002004e904e7001f001c001a0019001802d302d204de04dd063a00170016001403260011032404da001002d0032302cd000f02ff02fe02cb04d404d7000d0634000c04d3063204d0031f031e04ce062c03150312031102c902c502c3) (by decide +kernel) (by decide +kernel))
def z301 : Cubes := (q46xInput.drop 0)
theorem z301Ok : Cover pMiddleThree .small 383 z301 :=
  (q46xDone.slice (offset:=0) (m:=383) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q46xLeft.drop 0)) (code:=0x027802730271026f026b02690267026502630261025f025d025b025904c202560254024d024b024902470245023f023d023b0239023702350233023104c0022e04bf022b02270225022300f3062804b70222022004b5021a04b40217021504ac04ab04aa020a02080206020404a9020101ff01fd01fb01eb01e901e4049801e001de01dc02ba06c6049201d4048a061c06c3048504820619048006170616047f047e047d0479047701c201be01bc0613046f01b801b6061206110610046c046b060d046a046801b401b301b201b001ae01ac01ab01aa01a9046501a601a401a301a106c10461019f019d019c019b0199019706c00460045f045e045d05fd05fb044404430441043f043d043b04390190018e04370435018a04310188018605fa018401820180017e017c017305f705f602b202b100ee05f3041a05f105f004130170016e0411040f016a016501630161015b01570151014f00eb06b8014b014a014900ea00e902ae00e8040303fd03f800e705e900e500e406ce05e606cd05e401420140013f013e013d013b0139013705e303df03de06b203dd05e00134013306b00131012f012d012c012a03d900e205dc03d700e000df03d605d805d6012705d405d205d105d003cb01240122012003c605ce011b011902a905cc02a805c803c105c500d505be06a706a503b205bb00d203b100d000cf0112011005b502a606a0010b00ca00c400c105ac05a800c000bf05a600bd05a500bc05a205a1059f059d059c069d059b069c0599069b0596069905940592039c00b9039b00b500b300b200af00ae0396058e058d058c010205870585039400aa00a7057f057e057c057905770575038e00a1056f056d009f009d0098009600f9056906810566056500f80561055f055d029c067c06780552008c054e054d037c008600f5066f0546007e007c007b03720541066c053f053c053906640537053603690076065c0074007205330532006e006b052e02900064036105270526035b06570520051f035a005e051c005a051b0056028a051805170516034d050e0507004a0045030a) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q46xRight.drop 0)) (code:=0x0279027402720270026c026a02680266026402620260025e025c025a025802570255024e024c024a024802460240023e023c023a02380236023402320230022f022d022c022802260224062904c604b8024f022104b6021b021902180216020e020d020c020b02090207020502030202020001fe01fc01ec01ea01e501e201e101df01dd00f10627061e01d504b3061d061b048604a706260481061804a604a504a404a3047a047801f801bf01bd0614047001f501b7062306220621049a060f060e060c046901ee01ed046601b101af01ad01e801e701e601a801a701a501e301da0608046201a0019e01d901d8019a019802fd02fc02fb02bd02bc05fe06bc0445019204420440043e043c043a0191018f04380436018b043201890187042e018501830181017f017d0193042706ba044c044b017205f4041b05f2041904140171016f04120410016b016601640162015c01580152042b014e014d014c042a0429041e041d00ed05eb041c03fe05ea00ec05ef00e605e8016905ee040c05e5016701410160015f015e013c013a013805ed015605e206b305e106b90155015406b101320153012e0150012b03da00e305dd06ae00e105db05da05d905d7012805d505d303cc06ab05cf012501230121011e011d011c011a05cd00de05ca03c205c706a900d605bf05bd06a603b305bc05ba05b900d1011401130111010f05b306a1010c05cb00c505c405c300d400d305a700be05c205c105a305c0011605a0059e03af06a405b805b7059a05980597069a0595059300cd00cc00b600cb00b405b403970106010e058f05b205b10103010a0586010000ab058205800393057d057a05780576038f00a20570056e00a0009e0099009700fa056a06820567009400ff05620560055e067d068803800553008d054f037d0088008700f6067e054703820542066d00f4037f067605510675053a0550054a037b036a0085065d00750083053403670081006c052f052d0362065a0528006305250524052100620061005f0359005b06530057035005190055034f0052050f0508004b00460044) (by decide +kernel) (by decide +kernel))
def z302 : Cubes := (q51xInput.drop 203)
theorem z302Ok : Cover pMiddleThree .small 194 z302 :=
  (q51xDone.slice (offset:=203) (m:=194) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q51xLeft.drop 203)) (code:=0x027702760275026d04c504c304c1025202500243022904bd04b9021e021c06ca0213021004b104a801db049504940491048f01d601d201d001ce01cb06c2061a048301c701c50615047b060b0463060406030451044d044a0448044605f901780176017404280421041f04150409040605ec03ff03f903f403f206b503ec03eb03e605de03d2012903cd03c503c400db03c300d900d703bf03bd05c603ba03b803b60118011703ad069f00c600c205ae05ad03a8069e03a503a303a1039f01040101069200ad00ac00a80690068f0392057b00a3068b06890574068500950680067f0387038500930091067b067a0679008e037e037a06700378066e02990375066a05400295036d0665053806610660065e006f036500690067006502e9035f035d0655051d005c0353035206510351064c034a00500649004f004d0348004702e60041003f02e403420340064304fe00380037003502dc02da04ed0333030d0023032d032c063c04df0638063702ce03220300000b031d03180005062d031304cb02c7) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q51xRight.drop 203)) (code:=0x04c8062a04c7026e06cb04c402c0025302510244022a04be04ba021f021d00f202140211020f01fa0497049606c706c5049001d701d301d101cf01cc01ca02b701c901c801c6047c01c401a2060902f402f30452044e00ef04490447017b01790177017502b3042204200416040a040702af040003fa03f503f303f003ed06b403e703d803d303ce06ac00dd00dc06aa00da05c900d803c003be03bc03bb03b903b703b503b406a200c900c700c303ab03aa03a905a903a603a403a203a001050395058902a302a100a90584058300a600a500a4068c068a068706860568038a03890563038603830092055a05590558055706730082054803790377029a0376066b037102960667066602930662036c03680366006d006a0068006602ea0360035e05220654005d0354028b0652064f034c034b064b064a0349004e004c064703450344004002e503430341033f033e0039033d003602dd02db04ee04ec030e0024032e063d032a027f04db032902cf027e04d606330006030b0317062e031404cc02c8) (by decide +kernel) (by decide +kernel))
def z303 : Cubes := (q55xInput.drop 227)
theorem z303Ok : Cover pMiddleThree .small 206 z303 :=
  (q55xDone.slice (offset:=227) (m:=206) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q55xLeft.drop 227)) (code:=0x027a06cc024104bb021206c904af04ad06c801f901f701f601f4049e01f301f201f101f001ef0620061f048d06c4048b01cd0487048401c301c101c0047201bb01ba01b901b50464060706d106d006cf06060605045b045a06bf045806be06bd06020601060005ff04540453044f05fc018d018c042f042d042c02ec02eb06bb05f8042505f504230417016d016c0168015d015a015906b7040103fb03f606b603f10148014701460145014403e40143013603e00135013005df06af03d403d103cf012603c8011f06a8011500ce03ae010d05b005af05aa03a7039e00bb00ba039d00b800b701090108010700b100b0058a058806910581068e00fe00fd068d06840571009c009b009a00fc00fb0683056400f7055b008f038106770554008b008a0089067100840545007f037403730543007a06690668036f007900780077036b065f007300710070036403630659052b06580529035c065600600059005802e802e70650034e0513051200540053064d0051004800420646003a033a04f3002704ea001e001d04e0001206350321000800070004000304c902c6) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q55xRight.drop 227)) (code:=0x027b02c1024204bc04b202bf04b004ae02be04a204a104a0049f0625049d0624049c049b049902bb0493048e02b9048c0489048802b804760475047404730471046e046d0467060a02fa02f902f802f702f602f5045c02f202f1045902b602b5045701960456019504550194045000f004340433043002f002ef02ee02ed02b4017a042602b004240418040e040d040b04080405040402ad040203fc03f702ac05e703ef03ee03ea03e903e803e503e303e203e103dc03db02ab02aa03d506ad03d003ca03c903c702a703b006a305b603ac00c802a505ab05a4069806970696069505910694039a0693039903980590058b02a402a202a0029f03910390029e05730572056c056b038d038c038b029d03880384055c0090029b055605550674054c0672054b0549029800800297007d05440370053e053d0294053b036e066302920535065b053105300291028f052c028e028d052a028c0523051e0358035703560355051a05150514064e051105100289050905040347028704ff033b02840308028104e404e3028003280327027d04d50320031606310310030f) (by decide +kernel) (by decide +kernel))
def z304 : Cubes := z290.append 109 z291
theorem z304Ok : Cover pMiddleThree .small 136 z304 :=
  z290Ok.append z291Ok
def z305 : Cubes := z292.append 61 z293
theorem z305Ok : Cover pMiddleThree .small 253 z305 :=
  z292Ok.append z293Ok
def z306 : Cubes := z294.append 8 z295
theorem z306Ok : Cover pMiddleThree .small 90 z306 :=
  z294Ok.append z295Ok
def z307 : Cubes := z296.append 48 z297
theorem z307Ok : Cover pMiddleThree .small 56 z307 :=
  z296Ok.append z297Ok
def z308 : Cubes := z298.append 9 z299
theorem z308Ok : Cover pMiddleThree .small 10 z308 :=
  z298Ok.append z299Ok
def z309 : Cubes := z300.append 90 z301
theorem z309Ok : Cover pMiddleThree .small 473 z309 :=
  z300Ok.append z301Ok
def z310 : Cubes := z302.append 194 z303
theorem z310Ok : Cover pMiddleThree .small 400 z310 :=
  z302Ok.append z303Ok
def z311 : Cubes := z304.append 136 z305
theorem z311Ok : Cover pMiddleThree .small 389 z311 :=
  z304Ok.append z305Ok
def z312 : Cubes := z306.append 90 z307
theorem z312Ok : Cover pMiddleThree .small 146 z312 :=
  z306Ok.append z307Ok
def z313 : Cubes := z308.append 10 z309
theorem z313Ok : Cover pMiddleThree .small 483 z313 :=
  z308Ok.append z309Ok
def z314 : Cubes := z311.append 389 z312
theorem z314Ok : Cover pMiddleThree .small 535 z314 :=
  z311Ok.append z312Ok
def z315 : Cubes := z313.append 483 z310
theorem z315Ok : Cover pMiddleThree .small 883 z315 :=
  z313Ok.append z310Ok
def z316 : Cubes := z314.append 535 z315
theorem z316Ok : Cover pMiddleThree .small 1418 z316 :=
  z314Ok.append z315Ok
def z317 : Cubes := (q16xInput.drop 27)
theorem z317Ok : Cover pMiddleThree .small 54 z317 :=
  (q16xDone.slice (a:=27) (m:=54) (by decide +kernel)).cover
def z318 : Cubes := (q26xInput.drop 8)
theorem z318Ok : Cover pMiddleThree .small 184 z318 :=
  (q26xDone.slice (a:=8) (m:=184) (by decide +kernel)).cover
def z319 : Cubes := (q27xInput.drop 0)
theorem z319Ok : Cover pMiddleThree .small 30 z319 :=
  (q27xDone.slice (a:=0) (m:=30) (by decide +kernel)).cover
def z320 : Cubes := (q33xInput.drop 114)
theorem z320Ok : Cover pMiddleThree .small 40 z320 :=
  (q33xDone.slice (a:=114) (m:=40) (by decide +kernel)).cover
def z321 : Cubes := (q36xInput.drop 63)
theorem z321Ok : Cover pMiddleThree .small 29 z321 :=
  (q36xDone.slice (a:=63) (m:=29) (by decide +kernel)).cover
def z322 : Cubes := (q37xInput.drop 183)
theorem z322Ok : Cover pMiddleThree .small 7 z322 :=
  (q37xDone.slice (a:=183) (m:=7) (by decide +kernel)).cover
def z323 : Cubes := (q39xInput.drop 40)
theorem z323Ok : Cover pMiddleThree .small 1 z323 :=
  (q39xDone.slice (a:=40) (m:=1) (by decide +kernel)).cover
def z324 : Cubes := (q40xInput.drop 4)
theorem z324Ok : Cover pMiddleThree .small 2 z324 :=
  (q40xDone.slice (a:=4) (m:=2) (by decide +kernel)).cover
def z325 : Cubes := (q46xInput.drop 383)
theorem z325Ok : Cover pMiddleThree .small 129 z325 :=
  (q46xDone.slice (offset:=383) (m:=129) (by decide +kernel)).apply (z316Ok.routeTo (v:=(q46xLeft.drop 383)) (code:=0x053400c200c000bf00bd00b300ae00ab0070047100a402fa00a2009f0467052001bb046102e3051c051b051905170512009b045c02d201b4045804570455050d045200930450044e0508050601b101ae044b01ad04460444044304fb04f80060005c005901a8043e04f500580056005404f1008d043a04ee04ec0438043604350434043304e704e5004e004c004700420040003e0208020604e0042c042a04290039020404260198042404d404d204200031041c002a0196027604cd041704cc041401930025026c0021001e021e0260021c01fc040d02190218001304c8024d04c601f104c5040504c301ed00050401000204bf04be022001ea01e901e301e101df) (by decide +kernel) (by decide +kernel)) (z316Ok.routeTo (v:=(q46xRight.drop 383)) (code:=0x054200d000c100cf00be00b400af00ac0071047200a5031100a300a004740473006e051e02e405230522051a05180513009c0098009e0459050f02ce0456050e045300940451044f050905070502044d044c02b902b4044504fe04fc04f90061005d005a04400501043c04470057005504ff0090043b04ef04fa0442043704ea04f704e804f604e6005b004d004800430041042e042d020704e104df04dd04dc003a02050427042b04d704d504d30421003204cf002b028504d1027f042304d00415002700260411002f002e04190418021d0277040e0254040c0014040a040904c701f20408040604c401ee00060402000304c104c0023301ec01eb01e401e201e0) (by decide +kernel) (by decide +kernel))
def z326 : Cubes := (q47xInput.drop 0)
theorem z326Ok : Cover pMiddleThree .small 99 z326 :=
  (q47xDone.slice (offset:=0) (m:=99) (by decide +kernel)).apply (z316Ok.routeTo (v:=(q47xLeft.drop 0)) (code:=0x0181017f03f803f7017b017a03f601780174017201710170016d016b03f00169016501630160015d015b015904b30154014801460144013a01340132008703d403d004ad01dc0129057c057a011b011201d8057604a204a1049f0571049e049c049b04990497056e056c056b056a0568010e05670108010601050103049500fa00f900f705650564056305620561056000f30556055400ed0490055000e700e500e100df054a00da048c048a00d9054300d300d1053f00cc020e020d020c020b0483007f01c8) (by decide +kernel) (by decide +kernel)) (z316Ok.routeTo (v:=(q47xRight.drop 0)) (code:=0x018a0180017d017c01890188017901870186017301850184016e016c016a0183016601640182015e015c015a04b40155014901470145013b0135013303ec015803d104ae0157012a057d057b011c0113008604ac03cb04ab04a005850581049d04a8049a04980580056d057f057e056901280577011a01070119010404a700fb011100f80380037f037e037d037c021600f40557055500ee0552055100e800e600e200e000de00db0549048b0364054400d400d2054000cd054e054d054c054b048d00800083) (by decide +kernel) (by decide +kernel))
def z327 : Cubes := (q51xInput.drop 397)
theorem z327Ok : Cover pMiddleThree .small 115 z327 :=
  (q51xDone.slice (offset:=397) (m:=115) (by decide +kernel)).apply (z316Ok.routeTo (v:=(q51xLeft.drop 397)) (code:=0x0318031603120072006f052500a70521006d046502f501b502f202f002ed009d00690514045b05100096009502cd050b02c6006802c10065050302bc01af044a009102b502b301a9043f02aa04f302a7008c043902a201a3029d0052021001a104e30291019c028e003c003b003604da04d80203003504250199028404d60422041d0030002c02020200021f01ff041602740413026d04cb02670265001c001b001601fd01fa01f901f7021b021a01f601f5040b0250024e0010000b018f024402420240000a0008023b023901f0023604c202340232022c022b02170226022401e504bc0221) (by decide +kernel) (by decide +kernel)) (z316Ok.routeTo (v:=(q51xRight.drop 397)) (code:=0x031903170313007301bd030702fd02f9046602f601b701b602f302f1051d02db02da05150511045a02d002cf01b3050c050a02c502c20066050402bd01b00064050001ab04fd01aa02ab043d02a902a802a601a504ed01a404e9029c008801a202930292019d04de028a0289003704db04d9020f019b0286019a01970281027e041e027d002d00290201041a0278027501950028026e026b02680266026104ca0017001501fb025701f8025602550253025200110191024f024a000c0190040702430241023f0009023c023a0007000404030235018d022d03ff03fe0227022501e604bd0222) (by decide +kernel) (by decide +kernel))
def z328 : Cubes := (q52xInput.drop 0)
theorem z328Ok : Cover pMiddleThree .small 88 z328 :=
  (q52xDone.slice (offset:=0) (m:=88) (by decide +kernel)).apply (z316Ok.routeTo (v:=(q52xLeft.drop 0)) (code:=0x018b0588017e04b603ea01560152015001420140013d0138013603d5058603d201310130012e012601250122011f0117011603ba0115011403b703b4056603870385055f04940493055c00f5055a00f100ef037b0491037703730371036a0368036500dc0363054801cf0360035f0084035c0545035a035800cb034d034b0081007d007b053e053d03430481053b0340033f053905370535053200ba00b900b800b7007900770075052c0320031e0529) (by decide +kernel) (by decide +kernel)) (z316Ok.routeTo (v:=(q52xRight.drop 0)) (code:=0x018c03f904bb04b703eb03e40153015101430141013e0139013703d604b004af058404aa012f012701d901230120011803bc03bb03b903b801d7057301010388038600f602150214055d01d4055b00f200f004920553037803740372054f036901d100dd0489036201d0036105470085035d035b04860359034f01cd034c0082007e007c034603440482053c03420341053a033e0538053605330327032603250324007a0078007603220074031f052a) (by decide +kernel) (by decide +kernel))
def z329 : Cubes := (q55xInput.drop 433)
theorem z329Ok : Cover pMiddleThree .small 79 z329 :=
  (q55xDone.slice (offset:=433) (m:=79) (by decide +kernel)).apply (z316Ok.routeTo (v:=(q55xLeft.drop 433)) (code:=0x02b802b604480063006202af005f005e008f008e04f404f202a404f004eb0053029e00510050004f0297004a00490046008b004500440089003f029404e404e2028f003d028b00380287028200340033027b04ce041b02730271026f0024002300220020001f001d001a0019001801fe025b04c90259040f0012024b000f000e000d01f401f3023d040401ef04000230022e0001000003fd03fb01e801e7) (by decide +kernel) (by decide +kernel)) (z316Ok.routeTo (v:=(q55xRight.drop 433)) (code:=0x044902b701ac02b202b102b002ae02ad044102ac01a701a602a502a302a102a0029f029b029a02990298004b04320296043102950430008a042f01a0019f019e0290028d028c0288042802830280041f027c027a02790194027202700412026a0269026402630262025f025e025d0410025c0192025a02580251024c02490248024702460245023e02380237018e0231022f022a0229022803fc022303fa) (by decide +kernel) (by decide +kernel))
def z330 : Cubes := (q56xInput.drop 0)
theorem z330Ok : Cover pMiddleThree .small 199 z330 :=
  (q56xDone.slice (offset:=0) (m:=199) (by decide +kernel)).apply (z316Ok.routeTo (v:=(q56xLeft.drop 0)) (code:=0x058904b903f50177017503f2016f016701620161015f03e903e703e504b2058703e203e0014d014b03dd014a03da03d804b1013c03d303ce03cc04a90583058203c903c703c5012c03c203c0012b05790578011e011d04a503b604a4057403b303b203b0056f03ae03ac03aa03a803a6011003a303a1010f010d010b039d039b03990397039503930391038f010a038c010901020496010000ff00fe00fd00fc055e05590558037a03790375036f00ec00ea036c00e900e400e305460487035600d800d6035300d50541035100ce020a0209034e034a0349034803470345047f033d047c033b047b00ca00c800c700c5033600c4033300c305310330032e052f032b00bc032800bb052d0323047a0321052b031c047800b600b50528031400b200b0030f00ad030d030c04760475030b0309046f046d0308046a00aa030503030301052400a900a802fc00a600a102f7051f04640463046202ee045f02eb045e02e902e702e502e102df006c006b006a051602d7009a009902d3009702cb045402c902c702c3006702bf009202ba) (by decide +kernel) (by decide +kernel)) (z316Ok.routeTo (v:=(q56xRight.drop 0)) (code:=0x01de04ba04b803f4017603f303f1016803ef03ee03ed04b503e803e6014f014e03e303e103df014c03de03dc03db03d9013f03d701dd03cf03cd01db012d01da03ca03c803c603c403c303c103bf0124012103be03bd04a6057503b504a30572057003b101d603af03ad03ab03a903a703a503a403a203a0039f010c039e039c039a03980396039403920390038e038d038b038a01d503890384038303820381021301d301d2048f048e03760370036e00eb036d036b03670366035e04880357035500d7035403520485048403500212021101ce01cc01cb01ca01c901c70480047e047d033c033a033900c9033800c6033703350334033203310530032f032d032c032a0329052e01c601c501c401c3031d0479031b0477031a03150527052600b10310030e01c201c101c001bf01be030a0470046e046c046b0469030603040302030002ff02fe046802fb02f801bc01ba01b901b802f402ef046002ec02ea045d02e802e602e202e002de02dd02dc02d902d802d602d502d402d102cc02ca01b202c802c4050502c002be02bb) (by decide +kernel) (by decide +kernel))
def z331 : Cubes := z317.append 54 z318
theorem z331Ok : Cover pMiddleThree .small 238 z331 :=
  z317Ok.append z318Ok
def z332 : Cubes := z319.append 30 z320
theorem z332Ok : Cover pMiddleThree .small 70 z332 :=
  z319Ok.append z320Ok
def z333 : Cubes := z321.append 29 z322
theorem z333Ok : Cover pMiddleThree .small 36 z333 :=
  z321Ok.append z322Ok
def z334 : Cubes := z323.append 1 z324
theorem z334Ok : Cover pMiddleThree .small 3 z334 :=
  z323Ok.append z324Ok
def z335 : Cubes := z325.append 129 z326
theorem z335Ok : Cover pMiddleThree .small 228 z335 :=
  z325Ok.append z326Ok
def z336 : Cubes := z327.append 115 z328
theorem z336Ok : Cover pMiddleThree .small 203 z336 :=
  z327Ok.append z328Ok
def z337 : Cubes := z329.append 79 z330
theorem z337Ok : Cover pMiddleThree .small 278 z337 :=
  z329Ok.append z330Ok
def z338 : Cubes := z331.append 238 z332
theorem z338Ok : Cover pMiddleThree .small 308 z338 :=
  z331Ok.append z332Ok
def z339 : Cubes := z333.append 36 z334
theorem z339Ok : Cover pMiddleThree .small 39 z339 :=
  z333Ok.append z334Ok
def z340 : Cubes := z335.append 228 z336
theorem z340Ok : Cover pMiddleThree .small 431 z340 :=
  z335Ok.append z336Ok
def z341 : Cubes := z338.append 308 z339
theorem z341Ok : Cover pMiddleThree .small 347 z341 :=
  z338Ok.append z339Ok
def z342 : Cubes := z340.append 431 z337
theorem z342Ok : Cover pMiddleThree .small 709 z342 :=
  z340Ok.append z337Ok
def z343 : Cubes := z341.append 347 z342
theorem z343Ok : Cover pMiddleThree .small 1056 z343 :=
  z341Ok.append z342Ok
def z344 : Cubes := (q16xInput.drop 81)
theorem z344Ok : Cover pMiddleThree .small 23 z344 :=
  (q16xDone.slice (a:=81) (m:=23) (by decide +kernel)).cover
def z345 : Cubes := (q27xInput.drop 30)
theorem z345Ok : Cover pMiddleThree .small 162 z345 :=
  (q27xDone.slice (a:=30) (m:=162) (by decide +kernel)).cover
def z346 : Cubes := (q28xInput.drop 0)
theorem z346Ok : Cover pMiddleThree .small 16 z346 :=
  (q28xDone.slice (a:=0) (m:=16) (by decide +kernel)).cover
def z347 : Cubes := (q33xInput.drop 154)
theorem z347Ok : Cover pMiddleThree .small 38 z347 :=
  (q33xDone.slice (a:=154) (m:=38) (by decide +kernel)).cover
def z348 : Cubes := (q34xInput.drop 0)
theorem z348Ok : Cover pMiddleThree .small 5 z348 :=
  (q34xDone.slice (a:=0) (m:=5) (by decide +kernel)).cover
def z349 : Cubes := (q36xInput.drop 92)
theorem z349Ok : Cover pMiddleThree .small 17 z349 :=
  (q36xDone.slice (a:=92) (m:=17) (by decide +kernel)).cover
def z350 : Cubes := (q37xInput.drop 190)
theorem z350Ok : Cover pMiddleThree .small 2 z350 :=
  (q37xDone.slice (a:=190) (m:=2) (by decide +kernel)).cover
def z351 : Cubes := (q38xInput.drop 0)
theorem z351Ok : Cover pMiddleThree .small 5 z351 :=
  (q38xDone.slice (a:=0) (m:=5) (by decide +kernel)).cover
def z352 : Cubes := (q40xInput.drop 6)
theorem z352Ok : Cover pMiddleThree .small 1 z352 :=
  (q40xDone.slice (a:=6) (m:=1) (by decide +kernel)).cover
def z353 : Cubes := (q42xInput.drop 0)
theorem z353Ok : Cover pMiddleThree .small 1 z353 :=
  (q42xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z354 : Cubes := (q47xInput.drop 99)
theorem z354Ok : Cover pMiddleThree .small 148 z354 :=
  (q47xDone.slice (offset:=99) (m:=148) (by decide +kernel)).apply (z343Ok.routeTo (v:=(q47xLeft.drop 99)) (code:=0x010a010400f500f300ee00e8041e00de00dd0418022e00d900d400cf00ce00cd00ca00c200c10302041000bb02fb02fa02f80402040002f500ab02f002ef00a302ec0212009d009b009a00980090008e03cd0086012e01eb007e02d702d602d302cf02ce03c001e7007700760070006e006d02ca02c502c302c102c0005f039b02b601d3038802ad01d2005202aa01cf02a8037502a402a30031029e004300410294011901b2003a0291029001b101aa002c034e01a501a10286034a019d019c002101940193033c0283018f01150187027201840331018300180016026f0181026e026d00150151026a0268000f02620173025d01430141025b0259013f0257013b015a0004000301680250024f0002016600000312024701590245010c02430242023f015c015b) (by decide +kernel) (by decide +kernel)) (z343Ok.routeTo (v:=(q47xRight.drop 99)) (code:=0x010b010500f600f400ef00e9030700f200f1022f00da00f000ed00d000ec00eb00ea00c300e70303041100bc0306030502f902f7040102f600ac02fc022200a40214021300aa009c00a9009900a2008f03ce008702e402d8007f02e002df01f202dd02dc03c901f1008400830071006f007d02d202c602c402c203b0006002b802b702ae039802b402b30058038e01d502ac037602a503730048029f0044004201bd029201ba0040003f029901b9002f002e0356034d034c0287019f019e0349002200380037033d0036033902770338018c027c018b001f001c0017027b001b018a0152001a014b017d02710010026c031f025e01440142025c025a01400258013c016e000502540255000a00090008013a0165024a0249016302460244030d030c0240015d0134) (by decide +kernel) (by decide +kernel))
def z355 : Cubes := (q52xInput.drop 88)
theorem z355Ok : Cover pMiddleThree .small 279 z355 :=
  (q52xDone.slice (offset:=88) (m:=279) (by decide +kernel)).apply (z343Ok.routeTo (v:=(q52xLeft.drop 88)) (code:=0x010801060102010000fd00fb00f900f7023e023d023b0239041d041b0236023500e202330419023100c900c500c400bf00be022804120227040e040c040a02240408030002ff022300b900b602200405021d0403021c03fe03fc03fa021b021902f402f303f500b000af00a800a600a5021502ed03f303f1021103ee021003ec03eb03e903e803e703e602080207020603e203e003de03dd03db03d903d700a100a0009f009e03d203d00096009301fb01f901f702e802e702e602e501f601f4008c008b008a03cb03ca03c703c50089008803c30085008001ec01e90035012b02d403c102d003be03bc007b007a003403ba03b90078007301e101df0033015003b703b602cb03b202c902c802c703b102bf02be01db02bd03aa03a803a603a4006c006b006a006903a203a0039e039c005d005b0396039503930391038f00540123038b0386038403820380037e037c037a0051004f01cc01cb0371036f036d036c01c701c60369036802a00366004b004a004901c201c1004701be01bc0360035f029a035d035c0295003c003b01b501b40359035701ae035401ad03510039034f01a901a7028b01a401a202890348019a034603450198019700280340033e033b01580191014d028003360334027902760188018603320330032e0180017e0112032d017c032b017902660328001403260013017403230321031d000d014801460145016f016c016b031900060317013d016a010d0169031503130137024803100161030e015f0136030a0135) (by decide +kernel) (by decide +kernel)) (z343Ok.routeTo (v:=(q52xRight.drop 88)) (code:=0x010901070103010100fe00fc00fa00f8041f0308023c023a0238041c00e500e400e30234041a00dc022c00c6022a00c00229041404130304040f040d040b0225040903010407040600ba02210133021f021e0404013203ff03fd03fb03f9021a03f803f703f600b1021802ee00a702170216013103f403f203f003ef03ed020e020d03ea020c020b020a020903e503e403e303e103df020503dc03da03d8020402030202020103d303d10097009401fc01fa01f8008d0157015603cf02e301f502e202e101f303cc02de03c803c601f001ef03c401ee008102d901ea007c012c02d503c202d103bf03bd01e601e5007903bb01e401e3007401e201e00072015503b801de02cc03b301dd003201dc012803af03ae03ad03ac03ab03a903a703a501da01d901d801d703a303a1039f039d005e005c039702b203940392039001d40124038c0387038503830381037f037d037b01d101ce01cd011e03720370036e01c901c8036b036a01c5036701c4004c01c3036503640363036201bf029b036101bb035e01b701b6035b003d035a011a029301b30358028f03550353035201ab0350028e028c01a6002b01a3028a019b0285034701990344002901960341033f0282033a019201900281018d0335027a01890275027301850182032f0114017f01130269032c017b017a01780329017703270176017503240322031e000e01490172025f0170016d031b031a00070318013e0316010e0253016703140138016403110162030f0160015e030b0241) (by decide +kernel) (by decide +kernel))
def z356 : Cubes := (q56xInput.drop 199)
theorem z356Ok : Cover pMiddleThree .small 101 z356 :=
  (q56xDone.slice (offset:=199) (m:=101) (by decide +kernel)).apply (z343Ok.routeTo (v:=(q56xLeft.drop 199)) (code:=0x00ff00e600e000df023000d700d500d300d1041704160415022b00bd02fe02fd00b400b202f202f1020f03d602eb03d402e900950092009102da008201e80075014f014e03b503b4006800670065006300620061039a02b5039902b0005a005900560055038a0389005301d00050037802a90377037401ca004e004d029c004501c002980030003e01af002d028d01a8034b01a0002a0027002500240023018e03370020001d014c03330019014a032a0264001200110320000c01470171031c000b02510001024c0139) (by decide +kernel) (by decide +kernel)) (z343Ok.routeTo (v:=(q56xRight.drop 199)) (code:=0x0309023700e1023200db00d800d6022d00d200cc00cb00c800c7022600b800b700b500b300ae00ad0130012f03d5020002ea01ff01fe01fd02db01ed012d02cd01540153012a012902bc02bb0066006402ba02b901270126012502b102af01d60057038d0122012102ab01200379011f011d011c02a702a602a202a1029d0046011b01b80297029601b001ac011801170288011602840343002603420195027f027e027d001e027802740270026b02670265032502630111026102600110010f02560252024e024d024b) (by decide +kernel) (by decide +kernel))
def z357 : Cubes := z344.append 23 z345
theorem z357Ok : Cover pMiddleThree .small 185 z357 :=
  z344Ok.append z345Ok
def z358 : Cubes := z346.append 16 z347
theorem z358Ok : Cover pMiddleThree .small 54 z358 :=
  z346Ok.append z347Ok
def z359 : Cubes := z348.append 5 z349
theorem z359Ok : Cover pMiddleThree .small 22 z359 :=
  z348Ok.append z349Ok
def z360 : Cubes := z350.append 2 z351
theorem z360Ok : Cover pMiddleThree .small 7 z360 :=
  z350Ok.append z351Ok
def z361 : Cubes := z352.append 1 z353
theorem z361Ok : Cover pMiddleThree .small 2 z361 :=
  z352Ok.append z353Ok
def z362 : Cubes := z354.append 148 z355
theorem z362Ok : Cover pMiddleThree .small 427 z362 :=
  z354Ok.append z355Ok
def z363 : Cubes := z357.append 185 z358
theorem z363Ok : Cover pMiddleThree .small 239 z363 :=
  z357Ok.append z358Ok
def z364 : Cubes := z359.append 22 z360
theorem z364Ok : Cover pMiddleThree .small 29 z364 :=
  z359Ok.append z360Ok
def z365 : Cubes := z361.append 2 z362
theorem z365Ok : Cover pMiddleThree .small 429 z365 :=
  z361Ok.append z362Ok
def z366 : Cubes := z363.append 239 z364
theorem z366Ok : Cover pMiddleThree .small 268 z366 :=
  z363Ok.append z364Ok
def z367 : Cubes := z365.append 429 z356
theorem z367Ok : Cover pMiddleThree .small 530 z367 :=
  z365Ok.append z356Ok
def z368 : Cubes := z366.append 268 z367
theorem z368Ok : Cover pMiddleThree .small 798 z368 :=
  z366Ok.append z367Ok
def z369 : Cubes := (q16xInput.drop 104)
theorem z369Ok : Cover pMiddleThree .small 12 z369 :=
  (q16xDone.slice (a:=104) (m:=12) (by decide +kernel)).cover
def z370 : Cubes := (q28xInput.drop 16)
theorem z370Ok : Cover pMiddleThree .small 107 z370 :=
  (q28xDone.slice (a:=16) (m:=107) (by decide +kernel)).cover
def z371 : Cubes := (q34xInput.drop 5)
theorem z371Ok : Cover pMiddleThree .small 20 z371 :=
  (q34xDone.slice (a:=5) (m:=20) (by decide +kernel)).cover
def z372 : Cubes := (q36xInput.drop 109)
theorem z372Ok : Cover pMiddleThree .small 21 z372 :=
  (q36xDone.slice (a:=109) (m:=21) (by decide +kernel)).cover
def z373 : Cubes := (q38xInput.drop 5)
theorem z373Ok : Cover pMiddleThree .small 8 z373 :=
  (q38xDone.slice (a:=5) (m:=8) (by decide +kernel)).cover
def z374 : Cubes := (q40xInput.drop 7)
theorem z374Ok : Cover pMiddleThree .small 2 z374 :=
  (q40xDone.slice (a:=7) (m:=2) (by decide +kernel)).cover
def z375 : Cubes := (q42xInput.drop 1)
theorem z375Ok : Cover pMiddleThree .small 1 z375 :=
  (q42xDone.slice (a:=1) (m:=1) (by decide +kernel)).cover
def z376 : Cubes := (q47xInput.drop 247)
theorem z376Ok : Cover pMiddleThree .small 197 z376 :=
  (q47xDone.slice (offset:=247) (m:=197) (by decide +kernel)).apply (z368Ok.routeTo (v:=(q47xLeft.drop 247)) (code:=0x00c700c500c300c100bc00ba00b800b600b100a800a202b5031d02b402b302b1019f019e009e009b009a019c00950094009002af02ac02ab02a902a802a6031a031800830296030e0290028f0189028d028c028b028a028702860285030a007802830281018200750074027f027d027b030902780276027402720270026e026c026a0268006e030502640302017a0068006600630257024b00560247024602450244024300510240023f023e004d004b00ed0236004602330231022f022d022b022902270041003f0223022102f802f602f40163003900360101010002f10031021702ea02160215021402130212021102e90210002c002902e4015802e2020a02080206020402e0020202000024015402df0021015201f101f001ef015001ee02d901ed01ec01eb02d801ea01e90012001901e202d401e001df01dd01db0010014101d9000c00d802c901ce01cd02c80134000801cc01cb02c700d501c801c401c302c501c0012b02c102c000fa00f700d000cf00ce000001ad02bc01ac02bb02ba02b901ab01aa0113) (by decide +kernel) (by decide +kernel)) (z368Ok.routeTo (v:=(q47xRight.drop 247)) (code:=0x00c800c600c400c200bd00bb00b900b700b200a900b502b802b701a000b400b000af00ae00ad009c00aa00a500a400a3009102b002ad031c02aa008f02a7031b019600840297030f029f029e029d029c029b029a031002880295018c030b00790293030c007e007d007c0280027e027c027a02790277027502730271026f026d026b02690077030602650303017b00690067006402580259006102550254025302520251005e0301024f024e005b005a001602370057023402320230022e022c022a0228004200400224022202f902f702f5003d003a0037023802fd02f2003202f302eb021e021d021c02f0021b02ef02ee021a0034002f02e5015902e3020b02090207020502e102030201002501fd01fc0022002001fb01fa01f901f801f702dc01f602db01f502da01f401f30013001e01e302d501e102d301de01dc0011001801da000d01d802cd01d302cc02cb000b000a01d201d102ca01ca01c9012c02c601c201c1000501ba01b900fb00f802bf0124012302be01b501b401b301b201b101b001af012101a9) (by decide +kernel) (by decide +kernel))
def z377 : Cubes := (q52xInput.drop 367)
theorem z377Ok : Cover pMiddleThree .small 108 z377 :=
  (q52xDone.slice (offset:=367) (m:=108) (by decide +kernel)).apply (z368Ok.routeTo (v:=(q52xLeft.drop 367)) (code:=0x00be00b300ab00a600a1009f009d00980096009201990319019701950315008d00890088019203130311010d018d0080007f0291028e01870183018000f1017f0071006c03070262025e025d01790177017601750058024a02490172016e00520241016c023a0239010402fa016a00490047001502350164001400e7015d0156002602dd014e001d014b0149001b01e702d601e501e402d102cf000e013f01d600ff02ce00d9013b01380136013000fd02c301be01bc01290001012700f901b601ae011e011c011a00f600f40117011501a601a401a2010e) (by decide +kernel) (by decide +kernel)) (z368Ok.routeTo (v:=(q52xRight.drop 367)) (code:=0x00bf02b600ac00a702b200a0019d009900970093019a02a5019803170316008e008a019401930314031202a0018e0081030d029200f301880184018100f20308017e006d006b030400620109025a00ef024c02ff0059005500ee0248016f00530050016d004a010702fc02fb016b01690048004501680165003e00e8015e0157015500e0014f014d014c014a001c00de02d70148014702d202d0000f014001d701d5013c00da00d701390137013100fe02c4012a01bd02c2000201280126012500d1011f011d011b011900f50118010c01a701a501a3010f) (by decide +kernel) (by decide +kernel))
def z378 : Cubes := (q56xInput.drop 300)
theorem z378Ok : Cover pMiddleThree .small 94 z378 :=
  (q56xDone.slice (offset:=300) (m:=94) (by decide +kernel)).apply (z368Ok.routeTo (v:=(q56xLeft.drop 300)) (code:=0x00c002ae008b02a4008701900086008502980082018a0289007b007a0076007300720070006f006a02610260025f025b02560060005f005d005c017301700054004f004e023c023b016600440043003c003b0103010201620161003502ec003002180160015f002e002d02e8015a02e7002a02e6020d020c0028002702de0023001f0151001a01e60146014401420017010501d401d0013a00090132000700fc012d01c601c50006000301bb01b702bd012001a80114011201110110) (by decide +kernel) (by decide +kernel)) (z368Ok.routeTo (v:=(q56xRight.drop 300)) (code:=0x01a1019b008c019102a302a2018f02a102990294018b018602840185028202670266017d017c02630065010b010a025c00f0025001780300024d01740171024202fe023d004c01080167022602250220021f0038010600ec00eb02ed0033021900ea00e900e6015c020f00e5015b002b020e00e400e300e201ff01fe00e1015301f200df01e800dd00dc01450143013e013d00db00d601cf01350133012f012e00d401c700d301bf000400d201b8012200cd011600cc00cb00ca00c9) (by decide +kernel) (by decide +kernel))
def z379 : Cubes := z369.append 12 z370
theorem z379Ok : Cover pMiddleThree .small 119 z379 :=
  z369Ok.append z370Ok
def z380 : Cubes := z371.append 20 z372
theorem z380Ok : Cover pMiddleThree .small 41 z380 :=
  z371Ok.append z372Ok
def z381 : Cubes := z373.append 8 z374
theorem z381Ok : Cover pMiddleThree .small 10 z381 :=
  z373Ok.append z374Ok
def z382 : Cubes := z375.append 1 z376
theorem z382Ok : Cover pMiddleThree .small 198 z382 :=
  z375Ok.append z376Ok
def z383 : Cubes := z377.append 108 z378
theorem z383Ok : Cover pMiddleThree .small 202 z383 :=
  z377Ok.append z378Ok
def z384 : Cubes := z379.append 119 z380
theorem z384Ok : Cover pMiddleThree .small 160 z384 :=
  z379Ok.append z380Ok
def z385 : Cubes := z381.append 10 z382
theorem z385Ok : Cover pMiddleThree .small 208 z385 :=
  z381Ok.append z382Ok
def z386 : Cubes := z384.append 160 z385
theorem z386Ok : Cover pMiddleThree .small 368 z386 :=
  z384Ok.append z385Ok
def z387 : Cubes := z386.append 368 z383
theorem z387Ok : Cover pMiddleThree .small 570 z387 :=
  z386Ok.append z383Ok
def z388 : Cubes := (q16xInput.drop 116)
theorem z388Ok : Cover pMiddleThree .small 7 z388 :=
  (q16xDone.slice (a:=116) (m:=7) (by decide +kernel)).cover
def z389 : Cubes := (q28xInput.drop 123)
theorem z389Ok : Cover pMiddleThree .small 56 z389 :=
  (q28xDone.slice (a:=123) (m:=56) (by decide +kernel)).cover
def z390 : Cubes := (q34xInput.drop 25)
theorem z390Ok : Cover pMiddleThree .small 15 z390 :=
  (q34xDone.slice (a:=25) (m:=15) (by decide +kernel)).cover
def z391 : Cubes := (q36xInput.drop 130)
theorem z391Ok : Cover pMiddleThree .small 8 z391 :=
  (q36xDone.slice (a:=130) (m:=8) (by decide +kernel)).cover
def z392 : Cubes := (q40xInput.drop 9)
theorem z392Ok : Cover pMiddleThree .small 1 z392 :=
  (q40xDone.slice (a:=9) (m:=1) (by decide +kernel)).cover
def z393 : Cubes := (q47xInput.drop 444)
theorem z393Ok : Cover pMiddleThree .small 68 z393 :=
  (q47xDone.slice (offset:=444) (m:=68) (by decide +kernel)).apply (z387Ok.routeTo (v:=(q47xLeft.drop 444)) (code:=0x01c801c7023402320051004d004c01c0022e0144022d0141022c022b0048022901bb022701b8003f01b701b301b201b1021a01ac02190218003701a501a30034003301a2011402130032019f0211002f002a009e0209020500210202001e0201001a008001fc0010009a0099007d01f701f6019100a4018f0092018801ef01e70183017e0077017a) (by decide +kernel) (by decide +kernel)) (z387Ok.routeTo (v:=(q47xRight.drop 444)) (code:=0x01c90236023502330054004e00aa01c50231014d0230014c01c401c3004b022a01bc022802260040003d01b5012502210220021f021e021d003c01a601a40115012301b001a10214011d01ab02120030002b01a7020e020c0026020b0100020a0023020001fd0011009c0019019a01f90193019200a50190009501f0018a01e801e601e3017c01e2) (by decide +kernel) (by decide +kernel))
def z394 : Cubes := (q48xInput.drop 0)
theorem z394Ok : Cover pMiddleThree .small 17 z394 :=
  (q48xDone.slice (offset:=0) (m:=17) (by decide +kernel)).apply (z387Ok.routeTo (v:=(q48xLeft.drop 0)) (code:=0x0070006f006c006b016d006201db005d005b01d701d6005501d401d301d001cd0237) (by decide +kernel) (by decide +kernel)) (z387Ok.routeTo (v:=(q48xRight.drop 0)) (code:=0x0076007500740073006600630061005e005c01da01670057016601d801d101ce01cc) (by decide +kernel) (by decide +kernel))
def z395 : Cubes := (q52xInput.drop 475)
theorem z395Ok : Cover pMiddleThree .small 37 z395 :=
  (q52xDone.slice (offset:=475) (m:=37) (by decide +kernel)).apply (z387Ok.routeTo (v:=(q52xLeft.drop 475)) (code:=0x0017001401f8019901980007009800d501f3000501f100a2018b00cc00cb01ed000101ea008f00c201e900bf00bd01e501e4008d008b007800b700b500b400b200a801e001df01dd0170) (by decide +kernel) (by decide +kernel)) (z387Ok.routeTo (v:=(q52xRight.drop 475)) (code:=0x00e901fb00e400e100e00008000601f501f400d001f2000c018c018901ee00c800c600c300a0007a00c100c000be00bc018000b8008c0079017b00b601e100b300a90175017401de01dc) (by decide +kernel) (by decide +kernel))
def z396 : Cubes := (q53xInput.drop 0)
theorem z396Ok : Cover pMiddleThree .small 40 z396 :=
  (q53xDone.slice (offset:=0) (m:=40) (by decide +kernel)).apply (z387Ok.routeTo (v:=(q53xLeft.drop 0)) (code:=0x006d00640060005f00590165015701520149013d00490047013701b9012b012900440042022401b4011b01a901a80117010a0108000b009f0101002400fe020700f900f7001c00f300f100ee00ec0018) (by decide +kernel) (by decide +kernel)) (z387Ok.routeTo (v:=(q53xRight.drop 0)) (code:=0x006e0065016b016a0168008a0089015301c1013e013c013b01bd01ba012c012a0127004302250085011c003600350083010b0109002900a7020d00250208019e00fa00f8001d01fe00f200ef00ed019b) (by decide +kernel) (by decide +kernel))
def z397 : Cubes := (q56xInput.drop 394)
theorem z397Ok : Cover pMiddleThree .small 118 z397 :=
  (q56xDone.slice (offset:=394) (m:=118) (by decide +kernel)).apply (z387Ok.routeTo (v:=(q56xLeft.drop 394)) (code:=0x005a005801630161015f015d015c0056015901d2023801540150014f0053005201c6004f022f014a014701450142004a013f0139013801360134013201310130012e004600450041022302220124021c0122021b0120011e01aa003b0217021600380116021501120110010e010c010600310210020f002c0103010200ff00fd00fb02060022000a009d0203001b01ff00f000ea0009009b00e701fa0013001200e200df00dd00db00d900d8000f000e00970096019400d600d300d100040003018d0094009300c90186000201ec01850000009100900181017f00b9008e017800b000ae00ac017601730171) (by decide +kernel) (by decide +kernel)) (z387Ok.routeTo (v:=(q56xRight.drop 394)) (code:=0x016901d9016401620160015e01d5015b015a015801560155015101cf01cb01ca014e005001c2014b014801460143014001bf013a01be00880135013300870086012f012d01280126003e01b6008401af01ae012101ad011f011a0119003a003901180082011301a00111010f010d01070105002e002d0104002800270081019d00fc00f600f50020001f020400f4007f019c00eb0016001500e8007e00e600e500e3019700de00dc00da0196019500d7000d00a6007c007b00d400d200cf018e00ce00cd00a300ca018700c700c500c401eb018400a1018200bb00ba017d017900b100af00ad017700ab0172) (by decide +kernel) (by decide +kernel))
def z398 : Cubes := (q57xInput.drop 0)
theorem z398Ok : Cover pMiddleThree .small 5 z398 :=
  (q57xDone.slice (offset:=0) (m:=5) (by decide +kernel)).apply (z387Ok.routeTo (v:=(q57xLeft.drop 0)) (code:=0x007100690067016e0239) (by decide +kernel) (by decide +kernel)) (z387Ok.routeTo (v:=(q57xRight.drop 0)) (code:=0x0072006a0068016f016c) (by decide +kernel) (by decide +kernel))
def z399 : Cubes := z388.append 7 z389
theorem z399Ok : Cover pMiddleThree .small 63 z399 :=
  z388Ok.append z389Ok
def z400 : Cubes := z390.append 15 z391
theorem z400Ok : Cover pMiddleThree .small 23 z400 :=
  z390Ok.append z391Ok
def z401 : Cubes := z392.append 1 z393
theorem z401Ok : Cover pMiddleThree .small 69 z401 :=
  z392Ok.append z393Ok
def z402 : Cubes := z394.append 17 z395
theorem z402Ok : Cover pMiddleThree .small 54 z402 :=
  z394Ok.append z395Ok
def z403 : Cubes := z396.append 40 z397
theorem z403Ok : Cover pMiddleThree .small 158 z403 :=
  z396Ok.append z397Ok
def z404 : Cubes := z399.append 63 z400
theorem z404Ok : Cover pMiddleThree .small 86 z404 :=
  z399Ok.append z400Ok
def z405 : Cubes := z401.append 69 z402
theorem z405Ok : Cover pMiddleThree .small 123 z405 :=
  z401Ok.append z402Ok
def z406 : Cubes := z403.append 158 z398
theorem z406Ok : Cover pMiddleThree .small 163 z406 :=
  z403Ok.append z398Ok
def z407 : Cubes := z404.append 86 z405
theorem z407Ok : Cover pMiddleThree .small 209 z407 :=
  z404Ok.append z405Ok
def z408 : Cubes := z407.append 209 z406
theorem z408Ok : Cover pMiddleThree .small 372 z408 :=
  z407Ok.append z406Ok
def z409 : Cubes := (q28xInput.drop 179)
theorem z409Ok : Cover pMiddleThree .small 13 z409 :=
  (q28xDone.slice (a:=179) (m:=13) (by decide +kernel)).cover
def z410 : Cubes := (q29xInput.drop 0)
theorem z410Ok : Cover pMiddleThree .small 24 z410 :=
  (q29xDone.slice (a:=0) (m:=24) (by decide +kernel)).cover
def z411 : Cubes := (q34xInput.drop 40)
theorem z411Ok : Cover pMiddleThree .small 9 z411 :=
  (q34xDone.slice (a:=40) (m:=9) (by decide +kernel)).cover
def z412 : Cubes := (q38xInput.drop 13)
theorem z412Ok : Cover pMiddleThree .small 2 z412 :=
  (q38xDone.slice (a:=13) (m:=2) (by decide +kernel)).cover
def z413 : Cubes := (q40xInput.drop 10)
theorem z413Ok : Cover pMiddleThree .small 1 z413 :=
  (q40xDone.slice (a:=10) (m:=1) (by decide +kernel)).cover
def z414 : Cubes := (q42xInput.drop 2)
theorem z414Ok : Cover pMiddleThree .small 1 z414 :=
  (q42xDone.slice (a:=2) (m:=1) (by decide +kernel)).cover
def z415 : Cubes := (q48xInput.drop 17)
theorem z415Ok : Cover pMiddleThree .small 40 z415 :=
  (q48xDone.slice (offset:=17) (m:=40) (by decide +kernel)).apply (z408Ok.routeTo (v:=(q48xLeft.drop 17)) (code:=0x003b003a0039002f0026016800f2015f00220095015700eb0149007b0138001600de001500dd00da00d600d500450121000f000d0055000a006000c5004f004000bb00ba005a00b900b800ae00ad00ac) (by decide +kernel) (by decide +kernel)) (z408Ok.routeTo (v:=(q48xRight.drop 17)) (code:=0x003e003d003c00300027016d00f30160002300200094014d001a00830081001800e3001700e200dc00db012700d900cf001200110005000b00080009005300c4010a00c1010900c0010300af00fa00f9) (by decide +kernel) (by decide +kernel))
def z416 : Cubes := (q53xInput.drop 40)
theorem z416Ok : Cover pMiddleThree .small 101 z416 :=
  (q53xDone.slice (offset:=40) (m:=101) (by decide +kernel)).apply (z408Ok.routeTo (v:=(q53xLeft.drop 40)) (code:=0x00370031002d002b00a90028016f00a60024016b00a1016900a0009e0165016300990097015b0093015900910090001f0049015401530151014f008b001d0087008600850084014601440082007f0019013f007e013d007c0079013c013a00770075007400730134007200710130012e006f006e012a006d0006006a00690046012600680123000400670064011e0054011c011a011800ca0117011500620113005100c80111010f00c6010c000000c3005c010b0107010500bd005b010100b400b3005700fd00fb00b0) (by decide +kernel) (by decide +kernel)) (z408Ok.routeTo (v:=(q53xRight.drop 40)) (code:=0x00380032002e002c00f8017200a700f70025016c00a2016a0167009f01660164009a0098015c00f0015a00920158008c004a015500ec01520150014e00e8014b001b00e50148014701450143008001410140013e00e1007d007a0078013b01390076013701360135013301310070012f012d012c012b0129001301280048004700d4012501240010011f004200ce0001011d011b011900cb0063011601140061005200c901120110010e010d005e0041005d00c201080106003f00bc010200b5005800b200fe00fc0056) (by decide +kernel) (by decide +kernel))
def z417 : Cubes := (q57xInput.drop 5)
theorem z417Ok : Cover pMiddleThree .small 45 z417 :=
  (q57xDone.slice (offset:=5) (m:=45) (by decide +kernel)).apply (z408Ok.routeTo (v:=(q57xLeft.drop 5)) (code:=0x00350033017300aa0029004d017000f600a4016e004b01620161009b0021015d008e008d00ee001e00890088014c00e6014a014200df013200d7006b00d200d00122012000660003000200cc00c700500104004e010000b600ff) (by decide +kernel) (by decide +kernel)) (z408Ok.routeTo (v:=(q57xRight.drop 5)) (code:=0x00360034002a00ab00a80171004c00a500f500a300f400f1009d009c0096015e008f015600ef00ed008a00ea00e900e7001c00e400e0001400d8006c00d300d100440043000e000c006500cd005f000700bf00be005900b700b1) (by decide +kernel) (by decide +kernel))
def z418 : Cubes := z409.append 13 z410
theorem z418Ok : Cover pMiddleThree .small 37 z418 :=
  z409Ok.append z410Ok
def z419 : Cubes := z411.append 9 z412
theorem z419Ok : Cover pMiddleThree .small 11 z419 :=
  z411Ok.append z412Ok
def z420 : Cubes := z413.append 1 z414
theorem z420Ok : Cover pMiddleThree .small 2 z420 :=
  z413Ok.append z414Ok
def z421 : Cubes := z415.append 40 z416
theorem z421Ok : Cover pMiddleThree .small 141 z421 :=
  z415Ok.append z416Ok
def z422 : Cubes := z418.append 37 z419
theorem z422Ok : Cover pMiddleThree .small 48 z422 :=
  z418Ok.append z419Ok
def z423 : Cubes := z420.append 2 z421
theorem z423Ok : Cover pMiddleThree .small 143 z423 :=
  z420Ok.append z421Ok
def z424 : Cubes := z422.append 48 z423
theorem z424Ok : Cover pMiddleThree .small 191 z424 :=
  z422Ok.append z423Ok
def z425 : Cubes := z424.append 191 z417
theorem z425Ok : Cover pMiddleThree .small 236 z425 :=
  z424Ok.append z417Ok
def z426 : Cubes := (q29xInput.drop 24)
theorem z426Ok : Cover pMiddleThree .small 9 z426 :=
  (q29xDone.slice (a:=24) (m:=9) (by decide +kernel)).cover
def z427 : Cubes := (q34xInput.drop 49)
theorem z427Ok : Cover pMiddleThree .small 8 z427 :=
  (q34xDone.slice (a:=49) (m:=8) (by decide +kernel)).cover
def z428 : Cubes := (q38xInput.drop 15)
theorem z428Ok : Cover pMiddleThree .small 5 z428 :=
  (q38xDone.slice (a:=15) (m:=5) (by decide +kernel)).cover
def z429 : Cubes := (q48xInput.drop 57)
theorem z429Ok : Cover pMiddleThree .small 64 z429 :=
  (q48xDone.slice (offset:=57) (m:=64) (by decide +kernel)).apply (z425Ok.routeTo (v:=(q48xLeft.drop 57)) (code:=0x00230022001e001d001c001b001700ea00bd001500560013001000e6000f00e500b800b700e400e1000800af00de00520051000500ae00ad00dc000000a500a200a100d600d500a000d40094009300910090008f00d1008d008a00800044007e00cd007d007a00280070006f003d006e006d006c006a00690062006100350060) (by decide +kernel) (by decide +kernel)) (z425Ok.routeTo (v:=(q48xRight.drop 57)) (code:=0x002f0024002e00210020001f001a00580057001600180014001200bb001100e900e800ba00e700b6000b00b5005400b2000a000900b100b000dd000300ac00a900a800da00d900a70002009d009c009b009a009900d20098009500880046008700cf008600810079007800c6003e007700760075007200710066006500640063) (by decide +kernel) (by decide +kernel))
def z430 : Cubes := (q53xInput.drop 141)
theorem z430Ok : Cover pMiddleThree .small 31 z430 :=
  (q53xDone.slice (offset:=141) (m:=31) (by decide +kernel)).apply (z425Ok.routeTo (v:=(q53xLeft.drop 141)) (code:=0x0031000d0006005300df0004004f00a6004e00290092008e00490047008900ce008200430042007b003f006b003a00c20038003600c0005e00bf005b005a) (by decide +kernel) (by decide +kernel)) (z425Ok.routeTo (v:=(q53xRight.drop 141)) (code:=0x00bc00550007002c00e0005000db002b00d7002a004c004b004a004800d000830045007f00cb00ca00c700c5006700c30039003700c1005f005d005c0030) (by decide +kernel) (by decide +kernel))
def z431 : Cubes := (q57xInput.drop 50)
theorem z431Ok : Cover pMiddleThree .small 23 z431 :=
  (q57xDone.slice (offset:=50) (m:=23) (by decide +kernel)).apply (z425Ok.routeTo (v:=(q57xLeft.drop 50)) (code:=0x005900eb002d000e000c00b300aa000100a300d3004d0096008b0084007c00c900c8007300c4003b003400330032) (by decide +kernel) (by decide +kernel)) (z425Ok.routeTo (v:=(q57xRight.drop 50)) (code:=0x001900be00b900e300e200b400ab00d800a4009f009e0097008c008500cc004100400074003c0068002700260025) (by decide +kernel) (by decide +kernel))
def z432 : Cubes := z426.append 9 z427
theorem z432Ok : Cover pMiddleThree .small 17 z432 :=
  z426Ok.append z427Ok
def z433 : Cubes := z428.append 5 z429
theorem z433Ok : Cover pMiddleThree .small 69 z433 :=
  z428Ok.append z429Ok
def z434 : Cubes := z430.append 31 z431
theorem z434Ok : Cover pMiddleThree .small 54 z434 :=
  z430Ok.append z431Ok
def z435 : Cubes := z432.append 17 z433
theorem z435Ok : Cover pMiddleThree .small 86 z435 :=
  z432Ok.append z433Ok
def z436 : Cubes := z435.append 86 z434
theorem z436Ok : Cover pMiddleThree .small 140 z436 :=
  z435Ok.append z434Ok
def z437 : Cubes := (q29xInput.drop 33)
theorem z437Ok : Cover pMiddleThree .small 6 z437 :=
  (q29xDone.slice (a:=33) (m:=6) (by decide +kernel)).cover
def z438 : Cubes := (q34xInput.drop 57)
theorem z438Ok : Cover pMiddleThree .small 1 z438 :=
  (q34xDone.slice (a:=57) (m:=1) (by decide +kernel)).cover
def z439 : Cubes := (q38xInput.drop 20)
theorem z439Ok : Cover pMiddleThree .small 2 z439 :=
  (q38xDone.slice (a:=20) (m:=2) (by decide +kernel)).cover
def z440 : Cubes := (q42xInput.drop 3)
theorem z440Ok : Cover pMiddleThree .small 1 z440 :=
  (q42xDone.slice (a:=3) (m:=1) (by decide +kernel)).cover
def z441 : Cubes := (q48xInput.drop 121)
theorem z441Ok : Cover pMiddleThree .small 15 z441 :=
  (q48xDone.slice (offset:=121) (m:=15) (by decide +kernel)).apply (z436Ok.routeTo (v:=(q48xLeft.drop 121)) (code:=0x001400030002008a004c004a0074007000390083006c007f007d005f005a) (by decide +kernel) (by decide +kernel)) (z436Ok.routeTo (v:=(q48xRight.drop 121)) (code:=0x001500050004008b0001004f0000008600410085006e0080007e007a005d) (by decide +kernel) (by decide +kernel))
def z442 : Cubes := (q53xInput.drop 172)
theorem z442Ok : Cover pMiddleThree .small 34 z442 :=
  (q53xDone.slice (offset:=172) (m:=34) (by decide +kernel)).apply (z436Ok.routeTo (v:=(q53xLeft.drop 172)) (code:=0x00080006005400490047004500730042000f003e003c000e0038003300810030006a002d0069002a0068006400270024006100600022001e001c00780018005700770075) (by decide +kernel) (by decide +kernel)) (z436Ok.routeTo (v:=(q53xRight.drop 172)) (code:=0x001300110055008900480046008800870072003f003d006f008400340082006b002f002e002c002b00290065002800250062007b000d001f001d00790019005800560076) (by decide +kernel) (by decide +kernel))
def z443 : Cubes := (q57xInput.drop 73)
theorem z443Ok : Cover pMiddleThree .small 21 z443 :=
  (q57xDone.slice (offset:=73) (m:=21) (by decide +kernel)).apply (z436Ok.routeTo (v:=(q57xLeft.drop 73)) (code:=0x000700520050004d001000430040003a00370035003100660026007c00210020001a005e005b00160059) (by decide +kernel) (by decide +kernel)) (z436Ok.routeTo (v:=(q57xRight.drop 73)) (code:=0x001200530051004e004b00440071003b006d00360032006700630023000c000b001b000a005c00170009) (by decide +kernel) (by decide +kernel))
def z444 : Cubes := z437.append 6 z438
theorem z444Ok : Cover pMiddleThree .small 7 z444 :=
  z437Ok.append z438Ok
def z445 : Cubes := z439.append 2 z440
theorem z445Ok : Cover pMiddleThree .small 3 z445 :=
  z439Ok.append z440Ok
def z446 : Cubes := z441.append 15 z442
theorem z446Ok : Cover pMiddleThree .small 49 z446 :=
  z441Ok.append z442Ok
def z447 : Cubes := z444.append 7 z445
theorem z447Ok : Cover pMiddleThree .small 10 z447 :=
  z444Ok.append z445Ok
def z448 : Cubes := z446.append 49 z443
theorem z448Ok : Cover pMiddleThree .small 70 z448 :=
  z446Ok.append z443Ok
def z449 : Cubes := z447.append 10 z448
theorem z449Ok : Cover pMiddleThree .small 80 z449 :=
  z447Ok.append z448Ok
def z450 : Cubes := (q29xInput.drop 39)
theorem z450Ok : Cover pMiddleThree .small 5 z450 :=
  (q29xDone.slice (a:=39) (m:=5) (by decide +kernel)).cover
def z451 : Cubes := (q34xInput.drop 58)
theorem z451Ok : Cover pMiddleThree .small 1 z451 :=
  (q34xDone.slice (a:=58) (m:=1) (by decide +kernel)).cover
def z452 : Cubes := (q48xInput.drop 136)
theorem z452Ok : Cover pMiddleThree .small 9 z452 :=
  (q48xDone.slice (offset:=136) (m:=9) (by decide +kernel)).apply (z449Ok.routeTo (v:=(q48xLeft.drop 136)) (code:=0x00030015004c003400330000002f002c0022) (by decide +kernel) (by decide +kernel)) (z449Ok.routeTo (v:=(q48xRight.drop 136)) (code:=0x0004004e004d0037003600090032002e0025) (by decide +kernel) (by decide +kernel))
def z453 : Cubes := (q53xInput.drop 206)
theorem z453Ok : Cover pMiddleThree .small 17 z453 :=
  (q53xDone.slice (offset:=206) (m:=17) (by decide +kernel)).apply (z449Ok.routeTo (v:=(q53xLeft.drop 206)) (code:=0x004f0002004b004a00110010000f000e002a0028004300210041001f001d000a0019) (by decide +kernel) (by decide +kernel)) (z449Ok.routeTo (v:=(q53xRight.drop 206)) (code:=0x003a0017001400350049004800470046002b00290024004200200040003f003c001a) (by decide +kernel) (by decide +kernel))
def z454 : Cubes := (q57xInput.drop 94)
theorem z454Ok : Cover pMiddleThree .small 14 z454 :=
  (q57xDone.slice (offset:=94) (m:=14) (by decide +kernel)).apply (z449Ok.routeTo (v:=(q57xLeft.drop 94)) (code:=0x0005001800380001001200300045000d0044000c000b003e003d001b) (by decide +kernel) (by decide +kernel)) (z449Ok.routeTo (v:=(q57xRight.drop 94)) (code:=0x000800070039001600130031002d002700260023001e0006001c003b) (by decide +kernel) (by decide +kernel))
def z455 : Cubes := z450.append 5 z451
theorem z455Ok : Cover pMiddleThree .small 6 z455 :=
  z450Ok.append z451Ok
def z456 : Cubes := z452.append 9 z453
theorem z456Ok : Cover pMiddleThree .small 26 z456 :=
  z452Ok.append z453Ok
def z457 : Cubes := z455.append 6 z456
theorem z457Ok : Cover pMiddleThree .small 32 z457 :=
  z455Ok.append z456Ok
def z458 : Cubes := z457.append 32 z454
theorem z458Ok : Cover pMiddleThree .small 46 z458 :=
  z457Ok.append z454Ok
def z459 : Cubes := (q29xInput.drop 44)
theorem z459Ok : Cover pMiddleThree .small 1 z459 :=
  (q29xDone.slice (a:=44) (m:=1) (by decide +kernel)).cover
def z460 : Cubes := (q34xInput.drop 59)
theorem z460Ok : Cover pMiddleThree .small 2 z460 :=
  (q34xDone.slice (a:=59) (m:=2) (by decide +kernel)).cover
def z461 : Cubes := (q38xInput.drop 22)
theorem z461Ok : Cover pMiddleThree .small 6 z461 :=
  (q38xDone.slice (a:=22) (m:=6) (by decide +kernel)).cover
def z462 : Cubes := (q48xInput.drop 145)
theorem z462Ok : Cover pMiddleThree .small 5 z462 :=
  (q48xDone.slice (offset:=145) (m:=5) (by decide +kernel)).apply (z458Ok.routeTo (v:=(q48xLeft.drop 145)) (code:=0x0000001d00290005000f) (by decide +kernel) (by decide +kernel)) (z458Ok.routeTo (v:=(q48xRight.drop 145)) (code:=0x0001001e002a00220020) (by decide +kernel) (by decide +kernel))
def z463 : Cubes := (q53xInput.drop 223)
theorem z463Ok : Cover pMiddleThree .small 9 z463 :=
  (q53xDone.slice (offset:=223) (m:=9) (by decide +kernel)).apply (z458Ok.routeTo (v:=(q53xLeft.drop 223)) (code:=0x002c000c0009001800070025001200110010) (by decide +kernel) (by decide +kernel)) (z458Ok.routeTo (v:=(q53xRight.drop 223)) (code:=0x002d000d000a001900270026001300230021) (by decide +kernel) (by decide +kernel))
def z464 : Cubes := (q57xInput.drop 108)
theorem z464Ok : Cover pMiddleThree .small 9 z464 :=
  (q57xDone.slice (offset:=108) (m:=9) (by decide +kernel)).apply (z458Ok.routeTo (v:=(q57xLeft.drop 108)) (code:=0x00030002000e000b00280008001600240014) (by decide +kernel) (by decide +kernel)) (z458Ok.routeTo (v:=(q57xRight.drop 108)) (code:=0x0004001f002b001c001b001a001700150006) (by decide +kernel) (by decide +kernel))
def z465 : Cubes := z459.append 1 z460
theorem z465Ok : Cover pMiddleThree .small 3 z465 :=
  z459Ok.append z460Ok
def z466 : Cubes := z461.append 6 z462
theorem z466Ok : Cover pMiddleThree .small 11 z466 :=
  z461Ok.append z462Ok
def z467 : Cubes := z463.append 9 z464
theorem z467Ok : Cover pMiddleThree .small 18 z467 :=
  z463Ok.append z464Ok
def z468 : Cubes := z465.append 3 z466
theorem z468Ok : Cover pMiddleThree .small 14 z468 :=
  z465Ok.append z466Ok
def z469 : Cubes := z468.append 14 z467
theorem z469Ok : Cover pMiddleThree .small 32 z469 :=
  z468Ok.append z467Ok
def z470 : Cubes := (q38xInput.drop 28)
theorem z470Ok : Cover pMiddleThree .small 2 z470 :=
  (q38xDone.slice (a:=28) (m:=2) (by decide +kernel)).cover
def z471 : Cubes := (q48xInput.drop 150)
theorem z471Ok : Cover pMiddleThree .small 2 z471 :=
  (q48xDone.slice (offset:=150) (m:=2) (by decide +kernel)).apply (z469Ok.routeTo (v:=(q48xLeft.drop 150)) (code:=0x00070003) (by decide +kernel) (by decide +kernel)) (z469Ok.routeTo (v:=(q48xRight.drop 150)) (code:=0x00080005) (by decide +kernel) (by decide +kernel))
def z472 : Cubes := (q53xInput.drop 232)
theorem z472Ok : Cover pMiddleThree .small 5 z472 :=
  (q53xDone.slice (offset:=232) (m:=5) (by decide +kernel)).apply (z469Ok.routeTo (v:=(q53xLeft.drop 232)) (code:=0x0000000d0014001a0017) (by decide +kernel) (by decide +kernel)) (z469Ok.routeTo (v:=(q53xRight.drop 232)) (code:=0x001e001d001c001b0018) (by decide +kernel) (by decide +kernel))
def z473 : Cubes := (q57xInput.drop 117)
theorem z473Ok : Cover pMiddleThree .small 9 z473 :=
  (q57xDone.slice (offset:=117) (m:=9) (by decide +kernel)).apply (z469Ok.routeTo (v:=(q57xLeft.drop 117)) (code:=0x001f0004000c000200120011000f000e0009) (by decide +kernel) (by decide +kernel)) (z469Ok.routeTo (v:=(q57xRight.drop 117)) (code:=0x000600160015000b001300190010000a0001) (by decide +kernel) (by decide +kernel))
def z474 : Cubes := z470.append 2 z471
theorem z474Ok : Cover pMiddleThree .small 4 z474 :=
  z470Ok.append z471Ok
def z475 : Cubes := z472.append 5 z473
theorem z475Ok : Cover pMiddleThree .small 14 z475 :=
  z472Ok.append z473Ok
def z476 : Cubes := z474.append 4 z475
theorem z476Ok : Cover pMiddleThree .small 18 z476 :=
  z474Ok.append z475Ok
def z477 : Cubes := (q38xInput.drop 30)
theorem z477Ok : Cover pMiddleThree .small 23 z477 :=
  (q38xDone.slice (a:=30) (m:=23) (by decide +kernel)).cover
def z478 : Cubes := (q48xInput.drop 152)
theorem z478Ok : Cover pMiddleThree .small 6 z478 :=
  (q48xDone.slice (offset:=152) (m:=6) (by decide +kernel)).apply (z476Ok.routeTo (v:=(q48xLeft.drop 152)) (code:=0x000300070005000c000b0009) (by decide +kernel) (by decide +kernel)) (z476Ok.routeTo (v:=(q48xRight.drop 152)) (code:=0x000100080006000d0004000a) (by decide +kernel) (by decide +kernel))
def z479 : Cubes := (q53xInput.drop 237)
theorem z479Ok : Cover pMiddleThree .small 2 z479 :=
  (q53xDone.slice (offset:=237) (m:=2) (by decide +kernel)).apply (z476Ok.routeTo (v:=(q53xLeft.drop 237)) (code:=0x0002000e) (by decide +kernel) (by decide +kernel)) (z476Ok.routeTo (v:=(q53xRight.drop 237)) (code:=0x0010000f) (by decide +kernel) (by decide +kernel))
def z480 : Cubes := (q57xInput.drop 126)
theorem z480Ok : Cover pMiddleThree .small 1 z480 :=
  (q57xDone.slice (offset:=126) (m:=1) (by decide +kernel)).apply (z476Ok.routeTo (v:=(q57xLeft.drop 126)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z476Ok.routeTo (v:=(q57xRight.drop 126)) (code:=0x0011) (by decide +kernel) (by decide +kernel))
def z481 : Cubes := z477.append 23 z478
theorem z481Ok : Cover pMiddleThree .small 29 z481 :=
  z477Ok.append z478Ok
def z482 : Cubes := z479.append 2 z480
theorem z482Ok : Cover pMiddleThree .small 3 z482 :=
  z479Ok.append z480Ok
def z483 : Cubes := z481.append 29 z482
theorem z483Ok : Cover pMiddleThree .small 32 z483 :=
  z481Ok.append z482Ok
def z484 : Cubes := (q48xInput.drop 158)
theorem z484Ok : Cover pMiddleThree .small 4 z484 :=
  (q48xDone.slice (offset:=158) (m:=4) (by decide +kernel)).apply (z483Ok.routeTo (v:=(q48xLeft.drop 158)) (code:=0x001e001d00190017) (by decide +kernel) (by decide +kernel)) (z483Ok.routeTo (v:=(q48xRight.drop 158)) (code:=0x001f001b001a0018) (by decide +kernel) (by decide +kernel))
def z485 : Cubes := (q57xInput.drop 127)
theorem z485Ok : Cover pMiddleThree .small 12 z485 :=
  (q57xDone.slice (offset:=127) (m:=12) (by decide +kernel)).apply (z483Ok.routeTo (v:=(q57xLeft.drop 127)) (code:=0x001500130011000f000d000b000900070005000300010000) (by decide +kernel) (by decide +kernel)) (z483Ok.routeTo (v:=(q57xRight.drop 127)) (code:=0x0016001400120010000e000c000a0008000600040002001c) (by decide +kernel) (by decide +kernel))
def z486 : Cubes := z484.append 4 z485
theorem z486Ok : Cover pMiddleThree .small 16 z486 :=
  z484Ok.append z485Ok
def z487 : Cubes := (q48xInput.drop 162)
theorem z487Ok : Cover pMiddleThree .small 8 z487 :=
  (q48xDone.slice (offset:=162) (m:=8) (by decide +kernel)).apply (z486Ok.routeTo (v:=(q48xLeft.drop 162)) (code:=0x000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z486Ok.routeTo (v:=(q48xRight.drop 162)) (code:=0x000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z488 : Cubes := (q48xInput.drop 170)
theorem z488Ok : Cover pMiddleThree .small 4 z488 :=
  (q48xDone.slice (offset:=170) (m:=4) (by decide +kernel)).apply (z487Ok.routeTo (v:=(q48xLeft.drop 170)) (code:=0x0006000400020000) (by decide +kernel) (by decide +kernel)) (z487Ok.routeTo (v:=(q48xRight.drop 170)) (code:=0x0007000500030001) (by decide +kernel) (by decide +kernel))
def z489 : Cubes := (q48xInput.drop 174)
theorem z489Ok : Cover pMiddleThree .small 2 z489 :=
  (q48xDone.slice (offset:=174) (m:=2) (by decide +kernel)).apply (z488Ok.routeTo (v:=(q48xLeft.drop 174)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z488Ok.routeTo (v:=(q48xRight.drop 174)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z490 : Cubes := (q48xInput.drop 176)
theorem z490Ok : Cover pMiddleThree .small 1 z490 :=
  (q48xDone.slice (offset:=176) (m:=1) (by decide +kernel)).apply (z489Ok.routeTo (v:=(q48xLeft.drop 176)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z489Ok.routeTo (v:=(q48xRight.drop 176)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
theorem complete : Certified pMiddleThree .small (start pMiddleThree .small) :=
  z490Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenThreeSmall
