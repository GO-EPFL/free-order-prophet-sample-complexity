import FreeOrder.FullInfo.SixSmall.B0001
import FreeOrder.FullInfo.SixSmall.B0002
import FreeOrder.FullInfo.SixSmall.B0003
import FreeOrder.FullInfo.SixSmall.B0004
import FreeOrder.FullInfo.SixSmall.B0005
import FreeOrder.FullInfo.SixSmall.B0006
import FreeOrder.FullInfo.SixSmall.B0007
import FreeOrder.FullInfo.SixSmall.B0008
import FreeOrder.FullInfo.SixSmall.B0009
import FreeOrder.FullInfo.SixSmall.B0010
import FreeOrder.FullInfo.SixSmall.B0011
import FreeOrder.FullInfo.SixSmall.B0012
import FreeOrder.FullInfo.SixSmall.B0013
import FreeOrder.FullInfo.SixSmall.B0014
import FreeOrder.FullInfo.SixSmall.B0015
import FreeOrder.FullInfo.SixSmall.B0016
import FreeOrder.FullInfo.SixSmall.B0017
import FreeOrder.FullInfo.SixSmall.B0018
import FreeOrder.FullInfo.SixSmall.B0019
import FreeOrder.FullInfo.SixSmall.B0020
import FreeOrder.FullInfo.SixSmall.B0021
import FreeOrder.FullInfo.SixSmall.B0022
import FreeOrder.FullInfo.SixSmall.B0023
import FreeOrder.FullInfo.SixSmall.B0024
import FreeOrder.FullInfo.SixSmall.B0025
import FreeOrder.FullInfo.SixSmall.B0026
import FreeOrder.FullInfo.SixSmall.B0027
import FreeOrder.FullInfo.SixSmall.B0028
import FreeOrder.FullInfo.SixSmall.B0029
import FreeOrder.FullInfo.SixSmall.B0030
import FreeOrder.FullInfo.SixSmall.B0031
import FreeOrder.FullInfo.SixSmall.B0032
import FreeOrder.FullInfo.SixSmall.B0033
import FreeOrder.FullInfo.SixSmall.B0034
import FreeOrder.FullInfo.SixSmall.B0035
import FreeOrder.FullInfo.SixSmall.B0036
import FreeOrder.FullInfo.SixSmall.B0037
import FreeOrder.FullInfo.SixSmall.B0038
import FreeOrder.FullInfo.SixSmall.B0039
import FreeOrder.FullInfo.SixSmall.B0040
import FreeOrder.FullInfo.SixSmall.B0041
import FreeOrder.FullInfo.SixSmall.B0042
import FreeOrder.FullInfo.SixSmall.B0043
import FreeOrder.FullInfo.SixSmall.B0044
import FreeOrder.FullInfo.SixSmall.B0045
import FreeOrder.FullInfo.SixSmall.B0046
import FreeOrder.FullInfo.SixSmall.B0047
import FreeOrder.FullInfo.SixSmall.B0048
import FreeOrder.FullInfo.SixSmall.B0049
import FreeOrder.FullInfo.SixSmall.B0050
import FreeOrder.FullInfo.SixSmall.B0051
import FreeOrder.FullInfo.SixSmall.B0052
import FreeOrder.FullInfo.SixSmall.B0053
import FreeOrder.FullInfo.SixSmall.B0054
import FreeOrder.FullInfo.SixSmall.B0055
import FreeOrder.FullInfo.SixSmall.B0056
import FreeOrder.FullInfo.SixSmall.B0057
import FreeOrder.FullInfo.SixSmall.B0058
import FreeOrder.FullInfo.SixSmall.B0059
import FreeOrder.FullInfo.SixSmall.B0060
import FreeOrder.FullInfo.SixSmall.B0061
import FreeOrder.FullInfo.SixSmall.B0062
import FreeOrder.FullInfo.SixSmall.B0063
import FreeOrder.FullInfo.SixSmall.B0064
import FreeOrder.FullInfo.SixSmall.B0065
import FreeOrder.FullInfo.SixSmall.B0066
import FreeOrder.FullInfo.SixSmall.B0067
import FreeOrder.FullInfo.SixSmall.B0068
import FreeOrder.FullInfo.SixSmall.B0069
import FreeOrder.FullInfo.SixSmall.B0070
import FreeOrder.FullInfo.SixSmall.B0071
import FreeOrder.FullInfo.SixSmall.B0072
import FreeOrder.FullInfo.SixSmall.B0073
import FreeOrder.FullInfo.SixSmall.B0074
import FreeOrder.FullInfo.SixSmall.B0075
import FreeOrder.FullInfo.SixSmall.B0076
import FreeOrder.FullInfo.SixSmall.B0077
import FreeOrder.FullInfo.SixSmall.B0078
import FreeOrder.FullInfo.SixSmall.B0079
import FreeOrder.FullInfo.SixSmall.B0080
import FreeOrder.FullInfo.SixSmall.B0081
import FreeOrder.FullInfo.SixSmall.B0082
import FreeOrder.FullInfo.SixSmall.Raw000
import FreeOrder.FullInfo.SixSmall.Raw001
import FreeOrder.FullInfo.SixSmall.Raw002
import FreeOrder.FullInfo.MidSixPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSixSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q71xInput.drop 0)
theorem z1Ok : Cover pMidSix .small 2 z1 :=
  (q71xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z2 : Cubes := (q74xInput.drop 0)
theorem z2Ok : Cover pMidSix .small 2 z2 :=
  (q74xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z3 : Cubes := z1.append 2 z2
theorem z3Ok : Cover pMidSix .small 4 z3 :=
  z1Ok.append z2Ok
def z4 : Cubes := (q67xInput.drop 0)
theorem z4Ok : Cover pMidSix .small 1 z4 :=
  (q67xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z5 : Cubes := (q71xInput.drop 2)
theorem z5Ok : Cover pMidSix .small 5 z5 :=
  (q71xDone.slice (a:=2) (m:=5) (by decide +kernel)).cover
def z6 : Cubes := (q74xInput.drop 2)
theorem z6Ok : Cover pMidSix .small 4 z6 :=
  (q74xDone.slice (a:=2) (m:=4) (by decide +kernel)).cover
def z7 : Cubes := (q83xInput.drop 0)
theorem z7Ok : Cover pMidSix .small 1 z7 :=
  (q83xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z3Ok.routeTo (v:=(q83xLeft.drop 0)) (code:=0x0001) (by decide +kernel) (by decide +kernel)) (z3Ok.routeTo (v:=(q83xRight.drop 0)) (code:=0x0003) (by decide +kernel) (by decide +kernel))
def z8 : Cubes := (q107xInput.drop 0)
theorem z8Ok : Cover pMidSix .small 1 z8 :=
  (q107xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z3Ok.routeTo (v:=(q107xLeft.drop 0)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z3Ok.routeTo (v:=(q107xRight.drop 0)) (code:=0x0002) (by decide +kernel) (by decide +kernel))
def z9 : Cubes := z4.append 1 z5
theorem z9Ok : Cover pMidSix .small 6 z9 :=
  z4Ok.append z5Ok
def z10 : Cubes := z6.append 4 z7
theorem z10Ok : Cover pMidSix .small 5 z10 :=
  z6Ok.append z7Ok
def z11 : Cubes := z9.append 6 z10
theorem z11Ok : Cover pMidSix .small 11 z11 :=
  z9Ok.append z10Ok
def z12 : Cubes := z11.append 11 z8
theorem z12Ok : Cover pMidSix .small 12 z12 :=
  z11Ok.append z8Ok
def z13 : Cubes := (q1xInput.drop 0)
theorem z13Ok : Cover pMidSix .small 3 z13 :=
  (q1xDone.slice (a:=0) (m:=3) (by decide +kernel)).cover
def z14 : Cubes := (q38xInput.drop 0)
theorem z14Ok : Cover pMidSix .small 2 z14 :=
  (q38xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z15 : Cubes := (q56xInput.drop 0)
theorem z15Ok : Cover pMidSix .small 1 z15 :=
  (q56xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z16 : Cubes := (q71xInput.drop 7)
theorem z16Ok : Cover pMidSix .small 3 z16 :=
  (q71xDone.slice (a:=7) (m:=3) (by decide +kernel)).cover
def z17 : Cubes := (q74xInput.drop 6)
theorem z17Ok : Cover pMidSix .small 5 z17 :=
  (q74xDone.slice (a:=6) (m:=5) (by decide +kernel)).cover
def z18 : Cubes := (q83xInput.drop 1)
theorem z18Ok : Cover pMidSix .small 1 z18 :=
  (q83xDone.slice (offset:=1) (m:=1) (by decide +kernel)).apply (z12Ok.routeTo (v:=(q83xLeft.drop 1)) (code:=0x0005) (by decide +kernel) (by decide +kernel)) (z12Ok.routeTo (v:=(q83xRight.drop 1)) (code:=0x0009) (by decide +kernel) (by decide +kernel))
def z19 : Cubes := (q97xInput.drop 0)
theorem z19Ok : Cover pMidSix .small 2 z19 :=
  (q97xDone.slice (offset:=0) (m:=2) (by decide +kernel)).apply (z12Ok.routeTo (v:=(q97xLeft.drop 0)) (code:=0x000a000b) (by decide +kernel) (by decide +kernel)) (z12Ok.routeTo (v:=(q97xRight.drop 0)) (code:=0x00040001) (by decide +kernel) (by decide +kernel))
def z20 : Cubes := (q107xInput.drop 1)
theorem z20Ok : Cover pMidSix .small 2 z20 :=
  (q107xDone.slice (offset:=1) (m:=2) (by decide +kernel)).apply (z12Ok.routeTo (v:=(q107xLeft.drop 1)) (code:=0x00030002) (by decide +kernel) (by decide +kernel)) (z12Ok.routeTo (v:=(q107xRight.drop 1)) (code:=0x00070006) (by decide +kernel) (by decide +kernel))
def z21 : Cubes := (q117xInput.drop 0)
theorem z21Ok : Cover pMidSix .small 1 z21 :=
  (q117xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z12Ok.routeTo (v:=(q117xLeft.drop 0)) (code:=0x0008) (by decide +kernel) (by decide +kernel)) (z12Ok.routeTo (v:=(q117xRight.drop 0)) (code:=0x0000) (by decide +kernel) (by decide +kernel))
def z22 : Cubes := z13.append 3 z14
theorem z22Ok : Cover pMidSix .small 5 z22 :=
  z13Ok.append z14Ok
def z23 : Cubes := z15.append 1 z16
theorem z23Ok : Cover pMidSix .small 4 z23 :=
  z15Ok.append z16Ok
def z24 : Cubes := z17.append 5 z18
theorem z24Ok : Cover pMidSix .small 6 z24 :=
  z17Ok.append z18Ok
def z25 : Cubes := z19.append 2 z20
theorem z25Ok : Cover pMidSix .small 4 z25 :=
  z19Ok.append z20Ok
def z26 : Cubes := z22.append 5 z23
theorem z26Ok : Cover pMidSix .small 9 z26 :=
  z22Ok.append z23Ok
def z27 : Cubes := z24.append 6 z25
theorem z27Ok : Cover pMidSix .small 10 z27 :=
  z24Ok.append z25Ok
def z28 : Cubes := z26.append 9 z27
theorem z28Ok : Cover pMidSix .small 19 z28 :=
  z26Ok.append z27Ok
def z29 : Cubes := z28.append 19 z21
theorem z29Ok : Cover pMidSix .small 20 z29 :=
  z28Ok.append z21Ok
def z30 : Cubes := (q1xInput.drop 3)
theorem z30Ok : Cover pMidSix .small 1 z30 :=
  (q1xDone.slice (a:=3) (m:=1) (by decide +kernel)).cover
def z31 : Cubes := (q38xInput.drop 2)
theorem z31Ok : Cover pMidSix .small 1 z31 :=
  (q38xDone.slice (a:=2) (m:=1) (by decide +kernel)).cover
def z32 : Cubes := (q56xInput.drop 1)
theorem z32Ok : Cover pMidSix .small 4 z32 :=
  (q56xDone.slice (a:=1) (m:=4) (by decide +kernel)).cover
def z33 : Cubes := (q67xInput.drop 1)
theorem z33Ok : Cover pMidSix .small 6 z33 :=
  (q67xDone.slice (a:=1) (m:=6) (by decide +kernel)).cover
def z34 : Cubes := (q71xInput.drop 10)
theorem z34Ok : Cover pMidSix .small 6 z34 :=
  (q71xDone.slice (a:=10) (m:=6) (by decide +kernel)).cover
def z35 : Cubes := (q74xInput.drop 11)
theorem z35Ok : Cover pMidSix .small 6 z35 :=
  (q74xDone.slice (a:=11) (m:=6) (by decide +kernel)).cover
def z36 : Cubes := (q78xInput.drop 0)
theorem z36Ok : Cover pMidSix .small 2 z36 :=
  (q78xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z37 : Cubes := (q83xInput.drop 2)
theorem z37Ok : Cover pMidSix .small 5 z37 :=
  (q83xDone.slice (offset:=2) (m:=5) (by decide +kernel)).apply (z29Ok.routeTo (v:=(q83xLeft.drop 2)) (code:=0x0005000800070010000f) (by decide +kernel) (by decide +kernel)) (z29Ok.routeTo (v:=(q83xRight.drop 2)) (code:=0x0002000d000c000b0009) (by decide +kernel) (by decide +kernel))
def z38 : Cubes := (q97xInput.drop 2)
theorem z38Ok : Cover pMidSix .small 3 z38 :=
  (q97xDone.slice (offset:=2) (m:=3) (by decide +kernel)).apply (z29Ok.routeTo (v:=(q97xLeft.drop 2)) (code:=0x000e000a0011) (by decide +kernel) (by decide +kernel)) (z29Ok.routeTo (v:=(q97xRight.drop 2)) (code:=0x000600130012) (by decide +kernel) (by decide +kernel))
def z39 : Cubes := (q107xInput.drop 3)
theorem z39Ok : Cover pMidSix .small 2 z39 :=
  (q107xDone.slice (offset:=3) (m:=2) (by decide +kernel)).apply (z29Ok.routeTo (v:=(q107xLeft.drop 3)) (code:=0x00040003) (by decide +kernel) (by decide +kernel)) (z29Ok.routeTo (v:=(q107xRight.drop 3)) (code:=0x00010000) (by decide +kernel) (by decide +kernel))
def z40 : Cubes := z30.append 1 z31
theorem z40Ok : Cover pMidSix .small 2 z40 :=
  z30Ok.append z31Ok
def z41 : Cubes := z32.append 4 z33
theorem z41Ok : Cover pMidSix .small 10 z41 :=
  z32Ok.append z33Ok
def z42 : Cubes := z34.append 6 z35
theorem z42Ok : Cover pMidSix .small 12 z42 :=
  z34Ok.append z35Ok
def z43 : Cubes := z36.append 2 z37
theorem z43Ok : Cover pMidSix .small 7 z43 :=
  z36Ok.append z37Ok
def z44 : Cubes := z38.append 3 z39
theorem z44Ok : Cover pMidSix .small 5 z44 :=
  z38Ok.append z39Ok
def z45 : Cubes := z40.append 2 z41
theorem z45Ok : Cover pMidSix .small 12 z45 :=
  z40Ok.append z41Ok
def z46 : Cubes := z42.append 12 z43
theorem z46Ok : Cover pMidSix .small 19 z46 :=
  z42Ok.append z43Ok
def z47 : Cubes := z45.append 12 z46
theorem z47Ok : Cover pMidSix .small 31 z47 :=
  z45Ok.append z46Ok
def z48 : Cubes := z47.append 31 z44
theorem z48Ok : Cover pMidSix .small 36 z48 :=
  z47Ok.append z44Ok
def z49 : Cubes := (q1xInput.drop 4)
theorem z49Ok : Cover pMidSix .small 5 z49 :=
  (q1xDone.slice (a:=4) (m:=5) (by decide +kernel)).cover
def z50 : Cubes := (q38xInput.drop 3)
theorem z50Ok : Cover pMidSix .small 7 z50 :=
  (q38xDone.slice (a:=3) (m:=7) (by decide +kernel)).cover
def z51 : Cubes := (q56xInput.drop 5)
theorem z51Ok : Cover pMidSix .small 7 z51 :=
  (q56xDone.slice (a:=5) (m:=7) (by decide +kernel)).cover
def z52 : Cubes := (q67xInput.drop 7)
theorem z52Ok : Cover pMidSix .small 10 z52 :=
  (q67xDone.slice (a:=7) (m:=10) (by decide +kernel)).cover
def z53 : Cubes := (q71xInput.drop 16)
theorem z53Ok : Cover pMidSix .small 10 z53 :=
  (q71xDone.slice (a:=16) (m:=10) (by decide +kernel)).cover
def z54 : Cubes := (q74xInput.drop 17)
theorem z54Ok : Cover pMidSix .small 10 z54 :=
  (q74xDone.slice (a:=17) (m:=10) (by decide +kernel)).cover
def z55 : Cubes := (q78xInput.drop 2)
theorem z55Ok : Cover pMidSix .small 1 z55 :=
  (q78xDone.slice (a:=2) (m:=1) (by decide +kernel)).cover
def z56 : Cubes := (q83xInput.drop 7)
theorem z56Ok : Cover pMidSix .small 5 z56 :=
  (q83xDone.slice (offset:=7) (m:=5) (by decide +kernel)).apply (z48Ok.routeTo (v:=(q83xLeft.drop 7)) (code:=0x000400110010000f000d) (by decide +kernel) (by decide +kernel)) (z48Ok.routeTo (v:=(q83xRight.drop 7)) (code:=0x00000017001c0015000e) (by decide +kernel) (by decide +kernel))
def z57 : Cubes := (q97xInput.drop 5)
theorem z57Ok : Cover pMidSix .small 2 z57 :=
  (q97xDone.slice (offset:=5) (m:=2) (by decide +kernel)).apply (z48Ok.routeTo (v:=(q97xLeft.drop 5)) (code:=0x00220018) (by decide +kernel) (by decide +kernel)) (z48Ok.routeTo (v:=(q97xRight.drop 5)) (code:=0x00230019) (by decide +kernel) (by decide +kernel))
def z58 : Cubes := (q107xInput.drop 5)
theorem z58Ok : Cover pMidSix .small 6 z58 :=
  (q107xDone.slice (offset:=5) (m:=6) (by decide +kernel)).apply (z48Ok.routeTo (v:=(q107xLeft.drop 5)) (code:=0x000a0001001d0021001b000c) (by decide +kernel) (by decide +kernel)) (z48Ok.routeTo (v:=(q107xRight.drop 5)) (code:=0x001e00030016001400130012) (by decide +kernel) (by decide +kernel))
def z59 : Cubes := (q117xInput.drop 1)
theorem z59Ok : Cover pMidSix .small 5 z59 :=
  (q117xDone.slice (offset:=1) (m:=5) (by decide +kernel)).apply (z48Ok.routeTo (v:=(q117xLeft.drop 1)) (code:=0x000500020020001f001a) (by decide +kernel) (by decide +kernel)) (z48Ok.routeTo (v:=(q117xRight.drop 1)) (code:=0x000b0009000800070006) (by decide +kernel) (by decide +kernel))
def z60 : Cubes := z49.append 5 z50
theorem z60Ok : Cover pMidSix .small 12 z60 :=
  z49Ok.append z50Ok
def z61 : Cubes := z51.append 7 z52
theorem z61Ok : Cover pMidSix .small 17 z61 :=
  z51Ok.append z52Ok
def z62 : Cubes := z53.append 10 z54
theorem z62Ok : Cover pMidSix .small 20 z62 :=
  z53Ok.append z54Ok
def z63 : Cubes := z55.append 1 z56
theorem z63Ok : Cover pMidSix .small 6 z63 :=
  z55Ok.append z56Ok
def z64 : Cubes := z57.append 2 z58
theorem z64Ok : Cover pMidSix .small 8 z64 :=
  z57Ok.append z58Ok
def z65 : Cubes := z60.append 12 z61
theorem z65Ok : Cover pMidSix .small 29 z65 :=
  z60Ok.append z61Ok
def z66 : Cubes := z62.append 20 z63
theorem z66Ok : Cover pMidSix .small 26 z66 :=
  z62Ok.append z63Ok
def z67 : Cubes := z64.append 8 z59
theorem z67Ok : Cover pMidSix .small 13 z67 :=
  z64Ok.append z59Ok
def z68 : Cubes := z65.append 29 z66
theorem z68Ok : Cover pMidSix .small 55 z68 :=
  z65Ok.append z66Ok
def z69 : Cubes := z68.append 55 z67
theorem z69Ok : Cover pMidSix .small 68 z69 :=
  z68Ok.append z67Ok
def z70 : Cubes := (q1xInput.drop 9)
theorem z70Ok : Cover pMidSix .small 45 z70 :=
  (q1xDone.slice (a:=9) (m:=45) (by decide +kernel)).cover
def z71 : Cubes := (q38xInput.drop 10)
theorem z71Ok : Cover pMidSix .small 2 z71 :=
  (q38xDone.slice (a:=10) (m:=2) (by decide +kernel)).cover
def z72 : Cubes := (q56xInput.drop 12)
theorem z72Ok : Cover pMidSix .small 34 z72 :=
  (q56xDone.slice (a:=12) (m:=34) (by decide +kernel)).cover
def z73 : Cubes := (q67xInput.drop 17)
theorem z73Ok : Cover pMidSix .small 18 z73 :=
  (q67xDone.slice (a:=17) (m:=18) (by decide +kernel)).cover
def z74 : Cubes := (q71xInput.drop 26)
theorem z74Ok : Cover pMidSix .small 17 z74 :=
  (q71xDone.slice (a:=26) (m:=17) (by decide +kernel)).cover
def z75 : Cubes := (q74xInput.drop 27)
theorem z75Ok : Cover pMidSix .small 20 z75 :=
  (q74xDone.slice (a:=27) (m:=20) (by decide +kernel)).cover
def z76 : Cubes := (q78xInput.drop 3)
theorem z76Ok : Cover pMidSix .small 4 z76 :=
  (q78xDone.slice (a:=3) (m:=4) (by decide +kernel)).cover
def z77 : Cubes := (q83xInput.drop 12)
theorem z77Ok : Cover pMidSix .small 9 z77 :=
  (q83xDone.slice (offset:=12) (m:=9) (by decide +kernel)).apply (z69Ok.routeTo (v:=(q83xLeft.drop 12)) (code:=0x003e000b003d00070026002500220021001d) (by decide +kernel) (by decide +kernel)) (z69Ok.routeTo (v:=(q83xRight.drop 12)) (code:=0x0004004300020042003500300040003f0039) (by decide +kernel) (by decide +kernel))
def z78 : Cubes := (q97xInput.drop 7)
theorem z78Ok : Cover pMidSix .small 1 z78 :=
  (q97xDone.slice (offset:=7) (m:=1) (by decide +kernel)).apply (z69Ok.routeTo (v:=(q97xLeft.drop 7)) (code:=0x0032) (by decide +kernel) (by decide +kernel)) (z69Ok.routeTo (v:=(q97xRight.drop 7)) (code:=0x0023) (by decide +kernel) (by decide +kernel))
def z79 : Cubes := (q107xInput.drop 11)
theorem z79Ok : Cover pMidSix .small 14 z79 :=
  (q107xDone.slice (offset:=11) (m:=14) (by decide +kernel)).apply (z69Ok.routeTo (v:=(q107xLeft.drop 11)) (code:=0x000a0009000800010006000500240034003300410020001f001e0000) (by decide +kernel) (by decide +kernel)) (z69Ok.routeTo (v:=(q107xRight.drop 11)) (code:=0x0038001200110010000e000d002e002d002c002a002900280027000c) (by decide +kernel) (by decide +kernel))
def z80 : Cubes := (q117xInput.drop 6)
theorem z80Ok : Cover pMidSix .small 10 z80 :=
  (q117xDone.slice (offset:=6) (m:=10) (by decide +kernel)).apply (z69Ok.routeTo (v:=(q117xLeft.drop 6)) (code:=0x00030036000f003c002f002b003b003a00370031) (by decide +kernel) (by decide +kernel)) (z69Ok.routeTo (v:=(q117xRight.drop 6)) (code:=0x001c001b001a0019001800170016001500140013) (by decide +kernel) (by decide +kernel))
def z81 : Cubes := z70.append 45 z71
theorem z81Ok : Cover pMidSix .small 47 z81 :=
  z70Ok.append z71Ok
def z82 : Cubes := z72.append 34 z73
theorem z82Ok : Cover pMidSix .small 52 z82 :=
  z72Ok.append z73Ok
def z83 : Cubes := z74.append 17 z75
theorem z83Ok : Cover pMidSix .small 37 z83 :=
  z74Ok.append z75Ok
def z84 : Cubes := z76.append 4 z77
theorem z84Ok : Cover pMidSix .small 13 z84 :=
  z76Ok.append z77Ok
def z85 : Cubes := z78.append 1 z79
theorem z85Ok : Cover pMidSix .small 15 z85 :=
  z78Ok.append z79Ok
def z86 : Cubes := z81.append 47 z82
theorem z86Ok : Cover pMidSix .small 99 z86 :=
  z81Ok.append z82Ok
def z87 : Cubes := z83.append 37 z84
theorem z87Ok : Cover pMidSix .small 50 z87 :=
  z83Ok.append z84Ok
def z88 : Cubes := z85.append 15 z80
theorem z88Ok : Cover pMidSix .small 25 z88 :=
  z85Ok.append z80Ok
def z89 : Cubes := z86.append 99 z87
theorem z89Ok : Cover pMidSix .small 149 z89 :=
  z86Ok.append z87Ok
def z90 : Cubes := z89.append 149 z88
theorem z90Ok : Cover pMidSix .small 174 z90 :=
  z89Ok.append z88Ok
def z91 : Cubes := (q1xInput.drop 54)
theorem z91Ok : Cover pMidSix .small 202 z91 :=
  (q1xDone.slice (a:=54) (m:=202) (by decide +kernel)).cover
def z92 : Cubes := (q2xInput.drop 0)
theorem z92Ok : Cover pMidSix .small 23 z92 :=
  (q2xDone.slice (a:=0) (m:=23) (by decide +kernel)).cover
def z93 : Cubes := (q38xInput.drop 12)
theorem z93Ok : Cover pMidSix .small 9 z93 :=
  (q38xDone.slice (a:=12) (m:=9) (by decide +kernel)).cover
def z94 : Cubes := (q56xInput.drop 46)
theorem z94Ok : Cover pMidSix .small 164 z94 :=
  (q56xDone.slice (a:=46) (m:=164) (by decide +kernel)).cover
def z95 : Cubes := (q67xInput.drop 35)
theorem z95Ok : Cover pMidSix .small 21 z95 :=
  (q67xDone.slice (a:=35) (m:=21) (by decide +kernel)).cover
def z96 : Cubes := (q71xInput.drop 43)
theorem z96Ok : Cover pMidSix .small 13 z96 :=
  (q71xDone.slice (a:=43) (m:=13) (by decide +kernel)).cover
def z97 : Cubes := (q74xInput.drop 47)
theorem z97Ok : Cover pMidSix .small 17 z97 :=
  (q74xDone.slice (a:=47) (m:=17) (by decide +kernel)).cover
def z98 : Cubes := (q77xInput.drop 0)
theorem z98Ok : Cover pMidSix .small 1 z98 :=
  (q77xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z99 : Cubes := (q78xInput.drop 7)
theorem z99Ok : Cover pMidSix .small 7 z99 :=
  (q78xDone.slice (a:=7) (m:=7) (by decide +kernel)).cover
def z100 : Cubes := (q83xInput.drop 21)
theorem z100Ok : Cover pMidSix .small 49 z100 :=
  (q83xDone.slice (offset:=21) (m:=49) (by decide +kernel)).apply (z90Ok.routeTo (v:=(q83xLeft.drop 21)) (code:=0x002e0071007000aa00a900a700a6009a0069006800a500a4004d004b004900480046004400430041003f003d003c00270025003a0039003600340032002200200031001d001b00190017001500130011000f002d000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z90Ok.routeTo (v:=(q83xRight.drop 21)) (code:=0x00ab0090008f0086008500a8007e007d008e008d007b007a004e004c004a002b00470045002a00420040003e002900280026003b002400370035003300230021001f001e001c001a00180016001400120010000e000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z101 : Cubes := (q97xInput.drop 8)
theorem z101Ok : Cover pMidSix .small 4 z101 :=
  (q97xDone.slice (offset:=8) (m:=4) (by decide +kernel)).apply (z90Ok.routeTo (v:=(q97xLeft.drop 8)) (code:=0x00ad00a10098008c) (by decide +kernel) (by decide +kernel)) (z90Ok.routeTo (v:=(q97xRight.drop 8)) (code:=0x009400a200990097) (by decide +kernel) (by decide +kernel))
def z102 : Cubes := (q107xInput.drop 25)
theorem z102Ok : Cover pMidSix .small 18 z102 :=
  (q107xDone.slice (offset:=25) (m:=18) (by decide +kernel)).apply (z90Ok.routeTo (v:=(q107xLeft.drop 25)) (code:=0x005e005d00520073006f006e006d006c006b006a009500670066006500640063004f0096) (by decide +kernel) (by decide +kernel)) (z90Ok.routeTo (v:=(q107xRight.drop 25)) (code:=0x009300a30091008b00840083008200810080007f007c00790078007700760075002c0051) (by decide +kernel) (by decide +kernel))
def z103 : Cubes := (q117xInput.drop 16)
theorem z103Ok : Cover pMidSix .small 16 z103 :=
  (q117xDone.slice (offset:=16) (m:=16) (by decide +kernel)).apply (z90Ok.routeTo (v:=(q117xLeft.drop 16)) (code:=0x00ac009200a00087009f009e0072009d009c009b008a0089008800740038002f) (by decide +kernel) (by decide +kernel)) (z90Ok.routeTo (v:=(q117xRight.drop 16)) (code:=0x006200610060005f005c005b005a005900580057005600550054005300500030) (by decide +kernel) (by decide +kernel))
def z104 : Cubes := z91.append 202 z92
theorem z104Ok : Cover pMidSix .small 225 z104 :=
  z91Ok.append z92Ok
def z105 : Cubes := z93.append 9 z94
theorem z105Ok : Cover pMidSix .small 173 z105 :=
  z93Ok.append z94Ok
def z106 : Cubes := z95.append 21 z96
theorem z106Ok : Cover pMidSix .small 34 z106 :=
  z95Ok.append z96Ok
def z107 : Cubes := z97.append 17 z98
theorem z107Ok : Cover pMidSix .small 18 z107 :=
  z97Ok.append z98Ok
def z108 : Cubes := z99.append 7 z100
theorem z108Ok : Cover pMidSix .small 56 z108 :=
  z99Ok.append z100Ok
def z109 : Cubes := z101.append 4 z102
theorem z109Ok : Cover pMidSix .small 22 z109 :=
  z101Ok.append z102Ok
def z110 : Cubes := z104.append 225 z105
theorem z110Ok : Cover pMidSix .small 398 z110 :=
  z104Ok.append z105Ok
def z111 : Cubes := z106.append 34 z107
theorem z111Ok : Cover pMidSix .small 52 z111 :=
  z106Ok.append z107Ok
def z112 : Cubes := z108.append 56 z109
theorem z112Ok : Cover pMidSix .small 78 z112 :=
  z108Ok.append z109Ok
def z113 : Cubes := z110.append 398 z111
theorem z113Ok : Cover pMidSix .small 450 z113 :=
  z110Ok.append z111Ok
def z114 : Cubes := z112.append 78 z103
theorem z114Ok : Cover pMidSix .small 94 z114 :=
  z112Ok.append z103Ok
def z115 : Cubes := z113.append 450 z114
theorem z115Ok : Cover pMidSix .small 544 z115 :=
  z113Ok.append z114Ok
def z116 : Cubes := (q2xInput.drop 23)
theorem z116Ok : Cover pMidSix .small 233 z116 :=
  (q2xDone.slice (a:=23) (m:=233) (by decide +kernel)).cover
def z117 : Cubes := (q3xInput.drop 0)
theorem z117Ok : Cover pMidSix .small 108 z117 :=
  (q3xDone.slice (a:=0) (m:=108) (by decide +kernel)).cover
def z118 : Cubes := (q38xInput.drop 21)
theorem z118Ok : Cover pMidSix .small 31 z118 :=
  (q38xDone.slice (a:=21) (m:=31) (by decide +kernel)).cover
def z119 : Cubes := (q56xInput.drop 210)
theorem z119Ok : Cover pMidSix .small 46 z119 :=
  (q56xDone.slice (a:=210) (m:=46) (by decide +kernel)).cover
def z120 : Cubes := (q57xInput.drop 0)
theorem z120Ok : Cover pMidSix .small 130 z120 :=
  (q57xDone.slice (a:=0) (m:=130) (by decide +kernel)).cover
def z121 : Cubes := (q67xInput.drop 56)
theorem z121Ok : Cover pMidSix .small 23 z121 :=
  (q67xDone.slice (a:=56) (m:=23) (by decide +kernel)).cover
def z122 : Cubes := (q71xInput.drop 56)
theorem z122Ok : Cover pMidSix .small 6 z122 :=
  (q71xDone.slice (a:=56) (m:=6) (by decide +kernel)).cover
def z123 : Cubes := (q74xInput.drop 64)
theorem z123Ok : Cover pMidSix .small 4 z123 :=
  (q74xDone.slice (a:=64) (m:=4) (by decide +kernel)).cover
def z124 : Cubes := (q77xInput.drop 1)
theorem z124Ok : Cover pMidSix .small 1 z124 :=
  (q77xDone.slice (a:=1) (m:=1) (by decide +kernel)).cover
def z125 : Cubes := (q83xInput.drop 70)
theorem z125Ok : Cover pMidSix .small 127 z125 :=
  (q83xDone.slice (offset:=70) (m:=127) (by decide +kernel)).apply (z115Ok.routeTo (v:=(q83xLeft.drop 70)) (code:=0x01a3018a018900de01860185018401820180017b017900d7016e016d00d5016b016a016800d3016401620160015e00d100cf015d015800cb015700c801550153014e014c00c500c300c10146014300bc00ba014200b7014100b5013d013c013b01e800b1013900ac013000aa00a800a600a4012e012c00a2012a012901e201e1009c01de0097009500e700920090008d008a0088008700850083010b00820080007e0109007c007a010700e600760103007400ff00fd006f006b00fb006900640062005e00f400f1005600540050004e004a0041003f003d00380033003100e501ce00e4002600220020001e001a00e2001601b0018e0011000c00020000) (by decide +kernel) (by decide +kernel)) (z115Ok.routeTo (v:=(q83xRight.drop 70)) (code:=0x01c2018b00e000df018700dd00dc01830181017c017a00d8017f017e00db016c017d016900d4016501630161015f00d200d000ce00cd00cc00ca00c901560154014f00c700c600c400c20147014400bd00bb00b900b800b6013f013e00b400b3013a00b200b000ad013100ab00a900a700a5012f012d00a3012b00a10124009e009d011f00980096009400930091008e008b0089011800860084017800d60081007f010a007d007b01080078007701040101010000fe0070006c00fc006a00650063005f00f500f2005700550051004f004b00420040003e003900340032002f002a0028002700230021001f001b00180017001500ea0012000d00030001) (by decide +kernel) (by decide +kernel))
def z126 : Cubes := (q97xInput.drop 12)
theorem z126Ok : Cover pMidSix .small 46 z126 :=
  (q97xDone.slice (offset:=12) (m:=46) (by decide +kernel)).apply (z115Ok.routeTo (v:=(q97xLeft.drop 12)) (code:=0x018d020e021e021c020d021b021901f501f201ee020201b301c301b100d9015b0159015001ed014a00be01e701e6013500af012701e0009a012001dc01da0060005c005a01d30052004700450043003b00ed002e0024001c00190013) (by decide +kernel) (by decide +kernel)) (z115Ok.routeTo (v:=(q97xRight.drop 12)) (code:=0x00e9020f021f021d00e801f901af01f601f301ef0203021201c401b200da015c015a0151014d014b01450137013601e5013401280122009b009901dd01db0061005d01d400590053004800460044003c00ee00ec0025001d00e30014) (by decide +kernel) (by decide +kernel))
def z127 : Cubes := (q107xInput.drop 43)
theorem z127Ok : Cover pMidSix .small 43 z127 :=
  (q107xDone.slice (offset:=43) (m:=43) (by decide +kernel)).apply (z115Ok.routeTo (v:=(q107xLeft.drop 43)) (code:=0x01a201a1019b019a01ae01ad01f801f7019901980197019601950194019301920191019001ac01ab01aa01f101f001fb01fa01a901a801a701a601a501a401e401e3009f01d9008f006d002d002c0029000800070006) (by decide +kernel) (by decide +kernel)) (z115Ok.routeTo (v:=(q107xRight.drop 43)) (code:=0x01fd01fc021a020c01c801c701c601c5020b020a020902080218021702070206021601f401be01bd01bc01ba01b801b701b60204021502010200021402130133013200a0011c01d8006e01d101d001cd000901ca01c9) (by decide +kernel) (by decide +kernel))
def z128 : Cubes := (q117xInput.drop 32)
theorem z128Ok : Cover pMidSix .small 56 z128 :=
  (q117xDone.slice (offset:=32) (m:=56) (by decide +kernel)).apply (z115Ok.routeTo (v:=(q117xLeft.drop 32)) (code:=0x01bf020501bb01b901b501b40188016701660152014901400138012601230121011d011b01190079010601050075010200730072007100680067006600fa00f900f800f700f6005b00f3005800f0004d004c004900ef003a00370036003500300010000f000e000b000a0005000400e1) (by decide +kernel) (by decide +kernel)) (z115Ok.routeTo (v:=(q117xRight.drop 32)) (code:=0x019f01c0019e01a0019d019c018c017701760175017401730172018f0171017001ff016f01fe01170116011501140113014800c000bf01ec01eb01ea01e9011201110110010f00ae010e0125010d01df0211011e010c01d7008c011a01d601d500eb01d20210002b01cf01cc01cb01c1) (by decide +kernel) (by decide +kernel))
def z129 : Cubes := z116.append 233 z117
theorem z129Ok : Cover pMidSix .small 341 z129 :=
  z116Ok.append z117Ok
def z130 : Cubes := z118.append 31 z119
theorem z130Ok : Cover pMidSix .small 77 z130 :=
  z118Ok.append z119Ok
def z131 : Cubes := z120.append 130 z121
theorem z131Ok : Cover pMidSix .small 153 z131 :=
  z120Ok.append z121Ok
def z132 : Cubes := z122.append 6 z123
theorem z132Ok : Cover pMidSix .small 10 z132 :=
  z122Ok.append z123Ok
def z133 : Cubes := z124.append 1 z125
theorem z133Ok : Cover pMidSix .small 128 z133 :=
  z124Ok.append z125Ok
def z134 : Cubes := z126.append 46 z127
theorem z134Ok : Cover pMidSix .small 89 z134 :=
  z126Ok.append z127Ok
def z135 : Cubes := z129.append 341 z130
theorem z135Ok : Cover pMidSix .small 418 z135 :=
  z129Ok.append z130Ok
def z136 : Cubes := z131.append 153 z132
theorem z136Ok : Cover pMidSix .small 163 z136 :=
  z131Ok.append z132Ok
def z137 : Cubes := z133.append 128 z134
theorem z137Ok : Cover pMidSix .small 217 z137 :=
  z133Ok.append z134Ok
def z138 : Cubes := z135.append 418 z136
theorem z138Ok : Cover pMidSix .small 581 z138 :=
  z135Ok.append z136Ok
def z139 : Cubes := z137.append 217 z128
theorem z139Ok : Cover pMidSix .small 273 z139 :=
  z137Ok.append z128Ok
def z140 : Cubes := z138.append 581 z139
theorem z140Ok : Cover pMidSix .small 854 z140 :=
  z138Ok.append z139Ok
def z141 : Cubes := (q3xInput.drop 108)
theorem z141Ok : Cover pMidSix .small 148 z141 :=
  (q3xDone.slice (a:=108) (m:=148) (by decide +kernel)).cover
def z142 : Cubes := q4xInput
theorem z142Ok : Cover pMidSix .small 256 z142 :=
  q4xDone.cover
def z143 : Cubes := (q5xInput.drop 0)
theorem z143Ok : Cover pMidSix .small 6 z143 :=
  (q5xDone.slice (a:=0) (m:=6) (by decide +kernel)).cover
def z144 : Cubes := (q38xInput.drop 52)
theorem z144Ok : Cover pMidSix .small 44 z144 :=
  (q38xDone.slice (a:=52) (m:=44) (by decide +kernel)).cover
def z145 : Cubes := (q57xInput.drop 130)
theorem z145Ok : Cover pMidSix .small 126 z145 :=
  (q57xDone.slice (a:=130) (m:=126) (by decide +kernel)).cover
def z146 : Cubes := (q58xInput.drop 0)
theorem z146Ok : Cover pMidSix .small 15 z146 :=
  (q58xDone.slice (a:=0) (m:=15) (by decide +kernel)).cover
def z147 : Cubes := (q67xInput.drop 79)
theorem z147Ok : Cover pMidSix .small 21 z147 :=
  (q67xDone.slice (a:=79) (m:=21) (by decide +kernel)).cover
def z148 : Cubes := (q71xInput.drop 62)
theorem z148Ok : Cover pMidSix .small 9 z148 :=
  (q71xDone.slice (a:=62) (m:=9) (by decide +kernel)).cover
def z149 : Cubes := (q74xInput.drop 68)
theorem z149Ok : Cover pMidSix .small 16 z149 :=
  (q74xDone.slice (a:=68) (m:=16) (by decide +kernel)).cover
def z150 : Cubes := (q83xInput.drop 197)
theorem z150Ok : Cover pMidSix .small 233 z150 :=
  (q83xDone.slice (offset:=197) (m:=233) (by decide +kernel)).apply (z140Ok.routeTo (v:=(q83xLeft.drop 197)) (code:=0x02f202f10173023f03080352023e02210220021e021d021b021902170216021402120210014e014c020e014a020c020a0208020702050204020101ff01fe01fd014401fb01fa01f701f501f301f101f001ee01ec01ea01e801e701e501e401e201e0013d01df013a013802c002bc01db01da01d8013401320130012e012c012a0128012401d601220120011f01d401d201d1011b0119011801ce0116011401cd011101cb01ca010e01c9010a01070105010402ba02b9010100ff00fd00fb01c201c101c001bf01bd01bb022e022d01b801b600f901b301b1034d02b102ae01ad01ab00f502e201a901a701a5017101a1034b019e00ec019c019a00ea022c01980195022b00e50192028d018e0348016c016b018b00dd00db018a022a02fa00d600d400cd0183018200cb00c900c7018100c500c300c100bf00bd00ba00b8017d027300b5016a027000b200b000ae00ab00a900a600a303410169017b009b009901670095026a008a0088008600840082017803390337007f007d007a00760071006f0165006c00680066017402610164016301620057032d00520050004f004a0047015f00400037003200300227002e002c015c002800260024015b015902260158001700140012000d0006015500030001) (by decide +kernel) (by decide +kernel)) (z140Ok.routeTo (v:=(q83xRight.drop 197)) (code:=0x031d015402ee024003530231023001530152021f0151021c021a02180150021502130211014f014d020f014b020d020b02090149020602c30148020001470146014501fc014301f801f601f401f2014201ef01ed01eb01e9014101e60140013f01e1013e013c013b0139034f02bd01dc013601d9013501330131012f012d012b0129012501d70123012101d5011e01d3011d011c011a01d001cf011701150113011201cc0110010f010d010b0108010601c702bb01c50102010000fe00fc01c302b802b702b601be01bc02b501ba01b901b700fa01b401b2034e01b002af01ae01ac00f602e300f202a501a601a400f002df00ee00ed019d019b00eb0199034a0196019400e600e400e3018f02d9016d018c034400de00dc00da018900d900d700d501840277027600cc00ca00c8027500c600c400c200c000be00bb017e00b7027400b600b4027100b300b100af00ac00aa00a700a40342009d026e009c009a00970096026b008b00890087008500830267033a03380080007e007b007700720070006e006d006900670175033100610060005d0058032e00530051032c004b0048025b0041003800330031024e002f002d015d002900270025002300220325001c001800150013000e0007000500040002) (by decide +kernel) (by decide +kernel))
def z151 : Cubes := (q97xInput.drop 58)
theorem z151Ok : Cover pMidSix .small 52 z151 :=
  (q97xDone.slice (offset:=58) (m:=52) (by decide +kernel)).apply (z140Ok.routeTo (v:=(q97xLeft.drop 58)) (code:=0x031a02ec031803160314031202430310030e030c030a0354030503030301035002ff02c402410202013702b0019f0298029700e7016e02fd028a00e10288019002fb00d200d100ce0272009e008f0266007400640062005a004d004c02cb004202f30010000b0009) (by decide +kernel) (by decide +kernel)) (z140Ok.routeTo (v:=(q97xRight.drop 58)) (code:=0x031b0172031903170315031303550311030f030d030b03090306030403020351030002e60242020301dd01af01a00170019700e8016f02fe028b028901910287034500d3018800cf017c009f02690166007500650063005b004e0160015e004302f40011000c000a) (by decide +kernel) (by decide +kernel))
def z152 : Cubes := (q107xInput.drop 86)
theorem z152Ok : Cover pMidSix .small 62 z152 :=
  (q107xDone.slice (offset:=86) (m:=62) (by decide +kernel)).apply (z140Ok.routeTo (v:=(q107xLeft.drop 86)) (code:=0x02380237023402330232023d023c023b012602e400f700f400f302a602e102e002de029a00ef029300e902dd02dc02da00e200e002d400d0026f033f033e033c0090008c007c03350334026302d2007902d102d0005f02cd02cc004500440258003e0327003600350034002b002a00210248001e001d0320031f0008) (by decide +kernel) (by decide +kernel)) (z140Ok.routeTo (v:=(q107xRight.drop 86)) (code:=0x02f002ef02ed02eb02ea02e902e802e70127022f02ac02a802a701a8034c02a4029f029b0299029402920349019302db028c028402d5027801680340026d033d033b026802640336017602d30333033202620229033002ce032b025a0259032a03290328025603260254024d024c0324032303220321022502240246) (by decide +kernel) (by decide +kernel))
def z153 : Cubes := (q117xInput.drop 88)
theorem z153Ok : Cover pMidSix .small 80 z153 :=
  (q117xDone.slice (offset:=88) (m:=80) (by decide +kernel)).apply (z140Ok.routeTo (v:=(q117xLeft.drop 88)) (code:=0x031c0244030702e501f901de01c8010c010901c6010301a30180017f00bc00b900ad00a800a500a200a100a00098017a026c009400930092009102f9008e0179008d01770265008100780073006b006a005e005c0260025f0059005602cf025e032f025d025c00550054016100490046003f003d003c0257003b003a0039015a02c5024a02490020001f02f50157001b001a0019015600160247000f0000031e) (by decide +kernel) (by decide +kernel)) (z140Ok.routeTo (v:=(q117xRight.drop 88)) (code:=0x023a0239023602350223022202c202c101e302bf02be01c402b402b302b201b500f802ad02ab01aa02aa02a900f1018701a202a302a202a102a0029e029d0186029c01850296029502910290028f028e02fc018d02860285034700df02d802d7034602d60283028202810280027f027e027d027c00d80343027b027a0279025502ca022802c902f802f702f60253025202c802510250024f02c702c6024b0245) (by decide +kernel) (by decide +kernel))
def z154 : Cubes := z141.append 148 z142
theorem z154Ok : Cover pMidSix .small 404 z154 :=
  z141Ok.append z142Ok
def z155 : Cubes := z143.append 6 z144
theorem z155Ok : Cover pMidSix .small 50 z155 :=
  z143Ok.append z144Ok
def z156 : Cubes := z145.append 126 z146
theorem z156Ok : Cover pMidSix .small 141 z156 :=
  z145Ok.append z146Ok
def z157 : Cubes := z147.append 21 z148
theorem z157Ok : Cover pMidSix .small 30 z157 :=
  z147Ok.append z148Ok
def z158 : Cubes := z149.append 16 z150
theorem z158Ok : Cover pMidSix .small 249 z158 :=
  z149Ok.append z150Ok
def z159 : Cubes := z151.append 52 z152
theorem z159Ok : Cover pMidSix .small 114 z159 :=
  z151Ok.append z152Ok
def z160 : Cubes := z154.append 404 z155
theorem z160Ok : Cover pMidSix .small 454 z160 :=
  z154Ok.append z155Ok
def z161 : Cubes := z156.append 141 z157
theorem z161Ok : Cover pMidSix .small 171 z161 :=
  z156Ok.append z157Ok
def z162 : Cubes := z158.append 249 z159
theorem z162Ok : Cover pMidSix .small 363 z162 :=
  z158Ok.append z159Ok
def z163 : Cubes := z160.append 454 z161
theorem z163Ok : Cover pMidSix .small 625 z163 :=
  z160Ok.append z161Ok
def z164 : Cubes := z162.append 363 z153
theorem z164Ok : Cover pMidSix .small 443 z164 :=
  z162Ok.append z153Ok
def z165 : Cubes := z163.append 625 z164
theorem z165Ok : Cover pMidSix .small 1068 z165 :=
  z163Ok.append z164Ok
def z166 : Cubes := (q5xInput.drop 6)
theorem z166Ok : Cover pMidSix .small 250 z166 :=
  (q5xDone.slice (a:=6) (m:=250) (by decide +kernel)).cover
def z167 : Cubes := q6xInput
theorem z167Ok : Cover pMidSix .small 256 z167 :=
  q6xDone.cover
def z168 : Cubes := (q7xInput.drop 0)
theorem z168Ok : Cover pMidSix .small 7 z168 :=
  (q7xDone.slice (a:=0) (m:=7) (by decide +kernel)).cover
def z169 : Cubes := (q38xInput.drop 96)
theorem z169Ok : Cover pMidSix .small 71 z169 :=
  (q38xDone.slice (a:=96) (m:=71) (by decide +kernel)).cover
def z170 : Cubes := (q58xInput.drop 15)
theorem z170Ok : Cover pMidSix .small 95 z170 :=
  (q58xDone.slice (a:=15) (m:=95) (by decide +kernel)).cover
def z171 : Cubes := (q67xInput.drop 100)
theorem z171Ok : Cover pMidSix .small 18 z171 :=
  (q67xDone.slice (a:=100) (m:=18) (by decide +kernel)).cover
def z172 : Cubes := (q71xInput.drop 71)
theorem z172Ok : Cover pMidSix .small 7 z172 :=
  (q71xDone.slice (a:=71) (m:=7) (by decide +kernel)).cover
def z173 : Cubes := (q74xInput.drop 84)
theorem z173Ok : Cover pMidSix .small 22 z173 :=
  (q74xDone.slice (a:=84) (m:=22) (by decide +kernel)).cover
def z174 : Cubes := (q77xInput.drop 2)
theorem z174Ok : Cover pMidSix .small 2 z174 :=
  (q77xDone.slice (a:=2) (m:=2) (by decide +kernel)).cover
def z175 : Cubes := (q83xInput.drop 430)
theorem z175Ok : Cover pMidSix .small 82 z175 :=
  (q83xDone.slice (offset:=430) (m:=82) (by decide +kernel)).apply (z165Ok.routeTo (v:=(q83xLeft.drop 430)) (code:=0x01bc00e800e500e201bb00df00dd00db00d900d400d200cc00cb00c900c501de00c300bf00b600b000ac01d600a101ce038401cc0098009401c80092008e041e008901b0007e007c007800760072006d01ab0063005d005b005900550053005104070406004b00470045003f01a8040303ff037003a801a400230021001f0257001d01a10279027703ea028a03a103e500170014039f00110254000e039e000302750273) (by decide +kernel) (by decide +kernel)) (z165Ok.routeTo (v:=(q83xRight.drop 430)) (code:=0x00ea00e900e600e300e100e000de00dc00da00d500d300cd01e000ca00c603d200c400c000b700b100ad01d700a2009f009e02e40099009501c90093008f041f008a0085007f007d007900770073006e00690064005e005c005a00560054005203b40375004c0048004602a4003e03b10372037103a9002700240022002001c6001e001a027a027803eb03e903a203e60018001503e0001203df000f036a000402760274) (by decide +kernel) (by decide +kernel))
def z176 : Cubes := (q84xInput.drop 0)
theorem z176Ok : Cover pMidSix .small 105 z176 :=
  (q84xDone.slice (offset:=0) (m:=105) (by decide +kernel)).apply (z165Ok.routeTo (v:=(q84xLeft.drop 0)) (code:=0x024f03db042b03da01c4039c0399026f0396026e039403d704290390038d03d40268024d024b024902470196024501930191018f018d018b01890187018201c3017c017a0178017601740171016f023902360231022d016802240211020f01640205015e03460202033e01ff01fd01fb01f7015a01590158015601f001530151014e014901470145014301c1013f01e9013a0137013501320130012e012c012a012701220120011e011c01c001150113010e010c010a0108010601e600fe00fc00f900f701bf00f401be01bd00ef00ed00eb) (by decide +kernel) (by decide +kernel)) (z165Ok.routeTo (v:=(q84xRight.drop 0)) (code:=0x025001990198026703d9039d03d8039803970395027f025d036403d6038e027e025a024e024c024a024801970246019401920190018e018c018a018801830181017d017b01790177017501720170023d023702320195022b02250212021001650206015f04270203033f0200033c01fc0426023c016e016d016c01f1016b0152016a014a0148014601440142014001ea013b0138013601330131012f012d012b012801230121011f011d011b01160114010f010d010b0109010701e700ff00fd00fa00f800f600f500f300f100f000ee00ec) (by decide +kernel) (by decide +kernel))
def z177 : Cubes := (q97xInput.drop 110)
theorem z177Ok : Cover pMidSix .small 59 z177 :=
  (q97xDone.slice (offset:=110) (m:=59) (by decide +kernel)).apply (z165Ok.routeTo (v:=(q97xLeft.drop 110)) (code:=0x0280036703660363016303d3042400b8042100ae00aa01d300a603cf00a300a0009a0091009000860082007a041602ba006f006b0411040f03bb040d006002af040802a802a704040049003c003a0038040003f903f70035029a03ad03ab03f203ef03ed002503e803a303e403e2000b000a000803dc) (by decide +kernel) (by decide +kernel)) (z165Ok.routeTo (v:=(q97xRight.drop 110)) (code:=0x042a01c50270025b020e0329042500b9042200af0306030500a703d000a402ec009b02d402d300870083007b041701ac0070006c0412041003bc040e006102b0040901a9004d0405004a003d003b01a60401029e03f80036003203ae03ac03aa03f003ee002603a403e7036d03e3000c019f0009019b) (by decide +kernel) (by decide +kernel))
def z178 : Cubes := (q107xInput.drop 148)
theorem z178Ok : Cover pMidSix .small 96 z178 :=
  (q107xDone.slice (offset:=148) (m:=96) (by decide +kernel)).apply (z165Ok.routeTo (v:=(q107xLeft.drop 148)) (code:=0x036903680260025f025e025c026c026b026a0269021b0359035701620350038a0160034703380336032f015b011900fb00d7032100ce031d031500c200c100ba031100ab030200a900a800a502ef038302e20097009602d0008d008c02cc008b02c40084008102c002bf0075007402bd006a0068006700650413005f00580057004f004e004202a102a00039003703fc03fa00340033029b02990031036e002c002b0290001b027b028b0289001603e103a00007028500050002000103dd0271) (by decide +kernel) (by decide +kernel)) (z165Ok.routeTo (v:=(q107xRight.drop 148)) (code:=0x02520251039b039a039303920391038c038b0428035e035a035803560351034e03490348033903370330032e032c032803250322031f031e031604230313031201dd030b01d2030002f802f602f001b401b302d9037a01c702cf02ce041d041c02c502c3041b041a04190418037801ae041502b902b800660258040b02b302b202aa02a902a502a201a7040203fe03fd03fb029d029c03f603f503f4036f03f303f101a3028f028c03ec01a0028802560255036c03de036b0282028102530272) (by decide +kernel) (by decide +kernel))
def z179 : Cubes := (q117xInput.drop 168)
theorem z179Ok : Cover pMidSix .small 192 z179 :=
  (q117xDone.slice (offset:=168) (m:=192) (by decide +kernel)).apply (z165Ok.routeTo (v:=(q117xLeft.drop 168)) (code:=0x0365026d03d5038f027d027c0186018501840180017f017e0173015d015c015701ef015501540150014f014d014c014b014101ee013e013d013c01ed01ec032d01eb01390134012901260125012401e8011a0118032b032a011701120111011001050104010301020101010001e501e401e300f201e201e100e700e401ba00d8032703260324032300d6032000d100d000cf031c031b031a031901b901df0318031700c800c7031400be00bd00bc00bb00b501dc00b40310030f030e01b800b3030d030c00b201d801d501d401b202d802d702d602d501ca02d202d102cd01b1008802cb02ca02c902c801af02c7037902c602c202c1008002be007103bf02bc02bb01ad03be03bd0414006202b70377040c03ba02b602b502b401aa02b1040a037602ae02ad03b902ac03b803b703b603b502ab005002a6004400430041004003b3037403b2037302a3029f03b003af01a502980030002f002e002d0297002a00290296002800190013028702860010000d019e00060284019d02830000019a) (by decide +kernel) (by decide +kernel)) (z165Ok.routeTo (v:=(q117xRight.drop 168)) (code:=0x02660265026402630262026102440243024202410240023f023e023b023a023802350234023302300362022f022e0169022c022a022903610228022702260360035f0223022202210220021f021e021d021c021a035d035c02190218021702160167035b0215016602140213020d020c0355020b020a02090208020702590354035303520204034f034d034c034b034a0161034503440343034201c2020103410340033d01fe033b01fa033a01f901f8033501f601f503340333038901f401f30332033101f201db01da01d901b7030a03090308030701cb03040303030101b601d102ff02fe02fd02fc01b501d0038802fb02fa02f903d102f701cf03ce02f502f402f303cd03cc042002f202f103cb038703ca03c902ee02ed02eb02ea0386038502e902e803c803c703c603c503c4038202e702e602e5009d03c3009c01cd03810380037f037e02e303c203c1037d02e102e002df02de02dd02dc02db02da037c037b03c003a70295029402930292029103a6001c03a501a2028e028d019c) (by decide +kernel) (by decide +kernel))
def z180 : Cubes := z166.append 250 z167
theorem z180Ok : Cover pMidSix .small 506 z180 :=
  z166Ok.append z167Ok
def z181 : Cubes := z168.append 7 z169
theorem z181Ok : Cover pMidSix .small 78 z181 :=
  z168Ok.append z169Ok
def z182 : Cubes := z170.append 95 z171
theorem z182Ok : Cover pMidSix .small 113 z182 :=
  z170Ok.append z171Ok
def z183 : Cubes := z172.append 7 z173
theorem z183Ok : Cover pMidSix .small 29 z183 :=
  z172Ok.append z173Ok
def z184 : Cubes := z174.append 2 z175
theorem z184Ok : Cover pMidSix .small 84 z184 :=
  z174Ok.append z175Ok
def z185 : Cubes := z176.append 105 z177
theorem z185Ok : Cover pMidSix .small 164 z185 :=
  z176Ok.append z177Ok
def z186 : Cubes := z178.append 96 z179
theorem z186Ok : Cover pMidSix .small 288 z186 :=
  z178Ok.append z179Ok
def z187 : Cubes := z180.append 506 z181
theorem z187Ok : Cover pMidSix .small 584 z187 :=
  z180Ok.append z181Ok
def z188 : Cubes := z182.append 113 z183
theorem z188Ok : Cover pMidSix .small 142 z188 :=
  z182Ok.append z183Ok
def z189 : Cubes := z184.append 84 z185
theorem z189Ok : Cover pMidSix .small 248 z189 :=
  z184Ok.append z185Ok
def z190 : Cubes := z187.append 584 z188
theorem z190Ok : Cover pMidSix .small 726 z190 :=
  z187Ok.append z188Ok
def z191 : Cubes := z189.append 248 z186
theorem z191Ok : Cover pMidSix .small 536 z191 :=
  z189Ok.append z186Ok
def z192 : Cubes := z190.append 726 z191
theorem z192Ok : Cover pMidSix .small 1262 z192 :=
  z190Ok.append z191Ok
def z193 : Cubes := (q7xInput.drop 7)
theorem z193Ok : Cover pMidSix .small 249 z193 :=
  (q7xDone.slice (a:=7) (m:=249) (by decide +kernel)).cover
def z194 : Cubes := q8xInput
theorem z194Ok : Cover pMidSix .small 256 z194 :=
  q8xDone.cover
def z195 : Cubes := (q9xInput.drop 0)
theorem z195Ok : Cover pMidSix .small 152 z195 :=
  (q9xDone.slice (a:=0) (m:=152) (by decide +kernel)).cover
def z196 : Cubes := (q38xInput.drop 167)
theorem z196Ok : Cover pMidSix .small 89 z196 :=
  (q38xDone.slice (a:=167) (m:=89) (by decide +kernel)).cover
def z197 : Cubes := (q39xInput.drop 0)
theorem z197Ok : Cover pMidSix .small 34 z197 :=
  (q39xDone.slice (a:=0) (m:=34) (by decide +kernel)).cover
def z198 : Cubes := (q58xInput.drop 110)
theorem z198Ok : Cover pMidSix .small 86 z198 :=
  (q58xDone.slice (a:=110) (m:=86) (by decide +kernel)).cover
def z199 : Cubes := (q67xInput.drop 118)
theorem z199Ok : Cover pMidSix .small 32 z199 :=
  (q67xDone.slice (a:=118) (m:=32) (by decide +kernel)).cover
def z200 : Cubes := (q71xInput.drop 78)
theorem z200Ok : Cover pMidSix .small 18 z200 :=
  (q71xDone.slice (a:=78) (m:=18) (by decide +kernel)).cover
def z201 : Cubes := (q74xInput.drop 106)
theorem z201Ok : Cover pMidSix .small 34 z201 :=
  (q74xDone.slice (a:=106) (m:=34) (by decide +kernel)).cover
def z202 : Cubes := (q78xInput.drop 14)
theorem z202Ok : Cover pMidSix .small 3 z202 :=
  (q78xDone.slice (a:=14) (m:=3) (by decide +kernel)).cover
def z203 : Cubes := (q84xInput.drop 105)
theorem z203Ok : Cover pMidSix .small 245 z203 :=
  (q84xDone.slice (offset:=105) (m:=245) (by decide +kernel)).apply (z192Ok.routeTo (v:=(q84xLeft.drop 105)) (code:=0x02a302a20246024502bf03cb038b03890429042802b0042702bd02bc042402bb01fa01f801f601f401f201f001ee01ec01ea01e801e601e401e201e001de01dc01da01d801d501d301d1028c028a01cd01cb0244024301c401c201be01bb01b901b601ac01aa01a8024201a301a0019d01990197019501930191018f018d018b01890187018501830181017f017d017b0179017501730241016e016c016a016601620240015d0159015701550153023e0150014e014c014a0148014601440141013e013a013801360134012e012c012a0125012002660260025f02af023c023b0111023a0254010c010801050251025000fa00f700f400f300f100ef00ed00eb00e900e700e500e300e000db00d900d700d500d200d100ce00ca00c800c500bf00bc00b900b700b500b200ae00a800a600a400a200a0009d024e009b00960090008d008a0086008302ac02ab0081007c007a02aa0488007803c20076006f006d006b0228022603bb03fb005b005900570220004d03f5004b021d046a03f10466046503f000410461003b045b0457045500380033021b03a703a603e500300216044603df04420440039e043e002900260024021300210212001c02ce02cb03990397020c020b03d50015039503d30207000e000c03d2000a0008000503d0000002c202c002d702d6042e) (by decide +kernel) (by decide +kernel)) (z192Ok.routeTo (v:=(q84xRight.drop 105)) (code:=0x01fd01fc0247038d042b042a038c038a0388038703ca02d404eb04ea02d304e801fb01f901f701f501f301f101ef01ed01eb01e901e701e501e301e101df01dd01db01d901d601d401d2028d028b01ce01cc01ca01c701c501c301bf01bc01ba01b701ad01ab01a901a501a401a1019e019a01980196019401920190018e018c018a01880186018401820180017e017c017a017601740172016f016d016b016701630160015e015a01580156015401520151014f014d014b0149014701450142013f013b013901370135012f012d012b01260121036b036703660362013c01290128010f0359011f011d0106034c034b00fb00f8011c011b00f200f000ee00ec00ea00e800e600e400e100dc00da00d800d600d3011a00cf00cb00c900c600c000bd00ba00b800b600b300af00a900a700a500a300a1009e0321009c00970091008e008b00870084049404930082007d007b024a0489007903c300770070006e006c0067024803bc03b9005c005a00580221004e03b4004c0046046b046903b103b003af00420462003c045c0458045600390034044e03a803e803e600310217044703a004430441039f03dd002a00270025002300220020001d02cf02cc039a0398020d03d604390016039603d40010000f000d0433000b0009000603d1000102c302c1020403930202) (by decide +kernel) (by decide +kernel))
def z204 : Cubes := (q97xInput.drop 169)
theorem z204Ok : Cover pMidSix .small 103 z204 :=
  (q97xDone.slice (offset:=169) (m:=103) (by decide +kernel)).apply (z192Ok.routeTo (v:=(q97xLeft.drop 169)) (code:=0x02a6039002a403cd038e038604ec03810380037f037d037c037a0378037701400375036a0118036001160114011303550103034804cb034500fc033f033e04c40338033700c100b004b0032603230322009a0412040f007e0075007300710068048300660480030b040003fe006403fc047200620060005f0306005503f80050046f03f30049004703f200440463003f03ee045f0459045403ec03eb044c044a02f302f203e903e703e303e203e00444043d043c043b001e02cd02e4043a02e20438043700120434043202c602c4) (by decide +kernel) (by decide +kernel)) (z192Ok.routeTo (v:=(q97xRight.drop 169)) (code:=0x0392039102a5038f03cc04ed02be028f027e027d037e027701a6026e023f0376013d026503c90256011704e004df025301040237023600fe00fd023400f60232023100dd033300b1022e022d022b00aa024d024c0410007f040a040803be00690484030c04810065040103ff030903fd03fa006300610223005d005603f9030303f603f4004a0048021e021c046402fe03ef0460045a02f903ed0450044d044b021903ea0218044803e4021503e10445039d039c02ef001f02b902e502e303d802df02dd0013020602db03ce02c5) (by decide +kernel) (by decide +kernel))
def z205 : Cubes := (q107xInput.drop 244)
theorem z205Ok : Cover pMidSix .small 155 z205 :=
  (q107xDone.slice (offset:=244) (m:=155) (by decide +kernel)).apply (z192Ok.routeTo (v:=(q107xLeft.drop 244)) (code:=0x038202ba01a704e6037404e404e20127037001240123036d01220357035604dc035404d9010d04d7010b0350034e04d504d304d104cf04cd034a0349010000ff0343034204c8034100f9033d04c504c2033c00f504bf033a00de00d400c704bb00c404b800be032f04b6032e04b404b2032d032b00b403280327032500ac00ab009f04af04ae04ac04aa0320009904a704a5009404a304a1049f049d049b0093049a0092008f0497008c0089008503c50490048e048c0316031500720406006a04870485047f047e03ba0308047b0479047704750473005e0305005403b70470046d03b6030203010045046803b20043003e003d045d03ad045303ab0452003a02f6003700360035044902f103a3003203a1002e002d001b001a03da02d003d903d7001702dc0014001102ca0004000302c902d902c8) (by decide +kernel) (by decide +kernel)) (z192Ok.routeTo (v:=(q107xRight.drop 244)) (code:=0x04e902d2037b04e704e5037304e303720371036f036e04e1036c035804de04dd04db04da035204d804d60351034f034d04d404d204d004ce010104cc03470346034404ca04c904c70340023304c604c304c1033b04c004be0339033604bd04bc04ba04b90331033004b7023004b504b3022f032c032a032904b1022c00ad0324022a02ae02ad04ad04ab04a9031f04a804a6031e04a404a204a0049e049c031b03c703180499049804960317049504920491048f048d048b03c4040702a9030f02270486030a0225047d0224047c047a047804760474030703b8030404710222046e046c03b5021f030003b3046702ff02fd02fc045e03ae02f803ac03aa02f703a902f50451044f02a803a503a403a202f0043f03de02ee039b020f02e7020e02a702e004360435039402da04310430042f03cf02d8) (by decide +kernel) (by decide +kernel))
def z206 : Cubes := (q117xInput.drop 360)
theorem z206Ok : Cover pMidSix .small 128 z206 :=
  (q117xDone.slice (offset:=360) (m:=128) (by decide +kernel)).apply (z192Ok.routeTo (v:=(q117xLeft.drop 360)) (code:=0x01fe042d042c02d50385038403830426042502d101d701c901c801c601c101c001bd01b801b501b4027001b301b201b101b001af01ae026f037901a2019f019c019b017801770171017001690168016501640161015f015c015b0143026d026c0133013201310130011e025501120110010e02390353010a010901070102023802520235041700e200df00d000cd00cc00c303c80335033400c20416033200bb024f04150414009804130095031d0411031c031a0319040e03c60088040d040c008002490482030d04020053005203f70051004f004002fb02fa02f4021a002f0214002c002b00280019001802e1020a02de0209020800070205000202c70201) (by decide +kernel) (by decide +kernel)) (z192Ok.routeTo (v:=(q117xRight.drop 360)) (code:=0x02b8020001ff02b702b602b502b402b302b202b102a102a0029f029e029d029c029b029a0299029802970296029502940293029202910290028e01d001cf0289028802870286028502840283028202810280027f027c027b027a02790278027602750274027302720271026b026a02690268026703690368026402630262023d0261025e0423025d025c025b025a0259011904220365036403630421042002580257041f041e041d041c0361035f035e035d035c035b041b041a0115035a04190418024b048a0314040b040903c103c0007403bf0313031203110310022903bd040504040403030e02ed02ec02eb02ea02e9021103dc03db021002e802e60203) (by decide +kernel) (by decide +kernel))
def z207 : Cubes := z193.append 249 z194
theorem z207Ok : Cover pMidSix .small 505 z207 :=
  z193Ok.append z194Ok
def z208 : Cubes := z195.append 152 z196
theorem z208Ok : Cover pMidSix .small 241 z208 :=
  z195Ok.append z196Ok
def z209 : Cubes := z197.append 34 z198
theorem z209Ok : Cover pMidSix .small 120 z209 :=
  z197Ok.append z198Ok
def z210 : Cubes := z199.append 32 z200
theorem z210Ok : Cover pMidSix .small 50 z210 :=
  z199Ok.append z200Ok
def z211 : Cubes := z201.append 34 z202
theorem z211Ok : Cover pMidSix .small 37 z211 :=
  z201Ok.append z202Ok
def z212 : Cubes := z203.append 245 z204
theorem z212Ok : Cover pMidSix .small 348 z212 :=
  z203Ok.append z204Ok
def z213 : Cubes := z205.append 155 z206
theorem z213Ok : Cover pMidSix .small 283 z213 :=
  z205Ok.append z206Ok
def z214 : Cubes := z207.append 505 z208
theorem z214Ok : Cover pMidSix .small 746 z214 :=
  z207Ok.append z208Ok
def z215 : Cubes := z209.append 120 z210
theorem z215Ok : Cover pMidSix .small 170 z215 :=
  z209Ok.append z210Ok
def z216 : Cubes := z211.append 37 z212
theorem z216Ok : Cover pMidSix .small 385 z216 :=
  z211Ok.append z212Ok
def z217 : Cubes := z214.append 746 z215
theorem z217Ok : Cover pMidSix .small 916 z217 :=
  z214Ok.append z215Ok
def z218 : Cubes := z216.append 385 z213
theorem z218Ok : Cover pMidSix .small 668 z218 :=
  z216Ok.append z213Ok
def z219 : Cubes := z217.append 916 z218
theorem z219Ok : Cover pMidSix .small 1584 z219 :=
  z217Ok.append z218Ok
def z220 : Cubes := (q9xInput.drop 152)
theorem z220Ok : Cover pMidSix .small 104 z220 :=
  (q9xDone.slice (a:=152) (m:=104) (by decide +kernel)).cover
def z221 : Cubes := q10xInput
theorem z221Ok : Cover pMidSix .small 256 z221 :=
  q10xDone.cover
def z222 : Cubes := q11xInput
theorem z222Ok : Cover pMidSix .small 256 z222 :=
  q11xDone.cover
def z223 : Cubes := q12xInput
theorem z223Ok : Cover pMidSix .small 256 z223 :=
  q12xDone.cover
def z224 : Cubes := q13xInput
theorem z224Ok : Cover pMidSix .small 256 z224 :=
  q13xDone.cover
def z225 : Cubes := (q14xInput.drop 0)
theorem z225Ok : Cover pMidSix .small 197 z225 :=
  (q14xDone.slice (a:=0) (m:=197) (by decide +kernel)).cover
def z226 : Cubes := (q39xInput.drop 34)
theorem z226Ok : Cover pMidSix .small 222 z226 :=
  (q39xDone.slice (a:=34) (m:=222) (by decide +kernel)).cover
def z227 : Cubes := (q40xInput.drop 0)
theorem z227Ok : Cover pMidSix .small 8 z227 :=
  (q40xDone.slice (a:=0) (m:=8) (by decide +kernel)).cover
def z228 : Cubes := (q58xInput.drop 196)
theorem z228Ok : Cover pMidSix .small 60 z228 :=
  (q58xDone.slice (a:=196) (m:=60) (by decide +kernel)).cover
def z229 : Cubes := (q59xInput.drop 0)
theorem z229Ok : Cover pMidSix .small 48 z229 :=
  (q59xDone.slice (a:=0) (m:=48) (by decide +kernel)).cover
def z230 : Cubes := (q67xInput.drop 150)
theorem z230Ok : Cover pMidSix .small 40 z230 :=
  (q67xDone.slice (a:=150) (m:=40) (by decide +kernel)).cover
def z231 : Cubes := (q71xInput.drop 96)
theorem z231Ok : Cover pMidSix .small 14 z231 :=
  (q71xDone.slice (a:=96) (m:=14) (by decide +kernel)).cover
def z232 : Cubes := (q74xInput.drop 140)
theorem z232Ok : Cover pMidSix .small 27 z232 :=
  (q74xDone.slice (a:=140) (m:=27) (by decide +kernel)).cover
def z233 : Cubes := (q77xInput.drop 4)
theorem z233Ok : Cover pMidSix .small 3 z233 :=
  (q77xDone.slice (a:=4) (m:=3) (by decide +kernel)).cover
def z234 : Cubes := (q79xInput.drop 0)
theorem z234Ok : Cover pMidSix .small 1 z234 :=
  (q79xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z235 : Cubes := (q84xInput.drop 350)
theorem z235Ok : Cover pMidSix .small 162 z235 :=
  (q84xDone.slice (offset:=350) (m:=162) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q84xLeft.drop 350)) (code:=0x0475017e017c017a02fb016f0168016502f90162015a02f70151014f014d014a0148014601440142013e013c013a013801360133012d0120011e02f4060b02f2045c045a04590117045404530111010a0108010602f100ff00fd02f002ee00ef00eb00e400e204fe02ea00e002e702e600d900d000cc00ca00c802dc00be00bc00ba00b800b600b000ad00a700a500a3042205e80420009e0099041d02db057a0578009202d8008c0088008602d40080056e0072040a006c00670063006102ca05cc005a0058004f004b05c60047004502c402c3053e02bf02be03ef053903ed04ce03e9003d03e404c502ba02b904c203e103da003404bb002a02b60025001f001902b302b2001203a702ae036c051b04b003c2038805b103a1039f04ae03bd039903860397039502a40384036702a0029e029c03660365036402970363029405b00382) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q84xRight.drop 350)) (code:=0x060f017f017d017b017604700169016601640163015b015901520150014e014b0149014701450143013f013d013b013901370134012e0121011f0462060c02f30606011a01190118011501140112010b010901070105010000fe0601044c00f000ec00e500e304ff010100e105f605f105ef00ea00cd00cb00c900c000bf00bd00bb00b900b700b100ae00a800a600a400a005e90421009f009a0096057c057b0579009305e0008d008900870416008105df0073006e006d00680064006205ce05cd005b005900500065004900480046054004d4053f03f404d003f0053a03ee03ec003f003e003b04c605c104c404c303e203db003504bc002b002700260020001a03d20014001303a803cc02ad04b203c3000203a3051503a203a004af039b039a03870398039602a5038502a202a1029f029d029b029a029902980296029502910383) (by decide +kernel) (by decide +kernel))
def z236 : Cubes := (q85xInput.drop 0)
theorem z236Ok : Cover pMidSix .small 90 z236 :=
  (q85xDone.slice (offset:=0) (m:=90) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q85xLeft.drop 0)) (code:=0x030a062b03920391062a06290390038f038d028c028a028802860280027e027c027a0278027602740272026d026b02690261025c025b025a02590257025502520250024e024c024a0248024603080241023f023e02370236022d030702260224021b02190209020702010306030501f201f001ee01ec01ea01e701e101df01db01d801d201d001ce01cc01ca01c801c501c101bf01bd01bb01b901b501ae01a1019f019d019b03010484018b01850182018002fc) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q85xRight.drop 0)) (code:=0x030b03af04a104a003ae03790628062705ae028d028b028902870281027f027d027b0279027702750273026e026c026a026202850284028302820258025602530251024f024d024b02490247024302420264026302380260022e022802270225021c021a020a02080202020001fe01f301f101ef01ed01eb01e801e201e001dc01d901d301d101cf01cd01cb01c901c601c201c001be01bc01ba01b601af01a201a0019e019c03020485018c0186018301810610) (by decide +kernel) (by decide +kernel))
def z237 : Cubes := (q97xInput.drop 272)
theorem z237Ok : Cover pMidSix .small 240 z237 :=
  (q97xDone.slice (offset:=272) (m:=240) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q97xLeft.drop 272)) (code:=0x05fe05fc00fc044605ab05a9044505a600fb05a300f900f700f600f300f100ed00e8043f05fa05f905f805f705a1059f059e043a059b05f3059900de043800dc00db059805f00596059405920590058f04f8058c00d8043405ee058a05ed058805860584043300d600d400d200d1043000ce00c7042e042d00c5042c00c3042b00c100b400b200af042900ab058300aa042600a9042400a200a1041f057f009c009b057e05e405e1009800970094041b041a057505730091041805720570008f0417008a0084008300820413007e056f0412007b041005de05dd05690567040f05da0079007805d90564056205d7056005d504ea0076040d0074055b05d3007105d205d104080557006b0555055305cf006a006902ce03fc005e005d054f04e405cb04e004df054c054b054a0548054603f904dc04da00550053054404d8005203f600510542004d05c905c8004a004302c103f503f304d3004204d1053b04cf05c500400536053405c405c304c904c8053103e5052e003c052c03e3052b04c1052903df05c003dd04be0039052503d8003005bd002c00280023002103d6001d001b03d30017001503d105230010000e02b0052004b6000d000c03cd051f03ca05b703a602ac000503c703c504b103c40003051a05180517051603a402a30368) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q97xRight.drop 272)) (code:=0x05ff05fd0448044705ac05aa05a805a705a505a4044400f805fb00f400f200ee00e902e9043e02e8043d043c05a205a005f5059d059c05f4059a043905f200dd04fc02e502e4059705950593059104f9058e058d0435058b02e302e2058904f50587058500d702e100d500d30432043100cf02e0042f02df00c600c402de00c202dd00b500b3042a05ec00ac05eb0428042704250582042305ea05810580009d05e705e605e505e2041e057d02d9041c02d705760574041904f102d505710090008e008b008502d304150414007f02d2007d007c056d056c056b056a056805dc05db007a056602d10565056305d8056105d6055f040e055d0075055c05d4040c055a02cf0409055804070556055405d004e90406037502cd005f02cc02cb054e02c904e1054d02c802c702c60549054704dd054504db0056005404d902c503f803f704d70543004e04d6054105c7004402c202c0053d053c03f204d203f102bd03ea053704cc053503e804ca03e6053305320530052f052d04c702bb05c2052a03e0052804c004bf0527003a052603d905be04ba002d00290024002202b5001e03d503d40018001604b905240011000f037102af03ce05bb05ba04b505b903cb04b403c9036b000605b503c602aa02a9000405b4051903bf05b20000036a0369) (by decide +kernel) (by decide +kernel))
def z238 : Cubes := (q98xInput.drop 0)
theorem z238Ok : Cover pMidSix .small 119 z238 :=
  (q98xDone.slice (offset:=0) (m:=119) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q98xLeft.drop 0)) (code:=0x0290062d03b804ab04a9050e05af03ad02340232022f02220220021e021d02170216049a021302100499020d020b020401fc049801fa049501f801f7049304920490048e01e901e6048b01e401e301b201b001ab01aa01a801a601a401a3048606230622048106200193047f0191061e061d061c061a061801900615018e018d047a05ad0613047901890188018401740473047201710170046e046d016c016a015f015d015c046b046a04690156015404680131012f012a01290465060d01260125012301220460060a045e0607011c011b045b06030457045501130450010f044e010d010c01030600044a0449) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q98xRight.drop 0)) (code:=0x062f062e062c030904aa0393049f062602350233023002230221021f049d0218049c049b02140211020f020e020c020501fd01fb0497049601f9049401f603040491048f048d048c062501e5048a01b301b101ac030301a901a701a50489048706240483048206210480061f047e0300047d02ff061b061906170616047c047b018a061402fe02fd04780612047601750474017301720471046f016e016d016b0160015e046c02f8015802f601570155015301320130012b04670466060e01270464012404630461045f06090608011d045d060506040458045604520451044f0602010e044d010402ef044b02ed) (by decide +kernel) (by decide +kernel))
def z239 : Cubes := (q107xInput.drop 399)
theorem z239Ok : Cover pMidSix .small 46 z239 :=
  (q107xDone.slice (offset:=399) (m:=46) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q107xLeft.drop 399)) (code:=0x05130511035e04a3038e038c038b038a0389061104fa04f604f305e3057704ef04ed055e0070006f006604e2004c004104cb03e703de05bf03dc002f002e001c04b7051e05b804b3000b000a000900080007000103a505b3039403ba) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q107xRight.drop 399)) (code:=0x05140512028e050f049e03ac03ab03aa03a9018704fb04f704f4037702da04f004ee0376040b05590405037405ca03eb0373037202b802b704bd03d705bc02b40370036f036e036d02ab051d05b6051c03c803c103c002a703bc0362) (by decide +kernel) (by decide +kernel))
def z240 : Cubes := (q117xInput.drop 488)
theorem z240Ok : Cover pMidSix .small 24 z240 :=
  (q117xDone.slice (offset:=488) (m:=24) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q117xLeft.drop 488)) (code:=0x03fb04e3005c03fa005704de04d5053804cd02bc00380037003600330032003102a802a603be039e039d039c029203b9) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q117xRight.drop 488)) (code:=0x0404040304020401040004e804e7055204e6055103ff03fe006003fd055004e502b10522052103d004b803cf029303bb) (by decide +kernel) (by decide +kernel))
def z241 : Cubes := (q118xInput.drop 0)
theorem z241Ok : Cover pMidSix .small 111 z241 :=
  (q118xDone.slice (offset:=0) (m:=111) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q118xLeft.drop 0)) (code:=0x0360035f035d0510035c035b03b703b604a804a703b103b004a604a504a404a202710270026f02680267026602650254024502440240023d023c023b023a02390231022c032d022b022a0229032c0215021202060203032b01ff032a01f501f401de01dd01da01d701d601d501d4032901c7032801c401c301b801b701b401ad0192018f0315050804770314031301790178017702fa03120167016102f50311014c014101400135012c0128050705060116011005050102050400fa00f500df043b04fd00da0437030d0436030c04f2009502d6041104ec04eb007702d0) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q118xRight.drop 0)) (code:=0x04ad04ac03610381028f03b503b403b30380037f03b2037e037d037c037b037a035a0359035803570356035503540353035203510350034f034e034d034c034b034a0349034803470346034503440343025f025e034203410340033f033e033d033c033b033a0339033803370336033503340333033203310330032f032e025d019a01990327050d04880326032503240323032203210320031f031e031d031c031b031a0319031803170198050c050b01970196050a031605090195019403100443050300e70442030f0441030e050200e602ec044003780501050002eb) (by decide +kernel) (by decide +kernel))
def z242 : Cubes := z220.append 104 z221
theorem z242Ok : Cover pMidSix .small 360 z242 :=
  z220Ok.append z221Ok
def z243 : Cubes := z222.append 256 z223
theorem z243Ok : Cover pMidSix .small 512 z243 :=
  z222Ok.append z223Ok
def z244 : Cubes := z224.append 256 z225
theorem z244Ok : Cover pMidSix .small 453 z244 :=
  z224Ok.append z225Ok
def z245 : Cubes := z226.append 222 z227
theorem z245Ok : Cover pMidSix .small 230 z245 :=
  z226Ok.append z227Ok
def z246 : Cubes := z228.append 60 z229
theorem z246Ok : Cover pMidSix .small 108 z246 :=
  z228Ok.append z229Ok
def z247 : Cubes := z230.append 40 z231
theorem z247Ok : Cover pMidSix .small 54 z247 :=
  z230Ok.append z231Ok
def z248 : Cubes := z232.append 27 z233
theorem z248Ok : Cover pMidSix .small 30 z248 :=
  z232Ok.append z233Ok
def z249 : Cubes := z234.append 1 z235
theorem z249Ok : Cover pMidSix .small 163 z249 :=
  z234Ok.append z235Ok
def z250 : Cubes := z236.append 90 z237
theorem z250Ok : Cover pMidSix .small 330 z250 :=
  z236Ok.append z237Ok
def z251 : Cubes := z238.append 119 z239
theorem z251Ok : Cover pMidSix .small 165 z251 :=
  z238Ok.append z239Ok
def z252 : Cubes := z240.append 24 z241
theorem z252Ok : Cover pMidSix .small 135 z252 :=
  z240Ok.append z241Ok
def z253 : Cubes := z242.append 360 z243
theorem z253Ok : Cover pMidSix .small 872 z253 :=
  z242Ok.append z243Ok
def z254 : Cubes := z244.append 453 z245
theorem z254Ok : Cover pMidSix .small 683 z254 :=
  z244Ok.append z245Ok
def z255 : Cubes := z246.append 108 z247
theorem z255Ok : Cover pMidSix .small 162 z255 :=
  z246Ok.append z247Ok
def z256 : Cubes := z248.append 30 z249
theorem z256Ok : Cover pMidSix .small 193 z256 :=
  z248Ok.append z249Ok
def z257 : Cubes := z250.append 330 z251
theorem z257Ok : Cover pMidSix .small 495 z257 :=
  z250Ok.append z251Ok
def z258 : Cubes := z253.append 872 z254
theorem z258Ok : Cover pMidSix .small 1555 z258 :=
  z253Ok.append z254Ok
def z259 : Cubes := z255.append 162 z256
theorem z259Ok : Cover pMidSix .small 355 z259 :=
  z255Ok.append z256Ok
def z260 : Cubes := z257.append 495 z252
theorem z260Ok : Cover pMidSix .small 630 z260 :=
  z257Ok.append z252Ok
def z261 : Cubes := z258.append 1555 z259
theorem z261Ok : Cover pMidSix .small 1910 z261 :=
  z258Ok.append z259Ok
def z262 : Cubes := z261.append 1910 z260
theorem z262Ok : Cover pMidSix .small 2540 z262 :=
  z261Ok.append z260Ok
def z263 : Cubes := (q14xInput.drop 197)
theorem z263Ok : Cover pMidSix .small 59 z263 :=
  (q14xDone.slice (a:=197) (m:=59) (by decide +kernel)).cover
def z264 : Cubes := q15xInput
theorem z264Ok : Cover pMidSix .small 256 z264 :=
  q15xDone.cover
def z265 : Cubes := q16xInput
theorem z265Ok : Cover pMidSix .small 256 z265 :=
  q16xDone.cover
def z266 : Cubes := q17xInput
theorem z266Ok : Cover pMidSix .small 256 z266 :=
  q17xDone.cover
def z267 : Cubes := q18xInput
theorem z267Ok : Cover pMidSix .small 256 z267 :=
  q18xDone.cover
def z268 : Cubes := q19xInput
theorem z268Ok : Cover pMidSix .small 256 z268 :=
  q19xDone.cover
def z269 : Cubes := (q20xInput.drop 0)
theorem z269Ok : Cover pMidSix .small 56 z269 :=
  (q20xDone.slice (a:=0) (m:=56) (by decide +kernel)).cover
def z270 : Cubes := (q40xInput.drop 8)
theorem z270Ok : Cover pMidSix .small 248 z270 :=
  (q40xDone.slice (a:=8) (m:=248) (by decide +kernel)).cover
def z271 : Cubes := (q41xInput.drop 0)
theorem z271Ok : Cover pMidSix .small 171 z271 :=
  (q41xDone.slice (a:=0) (m:=171) (by decide +kernel)).cover
def z272 : Cubes := (q59xInput.drop 48)
theorem z272Ok : Cover pMidSix .small 208 z272 :=
  (q59xDone.slice (a:=48) (m:=208) (by decide +kernel)).cover
def z273 : Cubes := q60xInput
theorem z273Ok : Cover pMidSix .small 256 z273 :=
  q60xDone.cover
def z274 : Cubes := q61xInput
theorem z274Ok : Cover pMidSix .small 256 z274 :=
  q61xDone.cover
def z275 : Cubes := q62xInput
theorem z275Ok : Cover pMidSix .small 256 z275 :=
  q62xDone.cover
def z276 : Cubes := (q63xInput.drop 0)
theorem z276Ok : Cover pMidSix .small 249 z276 :=
  (q63xDone.slice (a:=0) (m:=249) (by decide +kernel)).cover
def z277 : Cubes := (q67xInput.drop 190)
theorem z277Ok : Cover pMidSix .small 53 z277 :=
  (q67xDone.slice (a:=190) (m:=53) (by decide +kernel)).cover
def z278 : Cubes := (q71xInput.drop 110)
theorem z278Ok : Cover pMidSix .small 39 z278 :=
  (q71xDone.slice (a:=110) (m:=39) (by decide +kernel)).cover
def z279 : Cubes := (q74xInput.drop 167)
theorem z279Ok : Cover pMidSix .small 28 z279 :=
  (q74xDone.slice (a:=167) (m:=28) (by decide +kernel)).cover
def z280 : Cubes := (q76xInput.drop 0)
theorem z280Ok : Cover pMidSix .small 2 z280 :=
  (q76xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z281 : Cubes := (q77xInput.drop 7)
theorem z281Ok : Cover pMidSix .small 2 z281 :=
  (q77xDone.slice (a:=7) (m:=2) (by decide +kernel)).cover
def z282 : Cubes := (q80xInput.drop 0)
theorem z282Ok : Cover pMidSix .small 2 z282 :=
  (q80xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z283 : Cubes := q82xInput
theorem z283Ok : Cover pMidSix .small 1 z283 :=
  q82xDone.cover
def z284 : Cubes := (q85xInput.drop 90)
theorem z284Ok : Cover pMidSix .small 422 z284 :=
  (q85xDone.slice (offset:=90) (m:=422) (by decide +kernel)).apply (z262Ok.routeTo (v:=(q85xLeft.drop 90)) (code:=0x092d092c0186018205eb09c809c6092a092809c50925092409c30922092009c2017909c10176017409bf091d091b091905e30917091509bc079701700794016909120910016601650162016009ba09b9015d05e209b609b4015a01560154015105e109b209b0078605df09ae09ad090e09ac0148090c090a0908014501420140013e013b0139077d069a05dd01350133013105dc012e012c01260699090509030901090005d908fd08fb08f909aa08f7012109a909a808f307730772011905d705d609a205d505d409a008ed08eb05d308e908e7099f011408e608e405d108e108df05cf099c0112010c07660109010701050103010100fd05ce00fb05cd00f800f400f200f00999076005cc075c08dc099700ec00e800e608da099608d808d608d4075a00e000dd00db08d208d008ce099408cc099300d708ca08c808c7099108c400d1074d00ce00cb00c905c905c8099000c600c400c108c208c008be08bc08ba08b808b608b508b3098d08b108b000bb00b908af00b600b400b200b000ae069805c405c305c205c105c008ac08aa098a08a708a508a308a1089f0989089d089b05be0985095a08980896089405bd08920890088e088c088a0888088700a400a100a00884088205bc087f009b087d087b087a00960958087708750093008f0873008c008a0871086f086d086c086a0080098305b905b708670865086305b508620954085f085e085c085a0859098008530851084f084d0078084c084a097e00740072084408430841083f0951006c006800640062006005b3005d005b0059005705b20054005005b1004d004b071800480046069505af0834083305ad0694083105ac097c094f082f082e082d097705ab082a08280826082508240821081f081d081c094e081a0976081805a8081408120810080d08070805080305a4080107ff07fd096f07f9096d002e002605a2002407f105a0001507ee07ed07ea07e9001007e309420941000a059a0598093e093c06ee0595000507d6093a05940593059206ea06e806bf06bd06ab06b8068606e107d1058d07d0058706b506de057f057a0682057605740572056c056a05640562055f055d055b06d80558055605540552054e054c06d60549054705450541053f053d053b06d206d1053705350533053106d3052f052d06d006a7) (by decide +kernel) (by decide +kernel)) (z262Ok.routeTo (v:=(q85xRight.drop 90)) (code:=0x092e09cb0187018309ca09c909c7092b09290927092609c4018009230921017b017a091f0177017509c0091e091c091a09be0918091609bd079807960795016a09130911016702080163016109bb0790015e09b809b709b5015b015701550152078a09b309b10787014d09af0782090f014a0149090d090b0909014601430141013f013c013a013805de01370136013401320130012f012d0127012509060904090209ab08ff08fe08fc08fa012408f8012208f608f508f40774011b011a05d809a409a3077109a108ef08ee08ec011708ea08e8076f0115099e08e508e308e208e0099d08de0769010d099b010a010801060104010200fe00fc076200fa00f900f500f300f1099a0761075d099808dd075b00ed00e900e708db00e508d908d708d500e200e100de00dc08d308d108cf099508cd00d900d808cb08c9099208c608c500d200d000cf00cc00ca00c800c708c3074a00c500c2098f08c108bf08bd08bb08b908b7098e08b400c008b2074600bc00ba00b800b700b500b300b100af0118074100ad00a908ae098c08ad08ab08a908a808a608a408a208a000a8089e089c09870986089a089908970895089309590891088f088d088b0889073c00a500a2088608850883088108800733087e087c00980097087908780876009400900874008d008b08720870086e0984086b0081007d05ba086908680866086409820955086108600722085d085b071e0855085408520850084e0079097f084b09530075007308450071084208400952006d0069006500630061005f005e005c005a0058005600550051004f004e004c004a0049004705b00858085708560832097d083e071607150979083a083908380837082c082b082908270836071908220820081e07120950081b081900390816081508130811080e08080806080405a50701080007fe06fb096e0030002f00270025004207f20945001607ef06f507eb06f2001107e407e007df000b059b0940093f093d07dc00070006093b0002096c0001096b096a06e906c006be06e306e205910590058f058e058c058806b605810580057b0579057705750573056d056b056505630560055e055c055a0559055705550553054f054d054b054a0548054605420540053e053c096506d5053805360534053206d40530052e06a906a8) (by decide +kernel) (by decide +kernel))
def z285 : Cubes := (q86xInput.drop 0)
theorem z285Ok : Cover pMidSix .small 462 z285 :=
  (q86xDone.slice (offset:=0) (m:=462) (by decide +kernel)).apply (z262Ok.routeTo (v:=(q86xLeft.drop 0)) (code:=0x06780674066e066b052305210668051f051d051b066406620660065e065c065b0518065906570516065506530651064f064e051505140512064c0510064a050e050c050a05080506050406480502050004fe04fc04fa04f804f604f404f204f004ee04ec04ea04e804e604e404e204e004de04d804d604d404d204d004ce04c904c7064604c504c404c304c104bf04be04bd04bb04b904b704b504b304b104af04ad04ab04a904a704a504a304a1049f049d049c049b049904970495049404920490048e048c048a04880486064504830481047f047d047b04790477047504730471046f046d046b04690467046504630461045f045d045b04590457045504530451044f044d044b04490447044504430441043f043d043b04390437043504330431042f0935096406ce0643069e063f042a04280426042404220420041e041c041a04180416041404120410040e040c040a0408040604040402040003fe03fc03fa03f803f603f403f203f003ee03ec03ea03e803e603e403e203e003de03dc03da03d803d603d403d203d003ce03cc03ca03c8060e03c503c303c103bf03bd03bb03b903b703b503b303b103af03ad03ab03a903a703a503a303a1039f039d039b03990397039503930391038f038d038b03890387038503830381037f037d060d037a060c0371036f036d036b03690367036503630361035f035d035b03590357035503530351034f034d034b03490347034503430341033f033d033b03390337033503330331032f032d060a063c063b06b1032a032809300326032403220320031e031c031a031803160314031206070606060503060304030102fd02fb02f9060402f6060302ec02e402df02dd02db02d9060202d602d402d202d002ce060102cb02c902c702c502c3060002c002be02bc02ba02b802b602b402b202b002ae02ac02aa02a802a602a302a1029f029d029a0298029605ff05fe05fd028d02880286028402820280027e027c027a02780276027402720270026e026c026a026405fc0260025e025c025a025802550252024b0245023e02380230022e022a0221022009d9021c021902170212020a05f705f6020402030202020001ff01fd01fb05f501fa01f905f409d401f101ed01eb01ea01e901e701e501e301e101df01dd01db05f305f205f107ab01d001ce01cc01ca05f001c701c501c301c101bf01bd01bb01b901b701b501b301b105ef01ae01aa05ee01a701a501a301a1019f019d019c09d309d209d10198019709ce09cc01930191018f018d0189) (by decide +kernel) (by decide +kernel)) (z262Ok.routeTo (v:=(q86xRight.drop 0)) (code:=0x05290675066f066c0524052206690520051e051c066a06630661065f065d05280527065a0658051706560654065206500667051a05190513064d0511064b050f050d050b05090507050506490503050104ff04fd04fb04f904f704f504f304f104ef04ed04eb04e904e704e504e304e104df04d904d704d504d304d104cf04ca04c8064704c604dd04dc04c204c004db04da04bc04ba04b804b604b404b204b004ae04ac04aa04a804a604a404a204a0049e04cd04cc049a0498049604cb04930491048f048d048b048904870485048404820480047e047c047a04780476047404720470046e046c046a04680466046404620460045e045c045a04580456045404520450044e044c044a04480446044404420440043e043c043a043804360434043204300936042e06a30644060f0640042b04290427042504230421041f041d041b04190417041504130411040f040d040b0409040704050403040103ff03fd03fb03f903f703f503f303f103ef03ed03eb03e903e703e503e303e103df03dd03db03d903d703d503d303d103cf03cd03cb03c903c703c603c403c203c003be03bc03ba03b803b603b403b203b003ae03ac03aa03a803a603a403a203a0039e039c039a03980396039403920390038e038c038a03880386038403820380037e037c037b037703720370036e036c036a03680366036403620360035e035c035a03580356035403520350034e034c034a03480346034403420340033e033c033a03380336033403320330032e09e809e709e60931032b0329069d0327032503230321031f031d031b0319031703150313030d030a030903070305030202fe02fc02fa02f802f702f302ed02e502e002de02dc02da02d802d702d502d302d102cf02cd02cc02ca02c802c602c402c202c102bf02bd02bb02b902b702b502b302b102af02ad02ab02a902a702a402a202a0029e029b02990297029502940292028e02890287028502830281027f027d027b02790277027502730271026f026d026b026502620261025f025d025b025902560253024c0246023f02390231022f022b022209db09da021d021a02180213020b028a02050269026802670201026601fe01fc024a0249024801f807b1024701ee02440243024201e801e601e401e201e001de01dc01da01d901d207ac07aa01cf01cd01cb01c901c801c601c401c201c001be01bc01ba01b801b601b401b201b001af01ab01a901a801a601a401a201a0019e09d809d709d609d5021609d009cf09cd020c01920190018e0209) (by decide +kernel) (by decide +kernel))
def z286 : Cubes := (q98xInput.drop 119)
theorem z286Ok : Cover pMidSix .small 215 z286 :=
  (q98xDone.slice (offset:=119) (m:=215) (by decide +kernel)).apply (z262Ok.routeTo (v:=(q98xLeft.drop 119)) (code:=0x07cf03780375037309ea093309e909e409e206cc09e009de06c8096107ce07cc07ca07c807c7095c0310030e030b02ff02f002ee02e902e702e207c60290028f07c4028b0250024d0240023c023a0237023502340232022c07c002280223021b02140210020f020d07b607b507b201ef07b001d507ad01ac019a019901960194018c018a0188018407a00181079e017e017807990171016e016d016b01680164015f015c0153078907880783014b01470144013d012a01280123095b011f011e011d09a5011c077507700116076c0113076a0110010b00f600ea00e300df0757075300da075000d600d400d300cd074b00c30748074700be00bd074000aa098b073e098800a3009c009a00990095008e072b00880087008500840083008207240723071f0981006e006a00660052004308350040097a003f003e003d070a0709094d0038094b00360802094800330032002d002c06f90022001d001a00180013001206f406f3000e000d07e7094306ef059c07dd00080596000307d407d306c30969096706bb058a058905850584058206df057d06dd06dc0570056f056e0568056606da06d906d7055009370966) (by decide +kernel) (by decide +kernel)) (z262Ok.routeTo (v:=(q98xRight.drop 119)) (code:=0x061203790376037409eb060b096209e509e306cd09e109df06c909dd09dc07cd07cb07c90960095d0311030f030c030002f102ef02ea02e802e30293029107c5028c07c30251024e0241023d023b05fb023607c20233022d022907bf022407b80215021107b7020e020601f601f301f001d801d601d101ad07a707a607a5019507a4018b07a3018505e8079f05e7017f079b05e40172016f0793016c07920791078f078e078b015005e0014c07810780077f077e012b0129077a09a701200779077809a60777077605d2076e076d076b05d00111076500f700eb00e407590758075407520751074f00d5074e074c05c7074905c605c500bf074500ac00ab073f05bf073d073905bb073207310730072d072c0089072a0086072909570728007c05b605b4071d071a006b006700530044069605ae097b07140713097805a705a6097507040973070205a30949097209710947094600280023001e06f60019001407ec059f059e000f07e8068f07e1068a068906880009059707d707d50939000006e7096806bc058b06850586068405830683057e057c05780571068106db0569056705610680067f05510543053a) (by decide +kernel) (by decide +kernel))
def z287 : Cubes := (q107xInput.drop 445)
theorem z287Ok : Cover pMidSix .small 67 z287 :=
  (q107xDone.slice (offset:=445) (m:=67) (by decide +kernel)).apply (z262Ok.routeTo (v:=(q107xLeft.drop 445)) (code:=0x00a700a60737009f009e009d00920091007e072707250956007b007a084808460070006f083c00450830003c003b070f003a070d070b08170707070509740037080c080a080906ff06fd094a07fb0034003106fc07f707f6002a002900210020001f001c001b001707e607e507e206f007de07da07d806ec06c206c106ba06b906ac093806aa) (by decide +kernel) (by decide +kernel)) (z262Ok.routeTo (v:=(q107xRight.drop 445)) (code:=0x073b073a0738073607350734072f072e007f05b8072606970721072008490847071c071b083d07170693082307110710070e05aa070c05a907080706080f0703094c080b0692070006fe069107fc07fa0970069007f806fa002b07f507f406f806f707f305a107f0068e0944068d068c068b07db07d906ed07d206eb06e606e506e4068706e0) (by decide +kernel) (by decide +kernel))
def z288 : Cubes := (q108xInput.drop 0)
theorem z288Ok : Cover pMidSix .small 43 z288 :=
  (q108xDone.slice (offset:=0) (m:=43) (by decide +kernel)).apply (z262Ok.routeTo (v:=(q108xLeft.drop 0)) (code:=0x0672067006b406b306b206b006af06ae06ad07c107be07bc0225021f021e05f801f501f401d401d307a907a807a207a1017d017c079a091401590158014f014e077c077b08f1010f010e010000ff00ef00ee07560755) (by decide +kernel) (by decide +kernel)) (z262Ok.routeTo (v:=(q108xRight.drop 0)) (code:=0x06730671032c06cb06ca06c706c606c506c405fa022607bd07bb07ba07b905f907b407b307af07ae05ed019b05ea05e9079d079c05e6069c078d078c0785078405db05da08f20768076707640763075f075e05cb05ca) (by decide +kernel) (by decide +kernel))
def z289 : Cubes := (q118xInput.drop 111)
theorem z289Ok : Cover pMidSix .small 61 z289 :=
  (q118xDone.slice (offset:=111) (m:=61) (by decide +kernel)).apply (z262Ok.routeTo (v:=(q118xLeft.drop 111)) (code:=0x052b052a06770676066d0526052506650963093406cf042d063e063d060909320608092f095f095e0308030302f502f4062602f202eb02e602e102a5029c0625062406230263062202570254024f0227061801f70617061601f201ec01d705ec05e501730614061308f000770076083b00350599000406b70539) (by decide +kernel) (by decide +kernel)) (z262Ok.routeTo (v:=(q118xRight.drop 111)) (code:=0x067e052c067c067b067d067a0679066606a606a506a406a2064206410611042c061006a106a0069f063a0639063806370636063506340633063206310630062f062e062d062c062b062a06290628062706210620061f061e061d061c061b061a06190207069b061509070744074307420041059d000c06f10544) (by decide +kernel) (by decide +kernel))
def z290 : Cubes := z263.append 59 z264
theorem z290Ok : Cover pMidSix .small 315 z290 :=
  z263Ok.append z264Ok
def z291 : Cubes := z265.append 256 z266
theorem z291Ok : Cover pMidSix .small 512 z291 :=
  z265Ok.append z266Ok
def z292 : Cubes := z267.append 256 z268
theorem z292Ok : Cover pMidSix .small 512 z292 :=
  z267Ok.append z268Ok
def z293 : Cubes := z269.append 56 z270
theorem z293Ok : Cover pMidSix .small 304 z293 :=
  z269Ok.append z270Ok
def z294 : Cubes := z271.append 171 z272
theorem z294Ok : Cover pMidSix .small 379 z294 :=
  z271Ok.append z272Ok
def z295 : Cubes := z273.append 256 z274
theorem z295Ok : Cover pMidSix .small 512 z295 :=
  z273Ok.append z274Ok
def z296 : Cubes := z275.append 256 z276
theorem z296Ok : Cover pMidSix .small 505 z296 :=
  z275Ok.append z276Ok
def z297 : Cubes := z277.append 53 z278
theorem z297Ok : Cover pMidSix .small 92 z297 :=
  z277Ok.append z278Ok
def z298 : Cubes := z279.append 28 z280
theorem z298Ok : Cover pMidSix .small 30 z298 :=
  z279Ok.append z280Ok
def z299 : Cubes := z281.append 2 z282
theorem z299Ok : Cover pMidSix .small 4 z299 :=
  z281Ok.append z282Ok
def z300 : Cubes := z283.append 1 z284
theorem z300Ok : Cover pMidSix .small 423 z300 :=
  z283Ok.append z284Ok
def z301 : Cubes := z285.append 462 z286
theorem z301Ok : Cover pMidSix .small 677 z301 :=
  z285Ok.append z286Ok
def z302 : Cubes := z287.append 67 z288
theorem z302Ok : Cover pMidSix .small 110 z302 :=
  z287Ok.append z288Ok
def z303 : Cubes := z290.append 315 z291
theorem z303Ok : Cover pMidSix .small 827 z303 :=
  z290Ok.append z291Ok
def z304 : Cubes := z292.append 512 z293
theorem z304Ok : Cover pMidSix .small 816 z304 :=
  z292Ok.append z293Ok
def z305 : Cubes := z294.append 379 z295
theorem z305Ok : Cover pMidSix .small 891 z305 :=
  z294Ok.append z295Ok
def z306 : Cubes := z296.append 505 z297
theorem z306Ok : Cover pMidSix .small 597 z306 :=
  z296Ok.append z297Ok
def z307 : Cubes := z298.append 30 z299
theorem z307Ok : Cover pMidSix .small 34 z307 :=
  z298Ok.append z299Ok
def z308 : Cubes := z300.append 423 z301
theorem z308Ok : Cover pMidSix .small 1100 z308 :=
  z300Ok.append z301Ok
def z309 : Cubes := z302.append 110 z289
theorem z309Ok : Cover pMidSix .small 171 z309 :=
  z302Ok.append z289Ok
def z310 : Cubes := z303.append 827 z304
theorem z310Ok : Cover pMidSix .small 1643 z310 :=
  z303Ok.append z304Ok
def z311 : Cubes := z305.append 891 z306
theorem z311Ok : Cover pMidSix .small 1488 z311 :=
  z305Ok.append z306Ok
def z312 : Cubes := z307.append 34 z308
theorem z312Ok : Cover pMidSix .small 1134 z312 :=
  z307Ok.append z308Ok
def z313 : Cubes := z310.append 1643 z311
theorem z313Ok : Cover pMidSix .small 3131 z313 :=
  z310Ok.append z311Ok
def z314 : Cubes := z312.append 1134 z309
theorem z314Ok : Cover pMidSix .small 1305 z314 :=
  z312Ok.append z309Ok
def z315 : Cubes := z313.append 3131 z314
theorem z315Ok : Cover pMidSix .small 4436 z315 :=
  z313Ok.append z314Ok
def z316 : Cubes := (q20xInput.drop 56)
theorem z316Ok : Cover pMidSix .small 200 z316 :=
  (q20xDone.slice (a:=56) (m:=200) (by decide +kernel)).cover
def z317 : Cubes := q21xInput
theorem z317Ok : Cover pMidSix .small 256 z317 :=
  q21xDone.cover
def z318 : Cubes := q22xInput
theorem z318Ok : Cover pMidSix .small 256 z318 :=
  q22xDone.cover
def z319 : Cubes := q23xInput
theorem z319Ok : Cover pMidSix .small 256 z319 :=
  q23xDone.cover
def z320 : Cubes := (q24xInput.drop 0)
theorem z320Ok : Cover pMidSix .small 39 z320 :=
  (q24xDone.slice (a:=0) (m:=39) (by decide +kernel)).cover
def z321 : Cubes := (q41xInput.drop 171)
theorem z321Ok : Cover pMidSix .small 85 z321 :=
  (q41xDone.slice (a:=171) (m:=85) (by decide +kernel)).cover
def z322 : Cubes := q42xInput
theorem z322Ok : Cover pMidSix .small 256 z322 :=
  q42xDone.cover
def z323 : Cubes := q43xInput
theorem z323Ok : Cover pMidSix .small 256 z323 :=
  q43xDone.cover
def z324 : Cubes := (q44xInput.drop 0)
theorem z324Ok : Cover pMidSix .small 15 z324 :=
  (q44xDone.slice (a:=0) (m:=15) (by decide +kernel)).cover
def z325 : Cubes := (q63xInput.drop 249)
theorem z325Ok : Cover pMidSix .small 7 z325 :=
  (q63xDone.slice (a:=249) (m:=7) (by decide +kernel)).cover
def z326 : Cubes := q64xInput
theorem z326Ok : Cover pMidSix .small 256 z326 :=
  q64xDone.cover
def z327 : Cubes := q65xInput
theorem z327Ok : Cover pMidSix .small 256 z327 :=
  q65xDone.cover
def z328 : Cubes := (q66xInput.drop 0)
theorem z328Ok : Cover pMidSix .small 20 z328 :=
  (q66xDone.slice (a:=0) (m:=20) (by decide +kernel)).cover
def z329 : Cubes := (q67xInput.drop 243)
theorem z329Ok : Cover pMidSix .small 13 z329 :=
  (q67xDone.slice (a:=243) (m:=13) (by decide +kernel)).cover
def z330 : Cubes := (q68xInput.drop 0)
theorem z330Ok : Cover pMidSix .small 69 z330 :=
  (q68xDone.slice (a:=0) (m:=69) (by decide +kernel)).cover
def z331 : Cubes := (q71xInput.drop 149)
theorem z331Ok : Cover pMidSix .small 42 z331 :=
  (q71xDone.slice (a:=149) (m:=42) (by decide +kernel)).cover
def z332 : Cubes := (q74xInput.drop 195)
theorem z332Ok : Cover pMidSix .small 19 z332 :=
  (q74xDone.slice (a:=195) (m:=19) (by decide +kernel)).cover
def z333 : Cubes := (q76xInput.drop 2)
theorem z333Ok : Cover pMidSix .small 3 z333 :=
  (q76xDone.slice (a:=2) (m:=3) (by decide +kernel)).cover
def z334 : Cubes := (q77xInput.drop 9)
theorem z334Ok : Cover pMidSix .small 3 z334 :=
  (q77xDone.slice (a:=9) (m:=3) (by decide +kernel)).cover
def z335 : Cubes := (q80xInput.drop 2)
theorem z335Ok : Cover pMidSix .small 3 z335 :=
  (q80xDone.slice (a:=2) (m:=3) (by decide +kernel)).cover
def z336 : Cubes := (q86xInput.drop 462)
theorem z336Ok : Cover pMidSix .small 50 z336 :=
  (q86xDone.slice (offset:=462) (m:=50) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q86xLeft.drop 462)) (code:=0x05cd05cb05c905c505c305c10be305ba05b805b505b105af05ac05aa05a705a205a0059e059c0c5a059905970595059305910590058f058d0587058505830581057f057d0c5905780c5705770c2d0c2b0c290c2705750c250c620c220c200c1d0c180c14) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q86xRight.drop 462)) (code:=0x0c7b05cc05ca05c605c405c205c00c7305b905b605b205b00c6e05ab05a805a305a4059f059d0fd3059a05980596059405920c580c5c058e05880586058405820580057e0fd211170c5b0c5d0c2e0c2c0c2a0c2805760c260c240c230c210c1e0c190c15) (by decide +kernel) (by decide +kernel))
def z337 : Cubes := q87xInput
theorem z337Ok : Cover pMidSix .small 512 z337 :=
  q87xDone.apply (z315Ok.routeTo (v:=q87xLeft) (code:=0x04d604cf0aed0aeb04c704c50ad507150ac604c10ab604b504b204b00714071304a604a404a1049f049a0498049604940aa30a9e0a990a3f0a390a2f0a2d0a270a02048b048604840482047f047d09e40474046f0712046a0466046404620fb0044f044d044b0449044704450442043b09d009cb09c30433043109c009af0963095d0954095009460945094309410940042609370932092d092707110422041f0710041b041a041308fa0412070f070e040c040a04080406040303f803f203ef0fa303ee03e803e603e003dd03cb0f950f9403c503c303c103bf08df08db03bc08d108cf08c908c808bf08bd08b808a9089a087f0860085e085703b20842083203af03ae082003aa03a9039f039e0709070803930390038e03870707070607050f6f0f6e0704037f037d03790f6b037503740f68036f036a0361035e035d035b03590353034e034a033e033c033b0334032e032c032a03280324031d0319031507f607f407f0031207e707e4030f030b03080306114b07cc07a8079610a8114806ff078606fe06fb02f60f3202ec02e902e702e406fa02e202da06f902d102cb0f0702c30efc0efb02bd02b802b302ad02ab02a4029b02950293028b028702850283027e02790277027302710270026e026702650263025f025a0256025306e906e806e70c530eb80c391097024d10961142109502470746024406e5024206e406e30eb306e0023002260224021d02160212020901f301f001eb01e801e701e306ce01de01dc01da01d701d401d101ce01cc01ca01c801c606cd06cc01bb01b901b301ae01a801a401a201a0019d019a01950191018e018c017901750174017106c2016f016406b6015b06b506b4015601540152015106b3014e014c014401420141013d06b206b10137013501330131012706b0012406af06ae011e011c011a0118011601120108010610690e0500fa06a6105e10fb00f200f000ee00ec00e600e000d400d200cf069c104d0c0d0db70c0c0c0b104b104900c500c100be069100ba00b000ab00a5068900a1009b0099009700950091008b008900830081007f007d007b007800740070006d0c090c080c07101e101b10e300600673067110dc0cf40cf2005b066c066a0c050051004f004b0046004400420040003b0039003700350660065d10d7100b10d6002d002a0657065510cd06530652100310c4100110c3002610c00fff0bfe0bfd0bf9064c064a002310bf10be0021001f001d064410bd10ba0016001210b8000e06400ff8000b000800060ff4063d00040bf3063706320631062e0629062410b10c990c980fec0fea10af0fe70fe60c460c370c41061c061406120610060e060a0bea0c350c3e0c330c860c320c3105fe05fb05f405f105ef05ed05eb05e905e40be60fdb05df05dd05da0fd805d705d50be505d2) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=q87xRight) (code:=0x04d704d004cd0aec04c804c60ad60acd0ac704c204ba04b604b304b104af04ab04a704a504a204a0049b0499049704950aa404930a9a0a400a3a0a300a2e0a280a03048c0487048509ee0480047e047a04750470046e046b0467046504630fb10450044e044c044a044804460443043c09d109cc043504340432042f0a4d0fac0a240a1f095109470a1c09440942048e042709380933042509fd0461045e045d0904045b045a041408fb08f908f40411040d040b0409043f040403f903f303f0043a043903e903e703e103de03cc0f9603ca03c603c403c203c009bd08dc042e08d208d008ca03bb08c008be03ba08aa089b0f900861085f03b403b3084308330831082a0821081b03cd03a00f850815039903940391038f03880385038403830f700382080b0380037e037a07fc03760f6a0f690370036b0362035f03bd035c035a0354034f034b033f033d0f4b0335032f032d032b03290325031e031a031607f707f50314031307e803110310030c0309030703040f3c07a9079702fd02fc078d0f3a02f806fc0f340f3302ed02ea02e802e502e30f2402db02d902d202cc0f0802c402c102c002be0ef702b402ae02ac02a5029c02960294028c028802860284027f0775027802740272076d026f0268026602640260025b02570254114411431114109c109b0c521098024e0eb50c110c4f03000747024506e602d80f1b02d70f1902360ec402270225021e02170213020a01f401f101ec026d026c01e401e201df01dd01db01d801d501d201cf01cd01cb01c901c701c501c401bc01ba01b401af01a901a501a301a1019e019b01960192018f018d01ea017601e901720e310e30016501b801b701b6015801b50155015301b20150014f014d01ad014301ac013e013c0139013801360134013201280126012501230120011f011d011b0119011701130109010710750e0600fb11231122105d00f300f100ef018800e700e100d500d300d0069d104e112100cc0db600cb10f4104a00c600c200bf069200bb00b100ac00a600a300a2009c009a009800960092008c008a008400820080007e007c007900750071006e06830d43006c101f101c0062006110e0067210dd111d0cf3005c066d066b066900520050004c0047004500430041003c003a003800360661065e10d9100c10130054002b10d006561008100410c610c5111b10020028002710c1100006680651064f064d064b003210d8101100310020001e06450ffd0ffc001700130ffa000f06410ff9000c000900070ff510b700050639063806330c9e062f062a0fed10b20002000111190feb0fe90fe80c8f0c470c450c42061d061506130611060f060b06070c400c3f0c340c3d0c3c0c3b0608060105f505f205f005ee05ec05ea05e505e10fdc05e005de0c7d0fd905d805d605d405d3) (by decide +kernel) (by decide +kernel))
def z338 : Cubes := (q88xInput.drop 0)
theorem z338Ok : Cover pMidSix .small 57 z338 :=
  (q88xDone.slice (offset:=0) (m:=57) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q88xLeft.drop 0)) (code:=0x0570056e05650560055e055c05561150111505530550054d054b0548054605440540053d053b05340533052f052d052b114c0bc70bbb0ba40520051a05190516051505120511050f050b0509050805050503050004fe04f804f504f304ef04ec04ea04e70b450b310b210b020af904e004da) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q88xRight.drop 0)) (code:=0x0571056f05660561055f055d05571151111605540551054e054c0549054705450541053e053c05350fc90530052e052c114f0fce0bbc05210fc8051b052905170528052705260510050c0525052405060504050104ff04f904f604f404f004ed04eb04e80b460b3204e504e30afa04e104db) (by decide +kernel) (by decide +kernel))
def z339 : Cubes := (q98xInput.drop 334)
theorem z339Ok : Cover pMidSix .small 178 z339 :=
  (q98xDone.slice (offset:=334) (m:=178) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q98xLeft.drop 334)) (code:=0x01480145010e110101050e070101010000fe00fc10ff10fd00f800f706a70def0de70de510f900e300e210f700d900d606a20dba0db900cd10f50db81120104810460da600c810f210f00d820d8110ee00b600b510ec00b300b2068e102f0d5700a700a0009d008806810d3110ea006a006910e810e610e400640063066f10de0cfc005e005d005a10da0058005700560ceb0cdf0cde06630662065f0cd1100d10d5002e10d310d110ce002910ca10c910c70cb10caf00240bfb0650064e06480ffe0cad001b001810bb10b9001400100ca9063e0ca20ff20ca10c4d063b063a0ff0063606340630062b062706250c9c06220c9a0c970c4c0c4b0c950c940c9310ae10ac0c8d0c440c430c8c061b06190c890616060d0fe40c8706060604060205ff0fe205fc05f905f605e605e305e205db0c7e05d005ce05c805c705be05bc0c760c740c720bdf05a5058b0589057b0c6b05790c690c670c6505730c630c600c1f0c1a) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q98xRight.drop 334)) (code:=0x01490146010f11020e0806ac10650e0000ff00fd110010fe0df40df306a810fc0de80de610fa10560dd410f800da00d70dbf06a0069f069e10f6069b069a111f10470da70da510f310f1069000bd10ef103a0d7010ed0d651034068f068b068a00a806880687068606820d3210eb10260d2310e910e710e50d0f101d067010df10160cf7111e10db0ced005910150cec111c066606650c040c030c010cd2100e0cc1002f10d410d210cf10cc10cb100610c810c20cb00cae0bfc0bfa0bf8064906470022001c001910bc0643001500110642063f10b610b510b40c9f063c0bf40bf10fef06350bf0062c062806260c9d06230c9b10b000000c9606210620061f061e10ad0c8e111810aa0bef0c8a061a061806170bec0beb06090fe30605060306000be805fd05fa05f70c820c800c7f05dc0fda05d105cf0c790c7805bf0be205bb0c7505b40be005a6058c058a057c0c6c057a0c6a0c680c6605740c640c610c5f0c1b) (by decide +kernel) (by decide +kernel))
def z340 : Cubes := (q99xInput.drop 0)
theorem z340Ok : Cover pMidSix .small 135 z340 :=
  (q99xDone.slice (offset:=0) (m:=135) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q99xLeft.drop 0)) (code:=0x0bce0bc80b960b940b6b0b610b370af50a8f0a800a7d0a620a450a220a1d096c0fae0968095e094e094c093d09340930092e092a092108e80fa203eb03e403e208e008dd08d308cb08c208bb08b908980863085a0858084a084808450823070b0f5f0f5d03680f5a0f580f56036703660357035503420f490f48033a0f45033803370326031b07f207ee07ec07e007de07dc07da11490c5607010f110f1002ce0f0d02c802bc02bb02b602b002af029d029106ed0ec20ec0027d11450eb90c541112025111401110110e06da023302320e9a0e98022a02280220021f021b01f701f601be01aa01a701a601980197110c110a1108018906cb0e3d112a1105017d017c11030e270e260e1d0e1c014a) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q99xRight.drop 0)) (code:=0x0fcd0bc90fb90b950b6c0b620b380af60a9004920a7e0a630a460a230a1e096d09690fad095f094f094d093e09350931092f092b0922040508e70fa103e503e308e108de08d408cc08c308bc08ba08990864085b0859084b084908460824070c0f600f5e0f5c0f5b0f590f570f550f540358035603430f4a07020f470f4603390f440327031c07f307ef07ed07e107df07dd07db114a0f3d0f3b0f1206f70f0f0f0e06f50ef90ef806f302b10eea029e029206ee0ec30ec10ebc06ea0eba0c551113025211411111110f06db11380e9c06d80e990e86022902210e7f021c112e0e5901bf01ab10840e56107d0e52112c110b1109018a0c0e06c5017e110611270e3b110406bc06bb06b90160014b) (by decide +kernel) (by decide +kernel))
def z341 : Cubes := (q108xInput.drop 43)
theorem z341Ok : Cover pMidSix .small 469 z341 :=
  (q108xDone.slice (offset:=43) (m:=469) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q108xLeft.drop 43)) (code:=0x109902500eb6024b0c380eb40eb102400eaf023b0239023802370eab0eaa109310920ea8113f0ea50ea40ea3023502340ea00e9f113c113b10900e9d1139108d113702310e960e94022f022d0e920e910e8f0e8e0e8c0e8a022b0e870e840e8302220e8002190218021402110e7c020f0e790e78020d020c020802060e75108b0e73108a0e72113310870e710e6f0e6e0e6d020402030201020001ff0e680e6601fe0e6301fc0e6101f9113111300e5e01f80e5b0e5a112d01f501f201ee01ed1082019f1080107e019c0199110d107b0e510e4f01930e4d01900e4b1076018b110710740e48018601850e470e450e44018401820e4201800e400e3f0e3e107311280e3c0e3a017b0e38017a0e350e330177017301700e2f1070016e106f0e2d0e2c0e2b0e2a0e28016d016b0e23016a016901670e1f0166016201610e1b0e190e180e170e15015f015d0e12015c0159013f013a012f012d012b0129012101140110010c010a0e100e0e106c0e0c0e0a106a106701040e020e01010211240dff0dfd0dfc106310620df90df700f90df5106000f600f50dee0dec0deb0de9105b00f40de20de100ed0ddf00eb00e90ddc0ddb0dd9105700e800e500e40dd30dd210540dd010530dcd10520dca0dc8105100df0dc500de00dc00db0dc200d800d10dbe0dbd0dbb0db40db20db00dae00ca104c00c90da90da810450da40da20da10d9f0d9d0d9c0d9b0d990d980d9710410d9510400d930d91103f0d8f103e00c70d8b00c400c300c00d860d840d830d7f0d7d0d7b00bc0d7900b90d7600b80d740d7200b700b40d6e0d6c0d6a10370d68103610350d630d6200af00ae0d5f00ad0d5d0d5c0d5b0d590d580d560d540d520d500d4e00aa0d4c0d4b00a900a4009e0093008f008d00860085007a0077007600730072006f067f0d420d41102a0d400d3f0d3e0d3c0d3b0d390d370d3510280d340d330d2f0d2d0d2b0d290d270d25006b0d220d200d1e0d1d102410230d190d171022006800671021006600650d100d0e0d0c0d0b005f0d0910e210e110190d070d050d040d020d000cff0cfd0cfa0cf80cf50cf00cee00550053004e004d004900480ce6003f003e003d0ce10ce000340cdb00331010065c0cd8100f0cd60cd50cd30cd00cce0ccc0cca0cc80cc60cc40cc20cbf002c100a0cbb0cba10070cb710050cb50cb40cb20cac001a0ffb000d0ca60ff60ca4000a0ff30ca010b30ff1111a00030c4a0c490c4810ab0c8b0c88060c10a905f80c8505f305e80fde05e70c8105d90c7a0fd605bd0fd505b705b305ae05ad05a90c1c) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q108xRight.drop 43)) (code:=0x0c500eb7024f024c0c4e02410eb20eb0023c0eae023a0ead0eac06e106df10940ea906de0ea70ea6113e10910ea20ea106dd06dc113d0e9e113a108f06d9108e108c0e9b0e970e950e93022e022c06d70e9006d60e8d0e8b0e890e880e8502230e820e81021a0e7e02150e7d11360e7b0e7a1135020e0e770e76020706d50e7406d41134108906d3108806d20e7006d1020506d00e6c02020e6b0e6a0e690e670e650e640e6201fa06cf11320e600e5f0e5d0e5c112f108610850e5801ef0e5710830e551081107f0e540e530c10107c107a0e500e4e10790e4c107810770e4a0c0f0e4906ca018706c906c80e4606c70e43018301810e4106c6017f112b112906c41072107111260e390e370e360e3401780e3206c306c10e2e06c0112506bf106e06be06bd0e290e25016c0e240e220e2101680e200e1e016306ba06b80e1a106d06b70e160e14015e0e130e11015a0140013b0130012e012c012a012201150111010d010b06ad0e0f0e0d106b0e0b0e0910680e040e031066010306ab06aa0dfe10640dfb06a90dfa0df810610df60df20df10df0105f0ded06a50dea105c0de40de3105a0de010590dde00ea0ddd10580dda0dd80dd70dd60dd506a4105506a30dd10dcf0dce0dcc0dcb0dc90dc70dc610500dc400dd0dc3104f0dc10dc006a100ce0dbc0db50db30db10daf0dad0dac0dab0daa06990c0a06980da306970da00d9e069610440d9a104310420d96069506940d940d920d9006930d8e0d8d0d8c0d8a0d890d880d870d85103d0d800d7e0d7c0d7a103c0d780d77103b0d750d730d710d6f10390d6d0d6b10380d690d670d660d6410330d610d6010320d5e068d068c10310d5a1030102e0d550d530d510d4f102d0d4d102c0d4a0d49009f00940090008e008706850d480d470d4606840d450d440680067e067d102b067c067b067a0d3d10290d3a0d380d360679067810270d300d2e0d2c0d2a0d280d260d2406770d210d1f10250d1c0d1b0d1a0d180d160d150d140d130d120d1110200c060d0d101a0d0a0676067506740d0810180d06066e0d030d0110170cfe0cfb0cf90cf60cf10cef101406670cea0ce9004a0ce80ce70ce50ce40ce30ce210120cdd0cdc0cda0c020cd9065b065a0cd706590cd40c000ccf0ccd0ccb0cc90cc70cc50cc30cc00cbe0cbd0cbc10090cb90cb80cb606540bff0cb306460cab0caa0ca80ca70ff70ca50ca30bf70bf60bf50bf2062d0fee0c920c910c900c360bee0bed0fe50be90fe10fe00c840fdf0be70c830fdd0c7c0fd70be40c770be10fd40c710c700c6f0c6d0c5e) (by decide +kernel) (by decide +kernel))
def z342 : Cubes := (q109xInput.drop 0)
theorem z342Ok : Cover pMidSix .small 297 z342 :=
  (q109xDone.slice (offset:=0) (m:=297) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q109xLeft.drop 0)) (code:=0x056b056911531152055a05580bda0bd8114e114d05430bcd053f0bc60bb80bb205220ba80b930514050704fd04fc04e90b690b670b650b630b5f0b4d0b4b0b490b470b410b3f0b2c0b2a0b280b2604e20aff0afd0afb04de04dc04d80fb404d304d10af304ce0af00aee0adc0ada04c40ad70ad10acf0ac40abe0abc04bd04bc0aa10a9f0a960a940fb30a910a8d0a8b0a890a870a850a830a810a3d0a3b0a330a310a2b0a290a250a200a150a130a100a0e0a0c0a0a048d0a060a040a0009fe09fb048a0488047109d704570453045104440440043d043709cd09c609c4043009be09ba09b209a609a4097e097c095b09550952094a09480925091a091808f708f50fab0fa904070fa60fa5040003ff03fd03fa03f603f40f9f0f9e03db0f9d03d90f9a03d703d503d303d203cf0f9803c803c708d508cd0888086b0f8e03a70f8b0f8a03a40f8703a203a10f840f820f81039a0f7e0f7c0f7b0f770f7503980395038d038c03890f7103730f650371036d036c0f620f61036403510f52034c03490f4f03480f4d03450344034003360f410332033003220320031f03170f390f380f360f3502f50f2f02f302f20f2d0f2b0f2902f00f2602ee0f220f2102e002de0f1d02dc02d602d502d00f170f150f1302cd0f0a02c90f090f050f0402c60f010f000efe0efd02bf02b90ef50ef40ef30ef10eef02b50eec02b20ee80ee602aa0ee302a802a702a20ee002a110a710a60ede0edd0edb0ed902a0029f029a0ed4029802970ed10ed00ece0ecc02900ec9028e028d0ec502890ebe02820280027a10a30ebb06ec06eb10a00c3a109d109a) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q109xRight.drop 0)) (code:=0x056c056a05680567055b05590fd00fcf0552054f0fcc0fcb0fca0fc70fc10fbe0baa0ba90fb80fb70fb60b7c0b7b0b6f0b6a0b680b660b640b600b4e0b4c0b4a0b480b420b400b2d0b2b0b290b270b010b000afe0afc04df04dd04d904d504d404d20af40af20af10aef0add0adb0ad90ad80ad20ad00ac50abf0abd0abb0aba0aa20aa00a970a950a930a920a8e0a8c0a8a0a880a860a840a820a3e0a3c0a340a320a2c0a2a0a260a210a160a140a110a0f0a0d0a0b0a080a070a050a0109ff09fc0fb20489047209d80458045404520faf0441043e09cf09ce09c709c509c109bf09bb09b309a709a5097f097d095c09560953094b09490926091b091908f808f6070d0faa0fa80fa7040204010fa403fe03fb03f703f50fa003df03dc03da0f9c0f9b03d803d603d40f9903d008e403c90f9308d608ce0f910f8f03a80f8d0f8c03a60f890f8803a30f86039d0f83039b0f800f7f0f7d070a0f780f760f7403960f730f72038a080d0f670f660f64036e0f63036907030f5303520350034d0f510f500f4e034703460f4c03410f430f4203330331032303210f40031802f906fd0f3702f70f310f3002f40f2e02f10f2c0f2a0f280f270f250f2302e10f200f1f0f1e0f1c0f1a0f1806f802cf0f160f140f0c0f0b02ca06f60f0602c70f030f0202c50eff02c20efa02ba0ef606f402b70ef20ef00eee0eed0eeb0ee90ee70ee50ee402a90ee202a30ee106f206f10edf10a506f00edc0eda0ed80ed70ed60ed502990ed30ed206ef0ecf0ecd0ecb0eca0ec80ec70ec6028a0ebf0ebd0281027b10a410a21147114610a1109f109e0c51) (by decide +kernel) (by decide +kernel))
def z343 : Cubes := (q118xInput.drop 172)
theorem z343Ok : Cover pMidSix .small 340 z343 :=
  (q118xDone.slice (offset:=172) (m:=340) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q118xLeft.drop 172)) (code:=0x09db09da046d046c09d90469046809d60460045f045c045904560455043809d509d409d309d209ca09c9043609c809c209bc09b909b10980093f0936092c092409230920091f091e091d091c042404230917091609150914091309120421042009110910090f090e090d090c090b090a09090908041e0907090609050903090209010900041d041c041908ff08fe041808fd04170416041508fc08f308f208f108f008ef08ee08ed08ec08eb0410040f08ea040e08e903fc03f103ed03ec03ea08e603d103ce08e50f9708e308e203be08da08d908d808d708c708c608c508c408c10862085d085c0856085508540853084f084e084d084c0844084103b00830082f082e082d082c082b0829082808270826082503ad03ac0822081f081e081d03ab081c081a0819081803a5039c081708160f7a081408130f790397081203920811038b03860810080f080e080c0f6d080a080908080807038108060805037c037b0804080308020801080007ff07fe0f6c07fd03780377037207fb03650363036007fa07f907f807f107eb07ea07e907e607e507e307e2030e030d07d907d8030a07d703050f3f0f3e07a707a607a50700078c078b078a078907880787078502fb02fa07840783078207810780077f077e077d077c077b077a02ef02eb02e6077902df077802dd02d402d3077702a60776028f027c0774077307720276027507710770076f076e076c076b026b076a026a0269076907680767076602620261025e0765025d025c0259076407630258076207610255073207310730023f023e072f023d06e2072e072d072c0210020b072b072a072901fd01fb072807270726072501e601e50724072301e1072201e0072101d90720071f01d6071e01d301d0071d071c01c301c201c101c0071b01bd071a01b101b0019407160157014706580025059b0c170c16) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q118xRight.drop 172)) (code:=0x0a540a530a520a510a500a4f0a4e0a4c0a4b0a4a0a490a4804900a47048f0a440a430a420a410a380a370a360a350a190a180a1709b809b709b609b509b4092909b009ae09ad09ac09ab09aa09a909a809a309a209a109a0099f099e099d099c099b099a0999099809970996099509940993099209910990098f098e098d098c098b098a09890988042d0987098609850984042c098309820981097b097a0979097809770976097509740973097209710970096f096e096b042b096a042a096709660429096509640962096109600428095a095909580957093c093b093a0939092808b708b608b508b408b308b208b108b008af08ae08ad08ac08ab03b908a808a708a608a508a408a308a208a108a0089f089e089d089c083b08970896089508940893089208910890088f088e088d088c088b088a0f9208890887088608850884088303b8088208810880087e087d087c087b087a087908780877087603b7087508740873087208710870086f086e086d086c03b6086a08690868086703b508660865083a08390838083708360852085108500835083403b108470840083f083e083d083c0c130c1207d607d507d407d307d207d107d007cf07ce07cd07cb07ca07c907c807c707c607c507c407c307c207c107c007bf07be07bd07bc07bb07ba07b907b807b707b6030307b5030207b407b3030107b207b107b007af07ae07ad07ac07ab07aa0790078f07a407a302ff07a207a107a0079f079e079d079c079b079a0799079802fe078e079507940793079207910760075f075e075d075c075b075a0759075807570756024a02490755075407530752024807510750074f074e074d0246074c074b074a07490748074507440743074207410740073f073e073d073c073b073a073907380737073607350243073407330719071807170664003005a10c300c2f) (by decide +kernel) (by decide +kernel))
def z344 : Cubes := (q119xInput.drop 0)
theorem z344Ok : Cover pMidSix .small 180 z344 :=
  (q119xDone.slice (offset:=0) (m:=180) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q119xLeft.drop 0)) (code:=0x056d0564056305620bcf054a05420bcc053a053905380537053605320531052a0b980b970b92051f0b910b900b8f0b8e0b8d051e051d0b8c0b8b0b8a051c0b8905180b8805130b870b860b85050e050d050a0b8405020b830b820b810b800b7f0b7e0b7d0b7a0b7904fb0b780b770b760b750b7404fa0b730b720b7104f704f204f10b7004ee0af80af70aea0ae90ae804cc0ae70ae60ae50ae40ae304cb0ae204ca04c90ae10ae00adf0ade0ad40ad30ace0acc0acb0aca0ac90ac80ac30ac20ac104c304c00ac004bf04be0ab90ab80ab704bb0ab50ab40ab304b904b804b704b40ab20ab10ab00aaf04ae04ad04ac0aae0aad0aac0aab04aa0aaa04a904a80aa90aa80aa70aa604a3049e049d049c0aa50a980a7f0a640a120a0909fa09f909f809f709f609f509f409f309f209f1048309f009ef09ed09ec09eb09ea048109e9047c047b09e809e709e609e509e30479047809e209e109e009df0477047609de047309dd09dc) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q119xRight.drop 0)) (code:=0x0bde0bdd05720bdc0fd10bdb0bd90bd70bd605550bd50bd40bd30bd20bd10bd00bcb0bca0bc50bc40bc30fc60fc50bc20bc10bc00bbf0fc40bbe0fc30bbd0bba0bb90fc20bb70bb60fc00fbf0bb50bb40bb30bb105230bb00baf0bae0bad0bac0fbd0bab0fbc0ba70ba60ba50ba30ba20ba10fbb0ba00fba0b9f0b9e0b9d0b9c0b9b0b9a0b990b6e0b6d0b5e0b5d0b5c0b5b0b5a0b590b580b570b560b550b540b530b520b510b500b4f0fb50b440b430b3e0b3d0b3c0b3b0b3a0b390b360b350b340b330b300b2f04e60b2e0b250b240b230b220b200b1f0b1e0b1d0b1c0b1b0b1a0b190b180b170b160b150b140b130b120b110b100b0f0b0e0b0d0b0c0b0b0b0a0b090b080b070b0604e40b050b040b030a9d0a9c0a9b0a1b0a1a0a7c0a7b0a7a0a790a780a770a760a750a740a730a720a710a700a6f0a6e0a6d0a6c0a6b0a6a04910a690a680a670a660a650a610a600a5f0a5e0a5d0a5c0a5b0a5a0a590a580a570a560a55) (by decide +kernel) (by decide +kernel))
def z345 : Cubes := z316.append 200 z317
theorem z345Ok : Cover pMidSix .small 456 z345 :=
  z316Ok.append z317Ok
def z346 : Cubes := z318.append 256 z319
theorem z346Ok : Cover pMidSix .small 512 z346 :=
  z318Ok.append z319Ok
def z347 : Cubes := z320.append 39 z321
theorem z347Ok : Cover pMidSix .small 124 z347 :=
  z320Ok.append z321Ok
def z348 : Cubes := z322.append 256 z323
theorem z348Ok : Cover pMidSix .small 512 z348 :=
  z322Ok.append z323Ok
def z349 : Cubes := z324.append 15 z325
theorem z349Ok : Cover pMidSix .small 22 z349 :=
  z324Ok.append z325Ok
def z350 : Cubes := z326.append 256 z327
theorem z350Ok : Cover pMidSix .small 512 z350 :=
  z326Ok.append z327Ok
def z351 : Cubes := z328.append 20 z329
theorem z351Ok : Cover pMidSix .small 33 z351 :=
  z328Ok.append z329Ok
def z352 : Cubes := z330.append 69 z331
theorem z352Ok : Cover pMidSix .small 111 z352 :=
  z330Ok.append z331Ok
def z353 : Cubes := z332.append 19 z333
theorem z353Ok : Cover pMidSix .small 22 z353 :=
  z332Ok.append z333Ok
def z354 : Cubes := z334.append 3 z335
theorem z354Ok : Cover pMidSix .small 6 z354 :=
  z334Ok.append z335Ok
def z355 : Cubes := z336.append 50 z337
theorem z355Ok : Cover pMidSix .small 562 z355 :=
  z336Ok.append z337Ok
def z356 : Cubes := z338.append 57 z339
theorem z356Ok : Cover pMidSix .small 235 z356 :=
  z338Ok.append z339Ok
def z357 : Cubes := z340.append 135 z341
theorem z357Ok : Cover pMidSix .small 604 z357 :=
  z340Ok.append z341Ok
def z358 : Cubes := z342.append 297 z343
theorem z358Ok : Cover pMidSix .small 637 z358 :=
  z342Ok.append z343Ok
def z359 : Cubes := z345.append 456 z346
theorem z359Ok : Cover pMidSix .small 968 z359 :=
  z345Ok.append z346Ok
def z360 : Cubes := z347.append 124 z348
theorem z360Ok : Cover pMidSix .small 636 z360 :=
  z347Ok.append z348Ok
def z361 : Cubes := z349.append 22 z350
theorem z361Ok : Cover pMidSix .small 534 z361 :=
  z349Ok.append z350Ok
def z362 : Cubes := z351.append 33 z352
theorem z362Ok : Cover pMidSix .small 144 z362 :=
  z351Ok.append z352Ok
def z363 : Cubes := z353.append 22 z354
theorem z363Ok : Cover pMidSix .small 28 z363 :=
  z353Ok.append z354Ok
def z364 : Cubes := z355.append 562 z356
theorem z364Ok : Cover pMidSix .small 797 z364 :=
  z355Ok.append z356Ok
def z365 : Cubes := z357.append 604 z358
theorem z365Ok : Cover pMidSix .small 1241 z365 :=
  z357Ok.append z358Ok
def z366 : Cubes := z359.append 968 z360
theorem z366Ok : Cover pMidSix .small 1604 z366 :=
  z359Ok.append z360Ok
def z367 : Cubes := z361.append 534 z362
theorem z367Ok : Cover pMidSix .small 678 z367 :=
  z361Ok.append z362Ok
def z368 : Cubes := z363.append 28 z364
theorem z368Ok : Cover pMidSix .small 825 z368 :=
  z363Ok.append z364Ok
def z369 : Cubes := z365.append 1241 z344
theorem z369Ok : Cover pMidSix .small 1421 z369 :=
  z365Ok.append z344Ok
def z370 : Cubes := z366.append 1604 z367
theorem z370Ok : Cover pMidSix .small 2282 z370 :=
  z366Ok.append z367Ok
def z371 : Cubes := z368.append 825 z369
theorem z371Ok : Cover pMidSix .small 2246 z371 :=
  z368Ok.append z369Ok
def z372 : Cubes := z370.append 2282 z371
theorem z372Ok : Cover pMidSix .small 4528 z372 :=
  z370Ok.append z371Ok
def z373 : Cubes := (q24xInput.drop 39)
theorem z373Ok : Cover pMidSix .small 217 z373 :=
  (q24xDone.slice (a:=39) (m:=217) (by decide +kernel)).cover
def z374 : Cubes := q25xInput
theorem z374Ok : Cover pMidSix .small 256 z374 :=
  q25xDone.cover
def z375 : Cubes := q26xInput
theorem z375Ok : Cover pMidSix .small 256 z375 :=
  q26xDone.cover
def z376 : Cubes := (q27xInput.drop 0)
theorem z376Ok : Cover pMidSix .small 41 z376 :=
  (q27xDone.slice (a:=0) (m:=41) (by decide +kernel)).cover
def z377 : Cubes := (q44xInput.drop 15)
theorem z377Ok : Cover pMidSix .small 241 z377 :=
  (q44xDone.slice (a:=15) (m:=241) (by decide +kernel)).cover
def z378 : Cubes := q45xInput
theorem z378Ok : Cover pMidSix .small 256 z378 :=
  q45xDone.cover
def z379 : Cubes := q46xInput
theorem z379Ok : Cover pMidSix .small 256 z379 :=
  q46xDone.cover
def z380 : Cubes := (q47xInput.drop 0)
theorem z380Ok : Cover pMidSix .small 238 z380 :=
  (q47xDone.slice (a:=0) (m:=238) (by decide +kernel)).cover
def z381 : Cubes := (q66xInput.drop 20)
theorem z381Ok : Cover pMidSix .small 113 z381 :=
  (q66xDone.slice (a:=20) (m:=113) (by decide +kernel)).cover
def z382 : Cubes := (q68xInput.drop 69)
theorem z382Ok : Cover pMidSix .small 93 z382 :=
  (q68xDone.slice (a:=69) (m:=93) (by decide +kernel)).cover
def z383 : Cubes := (q71xInput.drop 191)
theorem z383Ok : Cover pMidSix .small 51 z383 :=
  (q71xDone.slice (a:=191) (m:=51) (by decide +kernel)).cover
def z384 : Cubes := (q74xInput.drop 214)
theorem z384Ok : Cover pMidSix .small 28 z384 :=
  (q74xDone.slice (a:=214) (m:=28) (by decide +kernel)).cover
def z385 : Cubes := (q76xInput.drop 5)
theorem z385Ok : Cover pMidSix .small 8 z385 :=
  (q76xDone.slice (a:=5) (m:=8) (by decide +kernel)).cover
def z386 : Cubes := (q77xInput.drop 12)
theorem z386Ok : Cover pMidSix .small 2 z386 :=
  (q77xDone.slice (a:=12) (m:=2) (by decide +kernel)).cover
def z387 : Cubes := (q79xInput.drop 1)
theorem z387Ok : Cover pMidSix .small 3 z387 :=
  (q79xDone.slice (a:=1) (m:=3) (by decide +kernel)).cover
def z388 : Cubes := (q80xInput.drop 5)
theorem z388Ok : Cover pMidSix .small 3 z388 :=
  (q80xDone.slice (a:=5) (m:=3) (by decide +kernel)).cover
def z389 : Cubes := (q88xInput.drop 57)
theorem z389Ok : Cover pMidSix .small 455 z389 :=
  (q88xDone.slice (offset:=57) (m:=455) (by decide +kernel)).apply (z372Ok.routeTo (v:=(q88xLeft.drop 57)) (code:=0x060806070eb90eb70eb40c530a5f0ea80ea60ea410040e970e950a5b0c5101bd0e930e910e8f0e8e0e8c0e8b0a5901ba01b801b50a5701ad01aa060006a80ffe0ffc0ffa0ff805ff0ff601a801a601a0019e069c069a0698019a0696069401980ff40ff20a4f01930a4d018f0fec0a4c0fea0fe8018a018805fd05fc017c0e810c4908e80e7e017a017608e70c470c460e7a08e6068006770a3c08b805f605f505f30e790e780e770fdd05f10fda05f00fd80e740e7205ef0e710a350e700e6f0e6d05ee0e6c0e6b0e6a0c440e6305ec0c410c400e5c0e5b0e5a0e5905ea0fd605e90e550e530e510c3f0c3e0a3301690a3201680e4f0e4d0c3c0c3b0e4b0e4a01660e490fd50164015d05e80fd205e20e3705e10e350e330e310e2f0e2d0e2a0e28015601540151014d0149014701440142065d0a270a260141013f0fc30fc20fc00fbe0fbb013601340a1f01310130012805e00a1a0fb50fb301210fb10a16011d011c0a100a0f0c320e10011108b705db05d90e0c05d605d405d00e0a05cf0e07010405cb05c700ff05c400fa00f500ef05c200ee05c100e900e700e205c000dd00db0c220c2100d605bf09f405be00d105bd09eb00cf00c700c500c000be09e300b805bc00b50c1a00a609d70d9300a009d6009a009805af05ab05a508ae09d109cf09ce05a20c02059e0d5c008a09c50598007d007a05930592006f00670065058f09b6005f005d09b400580055058b0589058705840582058009b109b009af057705750d10004a0be0004809a50cfa056c05690567055f055e003d055c003a0038099b003505560030002a00280bd705540552054d08a10995054605440541053f053e053b0bd40bd30bcb0bc7053505320bc5052b0bc40524051e051a051605140511050d0507001d001b050605030018000904fd04fb0bb7096a0bb504f804f604f004ee0bb4089904e404e204de04dc096904d704d504c404c204bd04bb04ba04b7000509620ba80ba70ba608f4000104b409590b9e08ee08ec04ae04aa04a804a704a304a10cbf049b048d089204890486048108e408e108de08dd08dc094b08d9088d04780cb90947046f046d088909450944094304660cb4093b045b0459045709390b87044c0448043c043704320430042e042c042a04290427087504230421041604140412040e040c040a0409040704050403040103fe03fc0926090203f503f4090303f2087208710b7a0b78090108d408d308d2086f086e0b74090008c708c508c308c10906) (by decide +kernel) (by decide +kernel)) (z372Ok.routeTo (v:=(q88xRight.drop 57)) (code:=0x0ebb0c580eba0eb80eb50c5401c80ea90ea70ea501c60e980e9601c001bf01be0e940e920e9010020e8d0a5a01bc01bb01b901b601b406bc06b006a910000fff0ffd0ffb0ff906a50ff701a901a701a1019f069d069b0699019b0697069501990ff50ff301950194019101900fed018e0feb0fe9018b018905fe0c4c017d0e820e8008fa0e7f017b017705f90a3f08ba08f608b906c60a7a06c405f80a6a060e060d0ec40ec3100710060fdc0fdb0fd90e760e750e7310030ea20ea00e9f0e9e0e6e0e9d0e9c0e9b0e9a0e650e640c500c4f0c4e0e8a0e890e880a560fd70e580e570e560e540e520c4d100101b301b201b101b00e500e4e0c3d0a310e4c0a3001670e8701af01ae015e0fd30e410e390e380fd10e360e340e320e300e2e0e2b0e29019d01550693014e014a0148014501430fe60fc80183018201400fe10a490fc10fbf0fbc01370135013301320a1e01290a1b0fba0c380fb401220fb20120011e0174017301140e170e11011205dc0c2e05da0e0d05d705d50faf0e0b0e090e0801050df40ded01000a040a0300f600f009fc09fb00eb00ea00e800e300df00de00dc0c230fad00d709f50dd509ee09ed09ec0dd000d000c800c600c100bf00ba00b90fb000b600b400a700a400a200a1009c009b009905b005ac05a60c0509d209d000920c040c030d76008c008b008409c309c2007b059409bb007000680066006400610060005e005a00590056058c058a0588058505830581057f0c0000900d2f0d27007e004b0be1004900470045056d004205680560099f003e003c003b00390054003600320031002b00290555057c0553054e0bd5054c05470545054205400ce9053c09940bda0bcc0fab05360533052d052c05270562051f051b051705150512050e001f001e001c0cd1001a0019000a0cc904fc0bb800080cc704f904f704f104ef04e70bb304e504e304df04dd04d904d804d604c504c304be0bad0bac000700060ba9095f0004000308f50002000008f20b9f08ef08ed04af04ab04a90baf04a404a20957049c048e0cbe048a0487048208e5095808df094e08eb08ea08da047d0479047204710470046e046c0946046b046a0467045e045d045c045a0458093a0b88044d0449043d04380433092a042f042d042b09290428042504240422092804150413040f040d041d041c040804060404040203ff03fd03fb0faa03f608ff092303f3091709160b7b0b790b7608d808d708d6090d090c0b750b7308c808c608c408c208c0) (by decide +kernel) (by decide +kernel))
def z390 : Cubes := (q89xInput.drop 0)
theorem z390Ok : Cover pMidSix .small 416 z390 :=
  (q89xDone.slice (offset:=0) (m:=416) (by decide +kernel)).apply (z372Ok.routeTo (v:=(q89xLeft.drop 0)) (code:=0x03ed0fa60fa411ad0fa211a611a403c90f96065103bc119503b803b5118503a603a403a2039d0f91117a039a116f03950393038d0f8b0f850f810f7f0f7d03850381037f0379037703730371036c036a0f770650116b0361035e064d115c115a0f6f064b11580f6d114c114a0f6a0f6811400b2c035403521138112a034b11280347033d033b03390337032f032c0f660325032208360f640f620f610f5f0f5c0c9e0f590f570f55064a0f5106470f4f0f4d0f4c06460f4a0f480f45031b0813111d064311150317110d110b11091105031310ff0f44030f030a0f4210ef02ff0f4002fd0b0402f502ef10eb10e90f3b10e710e50f3902e50f3802e002de02db0f3508060f3307ff0f310c970f300f2f0f2e0c950f2c07e807e70c940c9307d30c910c9006410f2b07cb063f0c8f10da10d910d40f2910d210d010ce10cc10c107c610b702c510b310b110af02c1063b0f27063a10aa10a810a610a40f250f2402bb0f220f200f1f10a00ada0f1c109f02b302b1109e109d02b002ad0c8a02a902a70f1a02a20f180f160f140f120f111099029f0f0e0acc02970291028f028d0c890c88109210900f0d0c870c8607b2027e027c02790274108e108c108b0c83026d026a0792108a077910880c7f10861084108210800c7d107f107e0755074b107b107410721070106f0ab41068062f062d062c10670f0710660f040f02062910650eff0efd06280efb06270ef90ef7105b025c02590ef50ef40aab025610590253062606250624104e104b0aa2024f07401048104410400aa00ef10ef00eee06230eec0c780c760c740c720eeb103c0a9b0246103a02430241024002370c7002340231022d022a0ee90ee806220ee60ee40ee20ee10a9302230c6d0c6b0c690edf0ede0edd02200a8e0a8d0eda0a8a0c67021902150ed90a88061f10380212020f072b0726071d10370c64020a02070204061e10350a831032061d1030020101fb0c6201f9102e01f60c60102c102a01f3070506fd01ed102901e9102810271026102406d106cf06cd06cb06c906c701db061606151021101d1019061306bf06121016061110130ed506100ed30ed1060f100f0ece0ecc0ecb100d0a70100c0a6e0ec90ec810090ec60ec501d0060b060a060910050ebf0c5b0c590ebd0ebc) (by decide +kernel) (by decide +kernel)) (z372Ok.routeTo (v:=(q89xRight.drop 0)) (code:=0x03ee0fa70fa503e30fa303d111a503ca0f9703c60b5911a003c503b603ad03a703a503a3039e0f92117b039b117003960394038e0ca40f860f820f800f7e03a003820380037a037803740372036d036b0f78084a116c1167035f064e115d115b0f70084411590f6e114d114b0f6b0f6911410357035503531139034d034c11290348033e033c033a03380330032d0f670326032311260f650f630ca10f600f5d11240f5a0f580f5608200f52081c0f500f4e112208180f4b0f490f46031c1121111e081111160318110e110c110a11060314110010fe0310030b10f0030103000f4102fe0b0502f602f010ec10ea0f3c10e810e60f3a02e610e402e102df02dc0f5b10e10f3410e00f320f540c9c0f530c9b0c960f2d07e9031f10df10de02ca0c9210dd08150f4710dc06420f4310f410f310f20f2a10d310d110cf10cd10f110c00307030610b410b210b002c207c20f280ae110ab10a910a710a50f3f0f3e0adb0f230f210f3d02f10f1e0f1d02b702b402b210ed02eb02ea02e90c8b02aa02a80f1b0ad20f190f170f150f13109a02a102a00f0f0299029802920290028e0f3710e3109310910f3610e20f0c02d502d4027d02d20275108f108d0c850c84026e026b0c820c81077a10890c8010871085108310810c7e0c7c0ab90756074c107c1075107310710c7b106a10690630062e0c7a0f090f080f060f050f03025f0f010f000efe10640efc10630efa105e105c025d025a0ef6105a02580257025502540aaa10571055104f104c02510250104a104910451041024e0ef2103f0eef103e0eed0c790c770c750c73103d024902480247103b02440242028402380c7102350232022e022b0eea0a9502280ee70ee50ee30c6f022602240c6e0c6c0c6a0ee00a90022202210a8f021f0edb021c021b021a02160a890214073d1039073b0210072c0727071e0c660c65020b020802050713103610341033070e1031020201fc0c6301fa102f01f70c61102d102b01f4070601ef01ee0a7e01ea01e808bf0a7b102506d206d006ce06cc06ca06c808be10230a771022101e101a0614101810170ed80a750ed70ed610120ed40ed210100ed00ecf0ecd100e0a7101d50a6f01d40eca100b100a0ec7100801d1060c01ce0ec20ec10ec00c5c0c5a0ebe0a68) (by decide +kernel) (by decide +kernel))
def z391 : Cubes := (q99xInput.drop 135)
theorem z391Ok : Cover pMidSix .small 377 z391 :=
  (q99xDone.slice (offset:=135) (m:=377) (by decide +kernel)).apply (z372Ok.routeTo (v:=(q99xLeft.drop 135)) (code:=0x0dac00ac00ab09d90da900a900a80da60da409d80da200a50d9f0d9e0c0d0d9b0d990d9700a30d940c0c0d90009e009d009709d4009505b205b105ae05ad05a90d8e0d8c0c070c0609d30d8a0d8800910d8509cc0c0105a00d800d7f0d7d0d7b0d790d770d740d730bff0d7009cb0d6d09ca0d6b008e0d6a09c80d680bfb0d6509c70d620d600d5e008d0d5a0d590d570d550d5300890088008600850d4f0bf50d4e0d4c0d4a0d480d460d440d42008200810080007f007c0078007600750d3f0bf009c009be09bd0d3c007300720d3b0d3a007109b8006d006b006909b7006209b50d37005b0d35005709b2058d0586057d057b08a805790d320d300d2e0d2c0d2a0d280d250bed0d230d210d1f0d1e00520d1c0d1b0be80d190d170d1500510d130d1109ae09ad0d0c004f004e004d004c0d0809aa09a90d070be40d050d030be30d000cfe09a809a60bdf0bde004609a409a3056a004309a2056505630cf909a00cf700400cf50cf4003f099c00370cf10033055a099a05570cef002f0997002e0cec002c0bd605500996054a054805430ce70ce609930ce20ce009920cdd0bd10bd0002600250bcf098f0cd90cd8098d0bcd0cd50cd30cd2098b002309840537053409820530052f052e05290528052505220520051c05180980050f050c0bc3097e0508097c002009790bc0097800170bbf001509760ccf001409740bba05000cce0bb909700ccb0010096e000e000d096b0cc804f404f204ec04ea04e804e604e004da04d304d204cf04cd04cb04c904c604c004bf0bae04bc04b8096004b50cc208f3095b095a08f004b20ba0089404ac04a5049f049d04960494049304920953048f048b0488048504830b93047f08e209500b91047e047c088a0b90047a047604740cbb0cba0473088704680940093e0464046209380cb209330451044f09320931044a04460cb10442043f0cb00caf043e043a0439092d0b7f0cad04340426041e0927041003f903f70921091f091d091c0b7c091a091809140912091008d0090908ce0b7108cd08cc08cb08c9) (by decide +kernel) (by decide +kernel)) (z372Ok.routeTo (v:=(q99xRight.drop 135)) (code:=0x0dad09db09da0dab0daa00aa0da80da70da50da30c100da10da005b40d9d0d9c0d9a0d980d960d950d920d91009f0c0b09d50d8f009605b308b208b108b005aa05a80d8d05a705a405a30d8b0d890d870d8609cd0d8205a10d81059f0d7e0d7c0d7a0d780d75059d0d720d710d6f0d6e0d6c0bfe09c9059c059b0d690d670d660d640d630d610d5f0d5d0d5b0bf80d580d560d5409c60d5200870d510d50059a05990d4d0d4b0d490d470d450d430d410bf209c40d4005970079007705960bf1059509c109bf0d3e0d3d007409bc0bef059109ba09b9006e006c006a059000630d390d38005c0d3609b30d34058e08ab057e0bee08a9057a05780d3105760d2d0d2b0d290d2605740d240d220d200bec00530d1d05730be90d1a0d180d160d140be70d120d0f0d0e0d0d005009ac09ab0d0b0d0905710570056f056e0d060d040d020d010cff0cfd09a70cfc0cfb0bdd08a608a5056b004408a405660564056109a10cf800410cf6055d099e099d0cf30cf20034055b055905580cf0099909980cee0ced002d08a30551054f054b0549089f0ce8053d0ce40ce30ce10cdf0cde0bd20cdc09910cdb0fac053a0cda098e0bce0cd70cd6098c0bca053809890985089c0983089b05310bc6089a052a0981052605230521051d051905130510097f050b050a0509097d097b097a050505040cd0097700160bbe0bbd09750bbc05020501097104ff0ccd0ccc096f0cca000f04fe04fa0bb604f504f304ed04eb04e9089804e104db04d4096804d0096704cc04ca04c704c109650cc5096404b9096104b60cc30cc1095c0ba108f104b30cc0089504ad04a604a0049e049709560955095404910490048c0952095104840b940b9208e30cbc088e094a088c088b047b0949047704750b8f0b8e0948088809420941093f088304630456087e093404520450044e087d044b04470b8404430440087c092f092e043b087a0cae0878092c0cac0876041f0417041103fa03f809220920091e08fe0b7d091b0919091509130911090e090a09080caa09070fa90fa808ca) (by decide +kernel) (by decide +kernel))
def z392 : Cubes := (q100xInput.drop 0)
theorem z392Ok : Cover pMidSix .small 313 z392 :=
  (q100xDone.slice (offset:=0) (m:=313) (by decide +kernel)).apply (z372Ok.routeTo (v:=(q100xLeft.drop 0)) (code:=0x03da0f9f0f9e0b630b620b6103cb03c1119e119603b9118f03b70b4d118b0860118411821180117e117c03900f8e0f8c0f890f870f8303830b3903650f750f73116a11681165116311610f711157115411520f6c1150114e0358113a112e112c034a0341033503330f5e112308160b140814111f111b111911170319030403020b01080b07cc07c902c810be10bd10bb10b910b507c40ae20add02b802ab063702950293028b0288028607bd0ac00ab710760633074407410ab310621060105810540a990a98023c023a0236022f0a9402270a910c680edc01f501e70c5f01dc061b061a01d901d701d606170a690a670eb60a660a6301cb01ca0a620eae0ead0a610eaa01c901c501c40ea10c5201c201c10ff00fee018c01850fe40fe20a4608fb017901780a41017505fb05fa05f70e68016a0e660e610e5f0e5d0a3401650e470e4501620fd4016101600e400e3f0e3e0e3c0e3a05e3015c0fcf0e260e240e22015b0a2c015a0a2b01580fcd0fcb0fc90fc60fc4013d013a01390a210fb80fb60127012401230a150a130a12011a01180e1d0e1b0117011601150e180e160c300a0e0e120110010f010e010c010a010908b405d305d10e050e030e020e000c2b0dfd0dfb0df90df701070a0a01060a0805cc0df30df20df10c280dee0deb0de90de70de50de3010301020de10de00dde0ddc0dda0dd80dd70a010a0009fe00f300f100ec00e600e400e000da00d900d809f609f209f00dd30dd100d300d209e909e700cd00cb00c900c300c209e50c200dcc00bc00bb0dca0c1f0dc80dc60c1e09e10dc40dc200b70c1900b30dc00dbe0c180dbc0dba0db80c170db500b100b000ae0c1309df0db20db009de09dd0dae) (by decide +kernel) (by decide +kernel)) (z372Ok.routeTo (v:=(q100xRight.drop 0)) (code:=0x03db0b670b6603d803d703d603cc03c2119f11970b5211900b5103b3118c0861085f11831181117f117d03910f8f0f8d0f8a0f880f840384037e03660f760f740b3411691166116411620f720843115511530b2f1151114f0b2d113b112f112d0b23034203360334083508190645031a06441120111c111a11180b110305030302f20afa0640063e0ae910bf0ae710bc10ba10b6063c07c102be0ad90ad306380acb0294028c028902870635079607470ab6063406320631062b0ab010610aa90aa5023f023e023d023b0a9602300229062106200a8c0a8b0a7f06fa0a7d01dd061c08bc01da01d80619061801cf060601cd06050eb301cc0eb206040eaf0c550eac0eab0a600a5e0ea306010e990a5d0a5c0ff10fef0a4b0fe70fe50fe30a470a430c480e7d0e7c0e7b017201710a3a0e690e6705ed0e620e600e5e05eb0a2f0e480e460e440e430a2e0e4205e705e605e50e3d0e3b05e40fd00e2c0e270e250e230a2d0e210e200e1f01590fce0fcc0fca0fc70fc50a240a230a220fbd0fb90fb70a1901250a170c370a1405df011b01190e1e0e1c0a110e1a0e1905de0c310e150e140e130a0d0a0c0e0f010d010b0c2f08b508b305d20e060e0405ce0e010dff0dfe0dfc0dfa0df80a0b0df60a090df505cd05ca05c905c80df00def0dec0dea0de80de60de40a050de205c605c50ddf0ddd0ddb0dd90a0205c30fae09ff00f400f200ed09fa00e500e109f909f809f70dd609f309f10dd40dd200d409ef09ea09e800ce00cc00ca00c409e60dcf0dce0dcd00bd09e40dcb05bb0dc90dc709e20c1d0dc50dc30dc105ba09e005b90dbf05b80dbd0dbb0db90db70db600b20db400af05b605b50db30db10c120c110daf) (by decide +kernel) (by decide +kernel))
def z393 : Cubes := (q109xInput.drop 297)
theorem z393Ok : Cover pMidSix .small 215 z393 :=
  (q109xDone.slice (offset:=297) (m:=215) (by decide +kernel)).apply (z372Ok.routeTo (v:=(q109xLeft.drop 297)) (code:=0x02c30ae310ae10ac10a20adf02c00f2602bd02b902b50ad602ae0ad502ac02a4109b109810960ad10acf029d029b029a109402820aca02810ac707b707b107a907a407a107980abf07850abc107d0ab8107910770ab5106d106b02610ab1105f0aae025e025b10560aa61052105002520aa3104610420a9e024d024c024a024502390225021d02170733071c07160209071107070c5e0c5d101f101b101410110a720a6c01d20a640c560eb10eb001b706a70192018601840e860e850a4808e90a440a420a400c45068906730a390a380fe00fdf0a360c420c390667065a013b0138012e012b012a01260c350c330e0e0c2c0c290a060c260c2400fd00f900f70c1b0c150c1400ad0c0e0c0a0c080d840d830bfc0bf90bf60bf30d330bea0be50d0a0be20bdb0bd80ceb0cea0ce509900cd4098a098700210bc80bc1001300120011000c000b0cc60bb204d104ce04c80cc40baa0ba4095d0ba20b9d049a0499049804950cbd0b970b96048008e0094d08db0cb80cb60b8d0cb50b8c0b8b0b8a04610460045f09370cb3045504540b860b8504450444044109300b80043504310cab0420092509240b7708d108cf) (by decide +kernel) (by decide +kernel)) (z372Ok.routeTo (v:=(q109xRight.drop 297)) (code:=0x0ae407c30ae010ad10a310a10ade06390adc02ba0ad80ad702af109c0ad402a50636029e109710950ad00ace029c0acd028a028307be0ac807b80ac60ac50ac40ac30ac20ac107930abd076b02620748107a10780743106e106c0ab202600aaf105d0aad0aac0aa80aa7105310510aa4104d104710430a9f0a9d0a9c024b0a9a0a970a92021e02180a870a860a850a840a820a8008fc08bb1020101c10150a740a730a6d0a6b0a650c57060306020a580a530a4e01870a4a069206910c4b0c4a0a4508f908f808f70a3d0a3b016b05f405f20a370fde0c430c3a0a290a25013c0a20012f0a1d0a1c0a180c360c3408b60c2d0c2a0a070c270c2500fe09fd00f80c1c0c1605b709dc0c0f08af0c0908ad08ac0bfd0bfa0bf70bf408aa0beb0be6057208a70bdc0bd908a208a0089e00240539089d098809860bc90bc20bbb09730972096d096c089708960bb10bb009660bab09630ba5095e0ba308930b9c0b9b0b9a0b990b98089108900b95094f088f094c04690cb7088608850465088408820b89093d093c08810880093609350453087f0b830b820b81087b08790436092b08770b7e087408730870090f090b) (by decide +kernel) (by decide +kernel))
def z394 : Cubes := (q110xInput.drop 0)
theorem z394Ok : Cover pMidSix .small 171 z394 :=
  (q110xDone.slice (offset:=0) (m:=171) (by decide +kernel)).apply (z372Ok.routeTo (v:=(q110xLeft.drop 0)) (code:=0x03eb03e90b7003e703e511af11ae0b6d03e203e103df03de03dc11ab11aa0b6003d503d30b5e03d203ce03cd11a20b5b03c80ca80868086703bf03bd0ca6119c119a11981193119103ba118e0b4f03b411890b4c0b4b03b20b4903b003ae03ab03aa03a8039f117911771175117411720b4403980b420392038f0f900ca50b3e0ca308550854084c0f7c0f7b037b0f7a0370036e0f7903640ca20363115f0b33035d035b084808460b311156035a11481146114411420b2b0356113e113c11371135113311310b270351034f0b25034e034603440b210343033f0331083e083b0b1d08300b1b082d082c0829081e081d0b171114111211100b1208101107110311010312031110fd10fb10f90b0c10f60b0b030e030c030910ee02fc02fa0b0602f702f302ee02ec080f0afe080c02e702e30af90af707f40af507ed0aee07da10db10d710d510cb10c910c710c510c30ae80ae602c7) (by decide +kernel) (by decide +kernel)) (z372Ok.routeTo (v:=(q110xRight.drop 0)) (code:=0x03ec03ea03e80b6f03e603e40b6e11ac0b6c0b6b03e00b6a03dd0b650b6411a90b5f03d411a811a711a30b5d0b5c11a10b5a086b0b56065203c003be0863119d119b1199119411920b530b50118d0b4e118a118811870b4a11860b4803af03ac0b4703a90b460399117811760b45117311710b43116e116d0b41038b085d085908560b3d0b3c0b3a037d037c0b3803760b37036f03690b3608490b351160115e0b32035c064f064c08450b300b2e1149114711451143113f0b2a0b29113d0b2811361134113211300b260350112b0b240b22034511270b20034003320b1f0b1e08390b1c082e0b1a0b190b180649064808170b1311131111110f0b101108110411020b0f0b0e0b0d10fc10fa10f810f710f50b0a030d0b090b080b0702fb02f80b0302f40b0002ed0aff080d0afd0afc0afb080407f90af607f20af207dd0aed0aea10d810d6063d10ca10c810c610c410c210b80ae5) (by decide +kernel) (by decide +kernel))
def z395 : Cubes := (q119xInput.drop 180)
theorem z395Ok : Cover pMidSix .small 317 z395 :=
  (q119xDone.slice (offset:=180) (m:=317) (by decide +kernel)).apply (z372Ok.routeTo (v:=(q119xLeft.drop 180)) (code:=0x0ca90f9d0f9c0f9b03d003cf03c70ca70b540f95086203bb0f9403b10f9303a1039c085e0397038c03750368036703620360084708420841035908400349083f032e032b032a083d0329083c032803270324081f081b081a0b16031d0b15081203160315030802f90b02080e02e802e402e202dd080a02da02d902d8080902d702d602d30aeb07cd07ca07c807c707c502c602c407c002bf0c8e02bc02b60c8d0c8c02a602a30f100296028507bf07bc0ac907bb07ba07b907b6028007b507b4027f07b307b007af07ae07ad07ac07ab07aa027b027a027802770276027307a807a707a607a507a307a207a0079f079e079d079c079b0272079a079902710270026f026c0749074607450742062a0ef80ef30aa10233022c0213073f073e073c073a0739073807370736073507340732073107300211072f072e072d072a07290728072507240723072207210720020e071f071b071a0719071807170715020d020c0714020607120710070f070d070c0203020001ff0a81070b01fe070a070901fd070801f801f201f10704070301f007020701070006ff06fe01ec01eb06fc06fb06c106c00a7601d301c701c306be06bd06bb06ba06b906b806b70a5506b606b506b406b306b20a5406b101ac01ab06af06ae06ad06ac06ab06aa06a60a520a5106a401a501a40a5006a301a301a206a206a106a0069f069e019c01970196018d01810180017f0e84017e0e830a3e0163015f0157066d066c0a2a066b066a06690668015306660665066406630662015206610150014f014c014b01460660065f065e065c0a28065b013e06590658012d012c011f011305d80101065300fc00fb00d5008f0083002204b0040b040003f103f008fd03ef0b72) (by decide +kernel) (by decide +kernel)) (z372Ok.routeTo (v:=(q119xRight.drop 180)) (code:=0x0b690fa10b680fa0086d086c03d90b580b570f9a086a08690f9903c40f9803c30b550866086508640b400b3f038a085c085b085a085808570389085303880b3b085208510850084f0387084e084d0386084b083a083808370ca011250c9f083408330832083103210c9d082f0320082b082a08280827082608250824082308220821031e08080807080508030802080102d1080007fe07fd0c9a07fc02d00c990c9802cf07fb0af802ce02cd07fa07f807f707f607f507f30af407f10af307f007ef07ee07ec07eb0af107ea07e607e50af007e402cc07e307e20aef02cb07e107e007df07de07dc07db07d907d807d707d607d507d407d207d10aec07d002c907cf07ce079707950794079107900f0b0abe0f0a026902680267078f078e078d078c078b078a078907880787078607840783078207810780077f077e077d077c077b077807770776077507740773077207710770076f076e076d076c0abb076a0769076807670766076507640763076207610760075f075e075d075c075b075a07590aba07580266075707540753075207510750074f074e074d074a02650264026306f906f80a7c01e601e501e406f706f606f506f406f306f206f106f006ef06ee06ed06ec06eb06ea06e906e806e706e606e506e406e306e206e106e006df06de06dd01e306dc06db06da06d906d806d706d606d506d406d301e206c501e101e001df01de06c30a7906c20a7808bd0170016f016e0690068f068e068d068c068b068a06880687068606850684068306820681067f067e067d067c067b067a06790678067606750674067206710670066f066e016d016c05dd0657065606550654010800940093002704b1041b041a041909050904041808d5) (by decide +kernel) (by decide +kernel))
def z396 : Cubes := z373.append 217 z374
theorem z396Ok : Cover pMidSix .small 473 z396 :=
  z373Ok.append z374Ok
def z397 : Cubes := z375.append 256 z376
theorem z397Ok : Cover pMidSix .small 297 z397 :=
  z375Ok.append z376Ok
def z398 : Cubes := z377.append 241 z378
theorem z398Ok : Cover pMidSix .small 497 z398 :=
  z377Ok.append z378Ok
def z399 : Cubes := z379.append 256 z380
theorem z399Ok : Cover pMidSix .small 494 z399 :=
  z379Ok.append z380Ok
def z400 : Cubes := z381.append 113 z382
theorem z400Ok : Cover pMidSix .small 206 z400 :=
  z381Ok.append z382Ok
def z401 : Cubes := z383.append 51 z384
theorem z401Ok : Cover pMidSix .small 79 z401 :=
  z383Ok.append z384Ok
def z402 : Cubes := z385.append 8 z386
theorem z402Ok : Cover pMidSix .small 10 z402 :=
  z385Ok.append z386Ok
def z403 : Cubes := z387.append 3 z388
theorem z403Ok : Cover pMidSix .small 6 z403 :=
  z387Ok.append z388Ok
def z404 : Cubes := z389.append 455 z390
theorem z404Ok : Cover pMidSix .small 871 z404 :=
  z389Ok.append z390Ok
def z405 : Cubes := z391.append 377 z392
theorem z405Ok : Cover pMidSix .small 690 z405 :=
  z391Ok.append z392Ok
def z406 : Cubes := z393.append 215 z394
theorem z406Ok : Cover pMidSix .small 386 z406 :=
  z393Ok.append z394Ok
def z407 : Cubes := z396.append 473 z397
theorem z407Ok : Cover pMidSix .small 770 z407 :=
  z396Ok.append z397Ok
def z408 : Cubes := z398.append 497 z399
theorem z408Ok : Cover pMidSix .small 991 z408 :=
  z398Ok.append z399Ok
def z409 : Cubes := z400.append 206 z401
theorem z409Ok : Cover pMidSix .small 285 z409 :=
  z400Ok.append z401Ok
def z410 : Cubes := z402.append 10 z403
theorem z410Ok : Cover pMidSix .small 16 z410 :=
  z402Ok.append z403Ok
def z411 : Cubes := z404.append 871 z405
theorem z411Ok : Cover pMidSix .small 1561 z411 :=
  z404Ok.append z405Ok
def z412 : Cubes := z406.append 386 z395
theorem z412Ok : Cover pMidSix .small 703 z412 :=
  z406Ok.append z395Ok
def z413 : Cubes := z407.append 770 z408
theorem z413Ok : Cover pMidSix .small 1761 z413 :=
  z407Ok.append z408Ok
def z414 : Cubes := z409.append 285 z410
theorem z414Ok : Cover pMidSix .small 301 z414 :=
  z409Ok.append z410Ok
def z415 : Cubes := z411.append 1561 z412
theorem z415Ok : Cover pMidSix .small 2264 z415 :=
  z411Ok.append z412Ok
def z416 : Cubes := z413.append 1761 z414
theorem z416Ok : Cover pMidSix .small 2062 z416 :=
  z413Ok.append z414Ok
def z417 : Cubes := z416.append 2062 z415
theorem z417Ok : Cover pMidSix .small 4326 z417 :=
  z416Ok.append z415Ok
def z418 : Cubes := (q27xInput.drop 41)
theorem z418Ok : Cover pMidSix .small 215 z418 :=
  (q27xDone.slice (a:=41) (m:=215) (by decide +kernel)).cover
def z419 : Cubes := q28xInput
theorem z419Ok : Cover pMidSix .small 256 z419 :=
  q28xDone.cover
def z420 : Cubes := (q29xInput.drop 0)
theorem z420Ok : Cover pMidSix .small 252 z420 :=
  (q29xDone.slice (a:=0) (m:=252) (by decide +kernel)).cover
def z421 : Cubes := (q47xInput.drop 238)
theorem z421Ok : Cover pMidSix .small 18 z421 :=
  (q47xDone.slice (a:=238) (m:=18) (by decide +kernel)).cover
def z422 : Cubes := q48xInput
theorem z422Ok : Cover pMidSix .small 256 z422 :=
  q48xDone.cover
def z423 : Cubes := q49xInput
theorem z423Ok : Cover pMidSix .small 256 z423 :=
  q49xDone.cover
def z424 : Cubes := q50xInput
theorem z424Ok : Cover pMidSix .small 256 z424 :=
  q50xDone.cover
def z425 : Cubes := (q51xInput.drop 0)
theorem z425Ok : Cover pMidSix .small 164 z425 :=
  (q51xDone.slice (a:=0) (m:=164) (by decide +kernel)).cover
def z426 : Cubes := (q66xInput.drop 133)
theorem z426Ok : Cover pMidSix .small 10 z426 :=
  (q66xDone.slice (a:=133) (m:=10) (by decide +kernel)).cover
def z427 : Cubes := (q68xInput.drop 162)
theorem z427Ok : Cover pMidSix .small 94 z427 :=
  (q68xDone.slice (a:=162) (m:=94) (by decide +kernel)).cover
def z428 : Cubes := (q69xInput.drop 0)
theorem z428Ok : Cover pMidSix .small 6 z428 :=
  (q69xDone.slice (a:=0) (m:=6) (by decide +kernel)).cover
def z429 : Cubes := (q71xInput.drop 242)
theorem z429Ok : Cover pMidSix .small 14 z429 :=
  (q71xDone.slice (a:=242) (m:=14) (by decide +kernel)).cover
def z430 : Cubes := (q72xInput.drop 0)
theorem z430Ok : Cover pMidSix .small 90 z430 :=
  (q72xDone.slice (a:=0) (m:=90) (by decide +kernel)).cover
def z431 : Cubes := (q74xInput.drop 242)
theorem z431Ok : Cover pMidSix .small 14 z431 :=
  (q74xDone.slice (a:=242) (m:=14) (by decide +kernel)).cover
def z432 : Cubes := (q75xInput.drop 0)
theorem z432Ok : Cover pMidSix .small 6 z432 :=
  (q75xDone.slice (a:=0) (m:=6) (by decide +kernel)).cover
def z433 : Cubes := (q76xInput.drop 13)
theorem z433Ok : Cover pMidSix .small 8 z433 :=
  (q76xDone.slice (a:=13) (m:=8) (by decide +kernel)).cover
def z434 : Cubes := (q77xInput.drop 14)
theorem z434Ok : Cover pMidSix .small 5 z434 :=
  (q77xDone.slice (a:=14) (m:=5) (by decide +kernel)).cover
def z435 : Cubes := (q79xInput.drop 4)
theorem z435Ok : Cover pMidSix .small 1 z435 :=
  (q79xDone.slice (a:=4) (m:=1) (by decide +kernel)).cover
def z436 : Cubes := (q89xInput.drop 416)
theorem z436Ok : Cover pMidSix .small 96 z436 :=
  (q89xDone.slice (offset:=416) (m:=96) (by decide +kernel)).apply (z417Ok.routeTo (v:=(q89xLeft.drop 416)) (code:=0x0398085d0bb5038c038a038803870e4703810380037e07670baf0bab037a0ba90ba80377084b0e3f0ba2036c036a0843084203630361035f035d0e370e3507610760035b03590b9c03510b990e32083d03460b92075b083907cb07c907c708320e2c0b8b033503330332032e032c032b032903230faf031f031d0319080508030802082a08290828082703110fae030e0b880e2b075807570820030a080707ff080a0fab080907c2030307bf07bd07bb075607550e280b7c0fa907530b760806) (by decide +kernel) (by decide +kernel)) (z417Ok.routeTo (v:=(q89xRight.drop 416)) (code:=0x03990394038e038d038b03890bc707e903820393037f0bb0037d037c037b0baa03790378084c0e40036f036d036b08440365036403620360035e0e380e360ba00b9f035c035a0b9d035203500b97034a03470b960349034807cc07ca07c8083303380337033603340339082f032d0b89032a032403220320031e031a03180804082b031603150314031303120310030f030d0b8708220821030c030b0b7f0819081807c6081707c307fe080807be07bc07ba07b907b407b30b7b0b7a0b770b75) (by decide +kernel) (by decide +kernel))
def z437 : Cubes := q90xInput
theorem z437Ok : Cover pMidSix .small 512 z437 :=
  q90xDone.apply (z417Ok.routeTo (v:=q90xLeft) (code:=0x05dc05db0fc405da00fe00fa00f800f500f20d700d6f0d6e05d80d6c0d6b00ec0e8e0d6a00eb0d6800e9093000e600e400e300df0fbe0fbc0e8a0d660e890d6300db092700d800d60fbb0d620e880d600d5e0d5c0d5a00cf0e870fba00cb05d60d560d540d530d510d5000c800c60d4e00c405d405d205d005ce05c405c205c105bd05bb05b905b705b505b305b105af05ae091805a905a705a505a305a1059f059d059b0599059705960d4905930e850d450d440d420d400d3e09130591058f058d05870585058305820580057c057b0d3a0d3805790e820d350d330d3105770d2f0d2d0d2b057505720570056e056c056a00c0056900bd00b9056800b6056609100fb70fb50d290d270e7e0d2500b205630562056000b0090909070d2209060905090300ab00a900a700a500a300a1009f009d009b0d1f0d1d090000980fb40d1b0d190d170d1500930d0f08f608f50d0d0d0b008a0d090d070d050d030e7d0084055d0cfd0cfb0cf90cf80cf60cf50cf30cf10cef0ced0ce90ce7007e0ce50ce30e790ce00cde0cdc0cda00770cd80cd608e90cd40cd30071006f055c055b0559054f054d054a05430541053f053905370535053308e70530052e052d052c0e77052b05290cc90cc70cc505220e7508e0006d006b05210cc00cbe0cbc051f0cba0cb80cb60cb40cb30cb10e740cae0cac0caa0e730ca70ca50ca40ca20ca10c9f0fb20c94051b0519051705150513050f050a050705050503050104ff04fd04fc04f5005f04f304f204f104f000590c8d0c8b0c890c870c850c83005508d4004f004d004b00460c7c0c7b0042004004eb04e204e104df0c7604d804d304d104cf04c70c7204bf078604be04bd0c710c7004bb0c6f0c6e0c6d0c6c04b80c6a0c680c670c660e6f0c650c630c610c5f0c5d0c5c00370c5508c004b60c5304b50c500c4e0c4c0c470e6b003304b404b304b104af0c4504ae04ac04aa04a804a604a204a0049e049b049a049804920491049008bb048d048b048a04890c43048800320487002f04860480047e0c3f047804760c3e0c3d0c3c0c3b0c390c3708b6002e08b300290c350c3404730c3104700e6a0c2e0c2c0c2b08a90c2604680466046304610c23045c0c220c200c1e0c1c0c1a0c180c16045b001a045904570455045304520450044e044c044a044804460442089c0440089b043704310779089904270c050421041d0c01041704150bfe04130410040f0bfb0e600bf80bf6040c04090bf40bf30bf10bef0e5e0e5d0bed0beb0be90be7000b000500030e5b040604050be3088507f00403040103fb03f903f703f4088303ee03da0bdf03d70bdd087d087c0bdb03d3076f0e590bd90bd70bd50bd403c903c20e5403bf03bd03ba03b803b603b503b403b208650bc50bc403a70bc303a5076c085e03a0039d0bbb) (by decide +kernel) (by decide +kernel)) (z417Ok.routeTo (v:=q90xRight) (code:=0x0fc70fc60fc5010000ff00fb00f900f600f30d990d980ea205d90d6d0fc000ed0fe40fe301380d69013700e800e700e5013600e00e8c0fbd0e8b0d670d650d6400dc00da00d900d700d50d930d920d610d5f0d5d0d5b012a0d5900cd00cc0d580d570d55091e0d5200ca00c900c70d4f00c505fb05d305d105cf05c505c30e8605be05bc05ba05b805b605b405b205b005ed091905aa05a805a605a405a205a0059e059c059a05980d4b0d4a0d480d470d460e840d430d410d3f00c305920590058e0588058605840d3d0581057d0d3c0d3b0d39057a0d370d360d340d320d300e810d2e0d2c057605730571056f056d056b00c100bf00be00ba00b800b705670fb80e800fb60d2a0d280e7f0d2600b3056400b10561090c0d2409080d2300af0d21090400ac00aa00a800a600a400a200a0009e009c0d200d1e009a009900970d1c0d1a0d180d1600940d10008f008e0d0e0d0c008b0d0a0d080d060d040d0200850cff0cfe0cfc0cfa0e7c0cf700820cf40cf20cf00cee0cea0ce8007f0ce60ce40ce20ce10cdf0cdd0cdb00780cd90cd700740cd50073007200700cd20cd1055a0550054e054b054405420540053a05380536053405320531052f0cce0ccd0ccc0ccb052a0cca0cc80cc608e10e760cc4006e006c0cc20cc10cbf0cbd05200cbb0cb90cb70cb50fb30cb20cb00caf0cad0cab0ca90ca80ca60e720ca300680ca000660064051c051a0518051605140510050b0508050605040502050004fe00620061006004f40c92005b0c8f005a0c8e0c8c0c8a0c880c860c84005608d50050004e004c00470c7d08d000430041054c0526052504e004db052304d404d204d004c804c104c00cc30c9e0c9d0c9c0c9b04bc0e710c9a0c990c9804b90c6b0c690c970c960c9500650c640c620c600c5e0c9300630c5600360e6d0c540c520c510c4f0c4d0c480c460034050e050d04b204b0050c050904ad04ab04a904a704a304a1049f04f904f80499049304f704f6048f048e048c04ed04ec0c7f08d3005208ba0030004a0481047f0c40047904770c7a0c790c7808cd0c3a0c38003f003e002b003d0c3600270c330c3200260c300c2f0c2d002304690c2708a60467046404620c240e67089f0c210c1f0c1d0c1b0c190c170e65001b045a0458045604540c0d0451044f044d044b0449044704430441047d043f043804320c080429042804230422041e0895041804160891041400190bfd0bfc0bfa0bf90bf7040d00130bf500100bf20bf00e5f000d0bee0bec0bea0be8000c000600040e5c08880be40887088607f10404040203fc03fa03f803f503f203ef03db03d903d803d5087e0bdc087b03d40e5a08780bda03cd0bd60e5603ca03c30e550bcf03be03f603b903b703e80fb003b303b10be0088003a80bd303a603a20bc103c503c4039a) (by decide +kernel) (by decide +kernel))
def z438 : Cubes := (q91xInput.drop 0)
theorem z438Ok : Cover pMidSix .small 348 z438 :=
  (q91xDone.slice (offset:=0) (m:=348) (by decide +kernel)).apply (z417Ok.routeTo (v:=(q91xLeft.drop 0)) (code:=0x0b740fa702f902f10e240e2202e302dc02d902d602d402c902c506de02c102ba0b6410d602b002ae02ac02aa02a502a3029e02930b5402900f6310d10b4d10d00e0906da06d906d702840281027b02790b320df30273026e10c3026a026706d206d1025a10b802580def025606cc02500de710b202490241023902360f100231022c10a802290224022206ca06c806c6021a06c40ef60dda109802161097020a10940207020601ff06bf01fc0aa810910aa70aa50ee50dd2109001f101ef108f06be108b108a10851082107e107b107901e601e5107701e301e01073106d1069106501dc01da01d501d3072c01d001ce06bb06b706b606b406b006ad06ab06a806a606a306a206a0069e01c5069c069b069a069701c201be068e068c01b80dc2105b01b106850a3e0dbb01a701a410590683104d06801041103d103c10381034019a0198102b0195102710210190018c0189101f101d101b1019018501820180017e017b0178017610170eb30db7067b067806760671066f066c066a06670db307a30661065f065d065b0658065606540651064d101109dc06400dad0ea90daa063e0ea70da70da510100da2100f09bc016701650162063d063c100d100b063a1009063710020ffe0ffc0ff806350ff2015d0fee09ac06330157015501530151014f014b099f0d9c0d9b01430140013e09990d9a013b06310131063007e10d94012d012b07da07d90e9a098c07d6098b07d5062d062c062a0629062306210620061f061d061b061a0619061506130611060f060b06050d8e0d8d06020d8a0d890d870fdd0d850d830d810fdc012405fe05fc05f705f505f305f105ef05ee0d7e0d7c05eb05e905e80d790d770d760d740d720d710fdb05e306e90fda05e205e105e005df0fd40fd305de0fd00fcc011e011c011b011a0118011601150114011201100fcb0fca010e0fc8010c010a01080105093e05dd0101) (by decide +kernel) (by decide +kernel)) (z417Ok.routeTo (v:=(q91xRight.drop 0)) (code:=0x03000fa802fa02f20e250e2302e402dd02da02ec02d502ca02c606df02db02bb0b650b6302b102af02ad02ab02a602a4029f0b550e0b02910f640f610b4e0f5e10cf06db10ce0f5502850282027c027a02780df40274026f10c4026b02680f320f31025b10b90b1610b702570dee02510de8024b024a0242023a023710ae0232022d10a9022a022502230df00de40de3024e0ddc10b10de610990240023d0238020802350234020006c001fd01fb01fa01f70aa60dd40dd301f401f201f010a70dd1108c10a610a51083107f0221107a01e7022001e4021f01e11074106e106a106601dd01db01d601d4072d01d101cf06bc06b8106306b506b106ae06ac06a906a706a40dcc06a10dcb109301c40dca105f069801c301bf068f068d01b90dc301b401b206860dbf0dbc01a801a501a20684104e07231042103e0eb810391035019b0199102c0196102810220191018d018a1020101e101c101a018601830181017f017c01790177017507fd0172067c0679067706720670066d066b0db50db40db206620660065e065c0659065706550652064e01710db006410dae0dac0dab0da90ea80da80da6016f0da3016e016b01680166016307070705100e100c063b100a100610030fff0ffd0ff906360ff3015e0fef015c06fd01580156015401520150014c01450d9d0fe501440141013f013d0ea3013c099701320d970e9e0d95012e012c0fde098d079f079e07d7079d079c06750669062b06680624062206480647061e061c064606450616061406120610060c0da10da00d9f0d8c0d8b0e92095401610d860d840d820125016005ff05fd05f805f605f405f205f00d800d7f0d7d05ec05ea0d7b0d7a0d780e910d750d730122012107020fec0feb01200fea06340fd70fe90fe80fd20fd10fcd06f5011d06f4014a0119011701490148011301110fe70fe601470fc9010d010b01460106010401030102) (by decide +kernel) (by decide +kernel))
def z439 : Cubes := (q100xInput.drop 313)
theorem z439Ok : Cover pMidSix .small 199 z439 :=
  (q100xDone.slice (offset:=313) (m:=199) (by decide +kernel)).apply (z417Ok.routeTo (v:=(q100xLeft.drop 313)) (code:=0x00810080007c007b0557055505540cd0054905470545053d053b052708e408e208df0067051d051104fa04ea04e804e704e604e308cb04dd08c704d504cd04cb04ca04c504c404c304c208c408c308c2003c003a003808be08bd003504a4049c0496049404840482047a002a002804710021046f08ab08aa046c08a508a408a2001c0e640e62089d0444043d043b04350433042f042e042c042a077504240c02089408930bff04110015088d040a000e0009088903ff03fd088403f003eb03e903e603e403e203e10882088103dc03d103cf0e5703cb08750e520e510bcb086807e703af03ad03ab0864086303a408610bc20e4d0e4c039603950e4b0e4903920859085807d40bb307d207e507e307e203830bb108510bac084e0375084d07650849037203700e430e410e3e0e3b08450368036608400e39035603540b9a083e0e33034d034b0e310b93075d0e30034403430e2e033d033c0e2d0835033b033a083003270321031b0801080c08250823080b0b80081d081b081a07c407c007b608150e270b7807b107b007af080f) (by decide +kernel) (by decide +kernel)) (z417Ok.routeTo (v:=(q100xRight.drop 313)) (code:=0x0e7a08ef007d08ee05580556078f078e0ccf05480546053e053c052808e508e3051e08dc078c051204fb078b04e90c77078a04e404de078904d704d604ce04cc078704c60c740e700c7308c504ba04b708c1003b0c5708bf0c4908bc04a5049d0497049504850483047b08b208b1047200220782046e046d077f0e680c2504600e660c100e630e610445043e043c0436043404300778042d042b077607740896041b041a089204120016040e040b000f000a0772040003fe03f303f103ec03ea03e703e503e3077103df03de03dd03d203d00bd8087603c80e530bcd0bcc0bc6086603b003ae03ac03aa03a90e5003a308600e4e0bc00397076a0bba0e4a085a0391038603850bb407d30e4607e4085403840bb207680850084f037603740766084a037303710e440e420ba30e3c0846036903670ba10e3a03570355083f03530e34034e034c0b950b94075e083c0e2f0b8f083b0838075a083708360b8c0834032f0328082c031c0317080d08260e2a08000b81081e081c0e2907c507c107b7081608140b7907b2081208110810) (by decide +kernel) (by decide +kernel))
def z440 : Cubes := (q101xInput.drop 0)
theorem z440Ok : Cover pMidSix .small 362 z440 :=
  (q101xDone.slice (offset:=0) (m:=362) (by decide +kernel)).apply (z417Ok.routeTo (v:=(q101xLeft.drop 0)) (code:=0x0fa502fc0b730fa20fa00f9e0f9d02f802ed02ea02e80f9a0f9910e20f970f9502e20f930f9102de10df02d202d002ce0b6b10dd0f8910db0f870f8510d90f810f7f0f7d02bf0f7c0f7a02b90f7702b402b20b620f750f730f710f6f02a90f6d0b5b029602940b530b52028d0b4f0f5f0f5d0f590f5706d50f530f500f4e0f4c028902860f4a0f490f470f450f430f4102830f3f0f3d0b3302750272025c06cf0b1a10b60f2e0f2c0b0d0f280f270f2602530f240f220f200f1e025210b30b060b050b040b030f1a0b020b01024602440243023e023c0f15022f022e0f080f060f050f030f010ad50efe0ad20efd0219109b0acb0efa0ef8109a0ef50ac40ac20214021202100ac0020f0abe0aba0ab80eef020b0209020106c10ab30ab10aaf0aad0aab10920eea0aaa0ee70aa901f901f801f501f30a90073801cc01ca01c801c60a840ed40a810dcd06af06aa10610ed1069d0a7c0a790a770ed006950a740a720a6e0a6d0a6c0a6b0a6a0a680a6601c101c00a630dc70eca0ec90a610dc60ec70ec60a5f0a5d0a5a105c0a570ec10ec001bd0a530a4d01bc01bb0ebe01ba01b70dc50dc40a4601b501b30dc00a420a410a3f06870a3b0a390a330a310a2f01ad01ab0a2d01a601a30a2801a00a22019d0a1c0a0d0720017410150a050a0207fb0db6067a0673066609fb066309fa0eb109f70eaf09f209f009ef0ead09ed09ec09ea09e809e609e409e309e109df09de06490644064309db09d909d509d409d10eaa017009cc09ca09c809c309c109bf09bd0164063809aa09a0099b0ea00998013309950130012f062f062e0987062706250e970e95098309820980097c097a060a060609770975097409720970096e0969096709630961095d0959095509520126012305f9094e094c094a09480946094409350e8d092500d400d300d100d000ce05d505cc05ca05c805c605bf07930fb9079105ab0914058b05890e83057e091108fe08fa08f20088008700860d010083) (by decide +kernel) (by decide +kernel)) (z417Ok.routeTo (v:=(q101xRight.drop 0)) (code:=0x0fa60fa40fa30b720fa10f9f0b700f9c02ee02eb02e90f9b10e410e30f980f9610e00f940f920b6d0f9002d302d102cf02c40b6a10dc02c30f880f860f830f820f800f7e10d810d70f7b0f790f7802b502b30f7610d40f740f720f700b5d0f6e0f6c029702950292028e0b51028c0f600b4c0f5a0f5806d610cb0f510f4f0f4d0b3a0b390f4b10c80f480f460f440f4210c70f400f3e0f3c0f3b0b2f025d06d006cd06cb0f2f0f2d0f2a0f290b0b0b0a0b090f250f230f210f1f0b080f1d0b07024d0f1c024c0f1b0f190f18024702450f17023f0b000f1610ac0af510a10f07109f0f040f020f000eff0ad30acf0ace06c306c20efb0ef90ef70ac502170ac30215021302110ac10ef40abf0ef20ab90ef00ab50ab402020dd70eed0ab20ab00aae0aac0eec0eeb0ee90ee80ee60dd60dd501f60ee4073b0a8601cd01cb01c901c710620ed50a8206b207ac07ab06a50ed20a7d07aa0a7a0a780a7606960a750a730ece105e0ecd0ecc0ecb0a690a670a650a64069106900a62105d068b068a0ec80a600ec50a5e0ec40ec30ec20a560a550ebf0a540a4e0a4c0a4b0a4a0a490a480a4701b60ebd0a440a4301b00689105a0a4006880a3c0a3a0a340a320a300ebb01ac0a2e0eba0a2a0a2901a107220a1e10330a0e0a0b0a0710160a06071709fc067d07a406740db106650664065a09f90eb009f3064f09f1064c0eae09ee064b09eb09e909e709e50eac09e209e00eab064a09dd07a1064209da09d6063f09d209d009ce09cd09cb09c909c409c209c009be09ba063909ab0ea4099c0ea1063209960e9f099109900129079b079a06280626098609840e940e930981097d097b0798060706040976060309730971096f096a096809640962095e095a095609530951095005fa094f094d094b0949094709450936093209260924092300d209220921091d05cd05cb05c905c705c007940d4d07920d4c0915058c058a0912057f057808ff08fb055f008908f108f0055e0d00) (by decide +kernel) (by decide +kernel))
def z441 : Cubes := (q110xInput.drop 171)
theorem z441Ok : Cover pMidSix .small 341 z441 :=
  (q110xDone.slice (offset:=171) (m:=341) (by decide +kernel)).apply (z417Ok.routeTo (v:=(q110xLeft.drop 171)) (code:=0x0ecf0a710a700a6f0dc80a5b0a580a510a4f0dc10a3d01af01ae0a370a3501aa01a9072910571056105510531051104f104b019f072710491048104710451043103f0a21103a1036019c10320a18067e1030102f102d01971029102501940a12102301930a0c0184017a10180db807110710070f070e017310140eb21013101209f509f409d70daf0da409c7016d016c016a016909b910071004100009b80ffa09b609b409b20ff60ff509af015f0ff009ad06f9015b06f8015a014e09a309a1099d014201390fe10fdf07e007df07de07dd0d91098f098e07dc07db07d806f00d8f09850e96097f097e097909780d88096b09660965095f01280127095705e605e4094309420fd80fd50fce06e50940010700fc00f700f40fc2093a00f000ef00ee093300ea00e200e100de092d00dd092a09280920091f091c091b091a0917091600c200bb00b5090e00b4090a00ad090108fc00960095009208f800910090008d008c0e7b0ceb007a007900760075055305510e780524006a006908da005e005d005c08d808d700580057005400530051004900480045004404e504dc04da04d908c604c90e6e0c5900390c4b0c4a0c4400310c41047c08b808b7002d002c002500240020001f08ac0c2a046b046a0e6908a708a3045e08a108a0001d0c140c130c110fb10c0e0c0c0c0b043a0439089a0426042508980420041f041c041900180017001400120011040700080007000203ed03e003d6087f087903ce03cc0bd203c703c603c008730001000003bb0bce086e07ef07ee0bc907ed07ec07eb07ea07e80862085f03a1039f039e039c039b085c0bb90bb70390038f07e607d107d007cf07ce07cd0bad084808470ba50ba4036e084103580b9b034f03450b90034203410340033e033103300326032508240309030803070306030503040b8207b8030207b50813080e) (by decide +kernel) (by decide +kernel)) (z417Ok.routeTo (v:=(q110xRight.drop 171)) (code:=0x06990694069306920dc90a5c0a590a520a500a450dbe0ebc0a380dbd0a360a2c0a2b068210580a270a25105410521050104c0a240681104a07240a231046104410400721103b10370a1d0a1b0a19067f10310a17102e0a15102a10260a1410240a110a100dba0a0a0a090a080db90a010a0009ff09fe09fd066e07a2065309f809f6065009d809d309cf0d9e09c609c50ea609bb070410081005100107000ffb09b709b509b30ff709b10ff409ae0ff10fed09a909a809a709a609a509a409a2099e099a013a0fe20fe00d96099307f707f607a00d9007f507f407f307f2098a079906180617060e060d06090608096d096c060106000960095c095b095805e705e506ea011f0fd90fd60fcf094106e2093f00fd093d093c0fc30fc100f10938093709340931092f092e05d70fbf092c092b092907970796079505ad05ac05950594057400bc0565090f090d090b00ae090208fd08f90d140d130d1208f70d1108f408f307900cec08ed08ec08eb08ea08e80552078d08e608de08dd08db08d90c910c9004ef04ee08d60c820c810c800c7e08d208d108cf08ce08cc08ca08c908c807880c750c5b0c5a0c580e6c078507840c42078308b90475047408b508b408b008af08ae08ad078107800c290c28077e08a80465045f045d077d001e0c15089e0c120c0f077c077b077a0c0a0c0907770c070c06077308970c040c030c000890088f088e088c088b04080be60be5088a0be20be10bde0770087a0e580877076e0bd10bd003c108740872087103bc0870086f086d086c0bca086b086a08690bc80867076d076b0e4f0bbf0bbe0bbd0bbc0769085b0bb80e480bb60857085608550e45085308520bae0ba70ba6076407630e3d07620b9e075f0b980b91075c0b8e0b8d083a033f0b8a0831082e082d0759081f0b860fad0b850fac0b840b830faa0b7e0b7d07540752) (by decide +kernel) (by decide +kernel))
def z442 : Cubes := (q111xInput.drop 0)
theorem z442Ok : Cover pMidSix .small 149 z442 :=
  (q111xDone.slice (offset:=0) (m:=149) (by decide +kernel)).apply (z417Ok.routeTo (v:=(q111xLeft.drop 0)) (code:=0x02fd02fb02f602f402f310e502e710e102e502e002df0f8d0e1f0f8c0f8b02c710de0b6902c20b680e1a02c00e1802bd02bc02b60e170e150e130b600b5f10d302a802a702a102a00e0a0f620b4a0e050e040e020b480f5610cc0b450b420e000dfe10ca0dfb0b3f028a0b3b02870b380df70b360df60280027e0277027610c5027010c110bf026c02660b2b026310bc10bb10ba0b170ded0dec0dea0b120b1110b502540b0e0b0c0afe10af0afb02330af7023010aa0226021d10a310a20adf0adc0de210a00ad80ad60de10de00dde021b0ad1109c0ddb0ac90ac70ac60abd0abc020e020d020c10950dd80eee0203108d0aa1108810860a9d108001ed01ea107c01e90a99074210750a971071106f106b106701de0a9301d8072f0ed706b90dcf0a8310600a7e0a7b) (by decide +kernel) (by decide +kernel)) (z417Ok.routeTo (v:=(q111xRight.drop 0)) (code:=0x02fe0b7102f702f50e260e210b6f0b6e02e602e10e2006e002cd02cc02cb02c80e1e0e1d10da0e1c0e1b0b670e1902be0b6602b706dd0e160e140e1210d50b5e0b5c0e1102a210d206dc028f0b4b0e060b490e0310cd06d80b470b460b4306d40dff06d30dfc0b4010c90b3c02880df90df80b370b350b340df50b310b3010c60b2e10c210c010be0b2c10bd02640b200b1e06ce02590b150b140deb0b130de90b1002550b0f10b40aff10b00afc0af910ad0af610ab10a40ae80ae206c906c70add0adb06c50ad90ad70ad4109e0ddf109d0ddd0ad00acd0aca0ac802180dd90ef30abb0ef10ab710960ab602050204108e0aa210891087108410810a9c0a9b107d0a9a107806bd10760a9810721070106c10680a94106401d90a8507ad06ba06b30dce069f0a7f07a9) (by decide +kernel) (by decide +kernel))
def z443 : Cubes := (q119xInput.drop 497)
theorem z443Ok : Cover pMidSix .small 15 z443 :=
  (q119xDone.slice (offset:=497) (m:=15) (by decide +kernel)).apply (z417Ok.routeTo (v:=(q119xLeft.drop 497)) (code:=0x09920e9c0e9b0e9006e806e706e606e406e3010f06e10109093b09390e8f) (by decide +kernel) (by decide +kernel)) (z417Ok.routeTo (v:=(q119xRight.drop 497)) (code:=0x07a707a607a50e9906f306f206f106ef06ee06ed06ec06eb098909880e98) (by decide +kernel) (by decide +kernel))
def z444 : Cubes := (q120xInput.drop 0)
theorem z444Ok : Cover pMidSix .small 141 z444 :=
  (q120xDone.slice (offset:=0) (m:=141) (by decide +kernel)).apply (z417Ok.routeTo (v:=(q120xLeft.drop 0)) (code:=0x02ff02ef0f8a0f8402b80b61029d0b500f5c0e080e070f5b028b0e010b440f540b410dfd0f520b3e0b3d0dfa027f027d02710f3a026d0b2d0f39026902650b1f0df10b1d0b1c0b1b0b190f300b180f2b024f0248023b0f140afd0f130afa0f120f110af80de5022b022802270ae10ae00ade0ada0efc0acc074501fe0aa40ee30aa30aa00ee20a9f0ee10ee00a9e01ee0edf074401ec01eb0ede01e801e207430a960edd0edc074101df0a950edb074001d70ed60a800ed3072a0a260eb90728072607250a200eb70a1f019e0eb60a1a0eb50a160a130a0f0eb40192018f018e018b071f0188071e071d071c0187071b017d07fc0706070307010ea509b006ff06fe06fc06fb06fa015906f706f6014d0135013407f809940e9d) (by decide +kernel) (by decide +kernel)) (z417Ok.routeTo (v:=(q120xRight.drop 0)) (code:=0x030102f00f8f0f8e02d80b6c02d70f6b0f6a0e100e0f0b5a029c0e0e0e0d0f690b590f680f670e0c0b580f66029b029a07510b5702990b560f65075002980f380b2a0b290b280b270b260df20b250b240262026102600f370b230f360b220f350f340b210f33074f025f025e0af40af30f0f0af20af10af0074e021e0aef0f0e0aee0aed0f0d0aec0f0c0aeb0aea074d0f0b0ae9021c074c0ae7074b074a07490f0a0ae60f090ae507480ae40ae3074707460dd00eda0a92073f0a910ed9073e073d073c0ed80a8f0a8e01d20a8d0a8c0a8b0a8a0a890a880a87073a073907370736073507340733073207310730072e072b07ae071a071907180a040a0307160715071407130712070d070c070b070a0709070807fa07f907a8) (by decide +kernel) (by decide +kernel))
def z445 : Cubes := z418.append 215 z419
theorem z445Ok : Cover pMidSix .small 471 z445 :=
  z418Ok.append z419Ok
def z446 : Cubes := z420.append 252 z421
theorem z446Ok : Cover pMidSix .small 270 z446 :=
  z420Ok.append z421Ok
def z447 : Cubes := z422.append 256 z423
theorem z447Ok : Cover pMidSix .small 512 z447 :=
  z422Ok.append z423Ok
def z448 : Cubes := z424.append 256 z425
theorem z448Ok : Cover pMidSix .small 420 z448 :=
  z424Ok.append z425Ok
def z449 : Cubes := z426.append 10 z427
theorem z449Ok : Cover pMidSix .small 104 z449 :=
  z426Ok.append z427Ok
def z450 : Cubes := z428.append 6 z429
theorem z450Ok : Cover pMidSix .small 20 z450 :=
  z428Ok.append z429Ok
def z451 : Cubes := z430.append 90 z431
theorem z451Ok : Cover pMidSix .small 104 z451 :=
  z430Ok.append z431Ok
def z452 : Cubes := z432.append 6 z433
theorem z452Ok : Cover pMidSix .small 14 z452 :=
  z432Ok.append z433Ok
def z453 : Cubes := z434.append 5 z435
theorem z453Ok : Cover pMidSix .small 6 z453 :=
  z434Ok.append z435Ok
def z454 : Cubes := z436.append 96 z437
theorem z454Ok : Cover pMidSix .small 608 z454 :=
  z436Ok.append z437Ok
def z455 : Cubes := z438.append 348 z439
theorem z455Ok : Cover pMidSix .small 547 z455 :=
  z438Ok.append z439Ok
def z456 : Cubes := z440.append 362 z441
theorem z456Ok : Cover pMidSix .small 703 z456 :=
  z440Ok.append z441Ok
def z457 : Cubes := z442.append 149 z443
theorem z457Ok : Cover pMidSix .small 164 z457 :=
  z442Ok.append z443Ok
def z458 : Cubes := z445.append 471 z446
theorem z458Ok : Cover pMidSix .small 741 z458 :=
  z445Ok.append z446Ok
def z459 : Cubes := z447.append 512 z448
theorem z459Ok : Cover pMidSix .small 932 z459 :=
  z447Ok.append z448Ok
def z460 : Cubes := z449.append 104 z450
theorem z460Ok : Cover pMidSix .small 124 z460 :=
  z449Ok.append z450Ok
def z461 : Cubes := z451.append 104 z452
theorem z461Ok : Cover pMidSix .small 118 z461 :=
  z451Ok.append z452Ok
def z462 : Cubes := z453.append 6 z454
theorem z462Ok : Cover pMidSix .small 614 z462 :=
  z453Ok.append z454Ok
def z463 : Cubes := z455.append 547 z456
theorem z463Ok : Cover pMidSix .small 1250 z463 :=
  z455Ok.append z456Ok
def z464 : Cubes := z457.append 164 z444
theorem z464Ok : Cover pMidSix .small 305 z464 :=
  z457Ok.append z444Ok
def z465 : Cubes := z458.append 741 z459
theorem z465Ok : Cover pMidSix .small 1673 z465 :=
  z458Ok.append z459Ok
def z466 : Cubes := z460.append 124 z461
theorem z466Ok : Cover pMidSix .small 242 z466 :=
  z460Ok.append z461Ok
def z467 : Cubes := z462.append 614 z463
theorem z467Ok : Cover pMidSix .small 1864 z467 :=
  z462Ok.append z463Ok
def z468 : Cubes := z465.append 1673 z466
theorem z468Ok : Cover pMidSix .small 1915 z468 :=
  z465Ok.append z466Ok
def z469 : Cubes := z467.append 1864 z464
theorem z469Ok : Cover pMidSix .small 2169 z469 :=
  z467Ok.append z464Ok
def z470 : Cubes := z468.append 1915 z469
theorem z470Ok : Cover pMidSix .small 4084 z470 :=
  z468Ok.append z469Ok
def z471 : Cubes := (q29xInput.drop 252)
theorem z471Ok : Cover pMidSix .small 4 z471 :=
  (q29xDone.slice (a:=252) (m:=4) (by decide +kernel)).cover
def z472 : Cubes := q30xInput
theorem z472Ok : Cover pMidSix .small 256 z472 :=
  q30xDone.cover
def z473 : Cubes := q31xInput
theorem z473Ok : Cover pMidSix .small 256 z473 :=
  q31xDone.cover
def z474 : Cubes := (q32xInput.drop 0)
theorem z474Ok : Cover pMidSix .small 79 z474 :=
  (q32xDone.slice (a:=0) (m:=79) (by decide +kernel)).cover
def z475 : Cubes := (q51xInput.drop 164)
theorem z475Ok : Cover pMidSix .small 92 z475 :=
  (q51xDone.slice (a:=164) (m:=92) (by decide +kernel)).cover
def z476 : Cubes := q52xInput
theorem z476Ok : Cover pMidSix .small 256 z476 :=
  q52xDone.cover
def z477 : Cubes := (q53xInput.drop 0)
theorem z477Ok : Cover pMidSix .small 165 z477 :=
  (q53xDone.slice (a:=0) (m:=165) (by decide +kernel)).cover
def z478 : Cubes := (q69xInput.drop 6)
theorem z478Ok : Cover pMidSix .small 125 z478 :=
  (q69xDone.slice (a:=6) (m:=125) (by decide +kernel)).cover
def z479 : Cubes := (q72xInput.drop 90)
theorem z479Ok : Cover pMidSix .small 77 z479 :=
  (q72xDone.slice (a:=90) (m:=77) (by decide +kernel)).cover
def z480 : Cubes := (q75xInput.drop 6)
theorem z480Ok : Cover pMidSix .small 29 z480 :=
  (q75xDone.slice (a:=6) (m:=29) (by decide +kernel)).cover
def z481 : Cubes := (q76xInput.drop 21)
theorem z481Ok : Cover pMidSix .small 6 z481 :=
  (q76xDone.slice (a:=21) (m:=6) (by decide +kernel)).cover
def z482 : Cubes := (q79xInput.drop 5)
theorem z482Ok : Cover pMidSix .small 3 z482 :=
  (q79xDone.slice (a:=5) (m:=3) (by decide +kernel)).cover
def z483 : Cubes := (q91xInput.drop 348)
theorem z483Ok : Cover pMidSix .small 164 z483 :=
  (q91xDone.slice (offset:=348) (m:=164) (by decide +kernel)).apply (z470Ok.routeTo (v:=(q91xLeft.drop 348)) (code:=0x0bac000a0bab00080dbb000403af03ad03a603a3039f039d039b06b408050ba503950ba20ba00b9f0b9d0b9b0b9a0b99038c03890384037f037b0b960da60da20002000003780377037606b20372036e036c07ef0b920b900b8e07e606ad0b8c0b8b0d9e0b890d9c0d9a035d0b870b830d950353035203510b8006aa03490750074a0b7e06a907610746034707d806a703420b790b78033d0b710b6f07cd06a30b6d03340331032f032c032703240322073f073507330731072f072d0b6807c2031e069d031a0318031503130b670d860b640b63030a072503070b5e07b80b5c069b030102ff02fb02f902f802f7069a071d071c0699071706980b5402f402f002ee02ed02ec07150713071102e602e4077f077e02e0077302dc02d802d6077d077c077b06950d780d760d740b4a070b0708070606930d710d700781070207000b3e06fb06f906f7) (by decide +kernel) (by decide +kernel)) (z470Ok.routeTo (v:=(q91xRight.drop 348)) (code:=0x000c000b081500090dbc000503b003ae03a703a403a0039e039c08070ba60db903960ba30ba10db80b9e0b9c0db40db3038d038a03850380037c0b970b9507650003000103a207f103a10375039a036f036d0ba40db70b910b8f0db20b8d0b980db10db00b8a0d9d0d9b035e0b880d970d960354038303820b940b7f03790751074b0b930b7c0762075f03480b7b07d603430b7a0d8e033e0b720b700d8c0b6e0d89033503320b6a032d03280325032307400736073407320730072e0b6907c3031f031c031b0319031603140d870b660b650d85030b072603080b620b61030e0b5b030c030002fc02fa0309077a072007240723071b07180b580b5502f502f102ef0776077507160714071207ac02e507a707a607740b5002dd02d902d7079a0b4d0b4c0b4b0d790d770d750d73070c0709070707870d720b440782070307010b3f06fc06fa06f8) (by decide +kernel) (by decide +kernel))
def z484 : Cubes := (q92xInput.drop 0)
theorem z484Ok : Cover pMidSix .small 404 z484 :=
  (q92xDone.slice (offset:=0) (m:=404) (by decide +kernel)).apply (z470Ok.routeTo (v:=(q92xLeft.drop 0)) (code:=0x02d002ce02cb02c902c702c102bf02bd0d6d0f570d6c0d6a0d690d670d660f5502b60f5302b402b00d6502a40d600d5e0f500f4f0d5d029d0d5b0f4d0d590b350b340b32029802960d580d560f4b0b310f480b300f3f0b2d0f3e028c0d450f3502840d3b0f3306850d3206830b150b140270026e026c026802660262025d0b110254024f0d1f067c0d07023202300af8021b021a0218021602120210020f020e020c020a0208020602040202020101ff01fe066d06660ced0ceb01ec01e901e701e501e301e101df01d801d601d401d201d001ce01cc01ca01c801c601c401c201b701b301ab0ac50ccf0ccd019f019d019b019901970195065f065e065806540ac3065006ed06480640063e063b01920c9b018b01890c960185017f017d017701730171016f016d016b0169016701650163015f015d015b01590157015501530151014f0a9b014c0143013f013c013a0132012a0e8c0f7a06250623061c061a061706150a7c060e06060120011c05fe05f80110010100fe00fb076c00f600f400f100ee00ec00e900e700e500e30759075805e205d805d605d30e5205cf05ce05c505c405c105bb05b905b005ae05ad05a905a0059c0e42059b059900c90581057900c6057300be00b900b400ae00a800a605690756075500a2009e009c00950754056205600c1909a005550991054d0c0f0540053b05390537053505290523051d051a05170515051305090507008b008900870084008204ef00790077006c0e170e150e1300680065006304e90c0704e80e0f005800560bfe04dc04da0bfc04d70bf90bf704cb04c70053004d04c204b904b204ae04a804a604a404a2049b049704940492004904890e010dfd0dfb0040003c04810bec06d00df20be6047904760be40be00470046d0dee0bd904680466003204630462045d0dea04520450044a04480446044406c704370bd40bd20435042d042c0de9002c00280de80bd00bcf041c04150026001c0de0001a001806c60ddb0bc50850040b04090dd20bc20bc10dcf084404040403040103ff03fc03fa03f803ec03e703e508380dcd0bbd0dcb0bbb0bb703d103ce0dc503cb0bb40bb20bb103c803c40dc003bc03b703b5001103b3000f000d) (by decide +kernel) (by decide +kernel)) (z470Ok.routeTo (v:=(q92xRight.drop 0)) (code:=0x02d102cf02cc02ca02c802c202c002be0b3b02cd0ff30d6b0f560d680b3a02b802b70f5402b502b10ff202a50d610d5f0f51029f0b36029e0d5c0f4e0d5a029c02990b3302aa02970d640d570d630295029402930f400290028e028d0d46028602850d3c0d3a0f2c06840f28027702870271026f026d026902670263025e028202550250024e067d0fca023302310226024d024c0219021702130211024b024a020d020b0209020702050203024902000b07066e06670d040cec022e01ea01e801e601e401e201e001d901d701d501d301d101cf01cd01cb01c901c701c501c3022301b401ac0ac60cd00cce01a0019e019c019a01980196066006690659065506680651064b06490ab7063f0ab301930c9c018c018a0c9701860180017e0178017401720170016e016c016a0168016601640160015e015c015a0158015601540152015001af014d01440140013d013b0133012b0126077206260624061d061b061806160a7d060f06070121011d05ff05f90111010200ff00fc076d00f700f500f200ef00ed00ea00e800e600e40a350a3405e305d905d7060b05d205d00a2e05c60c3b05c205bc0c2a05b105af05ec05aa05eb059d0e4305ea059a00ca058200c800c7057400bf010000fd00af00fa00a700a40757075e00a300e2009d0096075c09a709a50c1a0c16099f099209900c100541096d053a05380536052a0524051e051b051805160514050a0508008c008a00880085008304f0007a0078006d0e180e160e140069006600640c090c080e100c03005900570bff090d04db04d904d80bfa0bf804cc04c80054004e04c304ba08db04af04a904a704a504a3049c049804950493004a048a0e020dfe0dfc0041003d0bee0bed0bfb0e070be704c904770be50be104c4046e0def0ded0469046700330bf104bb08d7045904a1045104a0044904470445044304380bef0bd30490042e04850dfa003b002904200bd10de7041d04160027001d0bcb001b00190df10ddc0bc60dd8040c040a0dd30dd10dd00bc00014040508430402040003fd03fb03f903ed03e803e60bbf0dce0bbe0dcc0bbc0bb803d203cf0dc603cc0dc40bb30dc303c903c50baf03bd03b80013001203b40010000e) (by decide +kernel) (by decide +kernel))
def z485 : Cubes := (q101xInput.drop 362)
theorem z485Ok : Cover pMidSix .small 150 z485 :=
  (q101xDone.slice (offset:=362) (m:=150) (by decide +kernel)).apply (z470Ok.routeTo (v:=(q101xLeft.drop 362)) (code:=0x03f2084003ee03e9083603df03dd083303da0bba03d803d60dca0dc703d003c703c00bb008270dc10dbe0dbd081a00070dba08110810080d03b10ba8080a03a5080803990394080107ff07fb07f7038b0daf07f407f307f20dac0dab0da90da707660da3076403730370036b03690368036406ae07e707e507e4036207e0035a0d980b840350034f034d07da034a07d90d920752074e074c0d9007480747074407d7034407d40b7607ce033a03390d8a0338033606a10330032907420741073d073b07390737069f07c0031d07be03110310030d072b0729072703040d830d810d80030202fe077807190b5607af02f202eb02e902e7070f070d0d7d07ab07a907a402de07a207a00b4e02da079c079b0d7a079707950b4707900b46078d070a078b07890788078406fd0d6e) (by decide +kernel) (by decide +kernel)) (z470Ok.routeTo (v:=(q101xRight.drop 362)) (code:=0x03f303f1083c03ea03e103e0083403dc03db083203d903d70bb90bb5082e082b03c103bf03be0dc20dbf03b6081b081408120baa03b2080e06b703a903a806b6080906b508040db6080007fc07f807f603810dae037e037d0dad037a0daa0da80da50da40da10374037107f0036a07ee07e806af0da006ac0d9f07e2035c035b0b860b8507dc07db034e034c034b0d940d930753074f074d0d910749076007450346034507d507cf0b74033b06a50d8b07cc07cb06a20b6b07c807430320073e073c073a073806a007c107bf031707bc07bb07b9072c072a072803050b5d0d820b5a03030d7f0779071a0b5707b007ae07ad02ea02e80710070e0d7e0b5302e207a502df07a307a10b4f02db079d02d307990798079607920791078f078e0b45078c078a06940d6f06fe0b3d) (by decide +kernel) (by decide +kernel))
def z486 : Cubes := (q102xInput.drop 0)
theorem z486Ok : Cover pMidSix .small 329 z486 :=
  (q102xDone.slice (offset:=0) (m:=329) (by decide +kernel)).apply (z470Ok.routeTo (v:=(q102xLeft.drop 0)) (code:=0x02c502c302bb02b902ae02ac02a802a60d620f52029a0f490b2b0b220b210f320fec0b1d0f270fe2027502720f190264025c06810f0f0d1e0f0e0b0b02470f0d0b080f0c0d1c0f0a0d1b0241023f023d0b02022d022b021f021e0214067906760ef801fd0ee90af00aef01fa0ee60ee401f801f701f501f301f201f00ee00ae80ae701dd0ae201bc01bb01ba01b80fa10ace0f9b01ae01ad01a501a301a10ec9065c065a06560ac0064a0abe06470abc063c0ab60ec20cbf06390ec00cb601940aaf0cb00c9e01910190018e018d0aaa0eb80eb60eb2018401830ead0eab0ea60ea40aa20a950a920f810a900f7f0f7d01420139013401270c7c062806270c7b0a84061e0c7a0a810e860a7e0e850610060d0a7b0a770c710c700c6e0c6c0c640c620a710a6b06040e7b0e79011b011a0f730f720f700a500a4f010e0e5e0f6a0a4100f80a3e07700f670f650e5a0e590e58075d0c480e570e55075b075a0a370a3605e50c4605e105dc05da0c4405d40a2f0a2c0c430e500e4e05c90a2305c70e4c0e480e4500da0a1505bd0a1305b405b20a010f5f0f5e09f200d109e200bc0e2e09b809b600a100a00e2809ae009a0098009705670565056309a4055d0c180c17055709a109990998054e0e240c150c120e22054605340963096204f4007e0e110060005f0c040e0d0e0b04e7091004e404e2090f090e04dd06d5090a0bf60bf408fb08f9005200510e0504c004be06d20bf008d808d0004b08cd0e0404870dff0df80df6048308b8047f08b708b50be20475047108a70bdd00350034046408920bd80bd706cb0888088706c8087f043c087b042a087308720425086f086e002f04170de50de300220021001e085b085a0de100170dde04120411040f040d06c208530dd5001600150845040606bc03f4) (by decide +kernel) (by decide +kernel)) (z470Ok.routeTo (v:=(q102xRight.drop 0)) (code:=0x02c602c402bc02ba02af02ad02a902a70b380b37029b0f4a0b2c0b2306870b200b1f0b1e0d310f26027602730f1a02650b0f06820b0c067f067e0248067b0b0a0b090b06067a0f0b0f0902420240023e023c0afc022c06f506f4021506f30677067206f20af20fb701fc01fb0ee70ee50aed0ce301f601f40aec01f10ee106630fb60ae40ae30ad40ad30ad20ad10ed10ed00f9c0ac90ac806ef01a401a20ac4065d065b06570cc90cc80abf0cc70abd06ea0ec30ab4063a06e90ec10cb70ab10ab00cb10c9f0aae0c9d0c980aab0c930aa90eb70eb30c8a0aa60eae0eac0f920ea5062a0f840a930f820a910f800f7e0a8f0a8c0a8b0128062906e80a8506e706e6061f06190a82061406e5061106e40c77060c060a0c720a730c6f0c6d060906e206080a6c06050e7c0e7a0c530a620f740a510f710f6f0f6e010f0e5f0f6b0c4d0a400a3f0f690f680f660e5b00e100e0076b00df0f640e56076807670a380e540c4706e106e005dd05db05d506de05d10a2d05cd0e510e4f05ca05c80c3c0e4d0e490e4600db05bf05be05b805b505b30598058709f409f300d2057a09cc0e2f09b909b70c1d09b509b10e2709ab09a909a8056805660564055f055e055c055b0558055605510550054f0e2506db0c130e2306da06d90504008604f5007f0e120c0609300c050e0e0e0c091204e604e504e304e004df04de06d60e0808fe0bf508fc08fa08f708f60e0604c104bf06d304b104b00491048f048c048b04880e000df90df706d1048204800bea047d08af0bdf0472046b046a08950894046508930dec0deb06cc045f045e06c9043e043d0436042b04280427042604240423042104180de60de40bce085e001f041404130de20ddf0bca0ddd0bc70dda040e06c30dd9084d0dd40bc3040706be06bd06bb) (by decide +kernel) (by decide +kernel))
def z487 : Cubes := (q111xInput.drop 149)
theorem z487Ok : Cover pMidSix .small 363 z487 :=
  (q111xDone.slice (offset:=149) (m:=363) (by decide +kernel)).apply (z470Ok.routeTo (v:=(q111xLeft.drop 149)) (code:=0x05480c0c097409720970096e05440542053e053c05320530052e052c00940092052705250521051f0e2105190511050f050e050d050c050b00910967008f008d096509640502050009610960095e0e1e095c0e1d095904fc04fa04f904f70957095504f20e1c04ed095309510e1b094f00810080094b007d007c007b0076007400730072094509430071006f006e0940093e0e19093d006b093a006a093700670061093409330931092e092c092a005e0927092509230922005d09200c00091d091b005c0918005b0915005a005509110e0a0e09090b04d604d404d304d204d104cf090404ce0902090008ff08fd08f808f408f208f108f008ee08ec08ea08e808e608e408e200500bf2004f004c04bc04b704b504b404b308d904ac04aa049f049e08d3049d0499049600480047048d00450e0308cb08c908c708c508c3004400430042003f003e003a08bb003900380df5047e0be90df40df3047c08b1047a04780df00474047308ac0bde08ab08aa08a808a508a30bdc08a0089e089c089a08980bdb003700360890088e088c088b088a04600886045c045a0458045704550453044e044d044b044104400880043b0439087c04340432043104300876042f0874087000310030002d002a041f041e0869041b04190866086408620025002400230bcd00200859085708550bc90bc804100851084f084e0dd70dd6084c084a08480846084203f603f5083f03f003ef03eb03e403e303e203de03d503d40dc90dc803d303cd03ca03c603c303c20825082303ba082208210820081e081c081808160006080f03ac03ab03aa0398039703930392039103900db5038f038e0387038607ed0367036607ea036503630361035f03590d990357035603550b8107630d8f0341034007d0033f0b75033c0d8d03370333032e032a032607c503210d880312030f0b5f03060d8407b502fd02f607220721071f071e02f302e30b520d7c0d7b02e102d502d407930b48070507040b420b4106ff) (by decide +kernel) (by decide +kernel)) (z470Ok.routeTo (v:=(q111xRight.drop 149)) (code:=0x09760547097509730971096f05450543053f053d05330531052f052d052b00930528052605220520051c096c05120510096b096a09690968050605050090008e09660e200503050104ff0e1f095f04fe095d095b095a04fd04fb095804f804f6095604f304f104ee0954095204ec0950094e094d094c094a04eb094909480075094709460e1a09440942007009410c0b093f04ea0c0a093c093b0939093809360062093506d80932092f092d092b09290928092609240c020c010921091f091e091c091a0919091709160914091306d70bfd04e1090c090904d509080907090604d00905090304cd090104ca04c606d408f508f304c50bf308ef08ed08eb08e908e708e508e308e108e008df08de04bd04b804b608dd08dc08da04ad04ab08d608d508d408d2049a08d108cf08ce048e004608cc048608ca08c808c608c408c208c108c008bf08be08bd08bc08ba08b90beb08b606cf0be808b408b308b2047b08b00be308ae08ad06ce06cd046f046c08a908a608a408a208a1089f089d089b089908970bda08960891088f088d0bd60461088906ca0885045b0884088304560454044f0882044c044208810bd5087e043a087d087a04330879087808770875042908710422086d002e002b086c086b086a0868041a08670865086308610860085f085d085c0bcc0858085606c506c40854085204080bc406c106c006bf084b0849084703fe03f7084106ba083e083d083b083a083908370835083108300bb606b9082f082d082c082a082908280826082403bb0bae03b90bad081f081d08190817081306b8080c080b0ba90ba708060803080207fe07fd06b307fa07f9038807f506b107ec07eb06b007e907e307e1036007df06ab035807de07dd0b820b7d06a807d307d207d10b7706a60b7306a40b6c07ca07c9032b07c707c607c4069e07bd07ba0b6007b7069c07b60b590777078007b407b307b207b107aa07a8069706960b51079f079e07940b49078607850b4307830b40) (by decide +kernel) (by decide +kernel))
def z488 : Cubes := q112xInput
theorem z488Ok : Cover pMidSix .small 512 z488 :=
  q112xDone.apply (z470Ok.routeTo (v:=q112xLeft) (code:=0x0fd5025702560f100fd40fd20fd00fcf0fcd0f080f060fcc0f040d170d150d130d1102460b05024402430d0e0d0c0d0b0b030d08023b0b01023902380fc902360235022f0fc80f020f010fc40f000afd0eff0efe0d000fc00afa022a022802270af9021c0af70efa0fbd0af60fbc0cff0af50ef70ef60fba0ef30cfc0cfa0ef20ef00eef0af40eed0cf6066b0af30fb90fb80cf50cf30eea0cf10cf00cee0ce90ee801f90ce60ce50ce40aea01ee01ed01eb0ce00cde0cdc0cda0cd80ae601de0cd50ae00adf01db01da0fb50fb30edf0ede0fb10ada0fae0edd0ad90fac0ad80faa01c10fa801c00ad601bf0ad50fa601bd01b601b50fa40ed30ed20fa20fa00f9f0ece0acc01b201b10aca01b001a80ec806520ac20f9a064d0ec70ccb0cca06450cc6064206410f990cc50ec50ec40cc40cc30cc20cc00cbd0ebe0cbb0cb90ab20cb40cb20cae0cac0caa0ca90ebc0ca60ca40ebb0ca20ca00c9a0c99018f0c940c910eb40c8f0c8d01880c8b01870181017c0aa5017a0179017501610aa40f970eb00f960aa30ea9063506330631062f0f940ea7062c0f930aa10aa00a9f0a9e0f900e9f0f8e014e0e9e0a9c0f8c0f8b0e9a0f8a0e970a990a980e940e930e910f870e90014b01490a960148014701460a8e013e013801360a8a01310a880130012e012c0c7f0c7d06210620061306120c780a790c760a750c750c740e820c730c6a0a720c670c650c630c600c5f0c5e0c5d0c5c0a6d0a690c5b01230c590a660e7d0c560c540122011f011e0602060005fc0a610f7905f605f405f205f005ee0a5f0a5e0f780a5c0f770e7705e70a5b0a5a0a590a580a570e710f760e6f0f750e6c0a540a530a52011601140a4d01130112010d010b0e630a4a0e620a48010a01080a460107010601040a4201030c4b0e5d0e5c00f30c4900f000eb0a3a0a390a3305e00a3105de0c4505cc05cb0a280a260a240c410c3f0c3d0a220c390c380c360a200c350a1d0e4a0c330c310c300e440a1c0c2c00de0a190a1700dd00dc05ba0a1105b70c290a0e0a0c0a0a0c280c260a080a070a050a0300d905ab05a705a505a305a1059e05960594059205900e4109ff09fe0e4009fd0e3f058a09fb09fa09f909f709f609f50f620f6000d800d700d600d500d400d30f5d09e90f5c09e700d000ce00cd00cc09e400cb05850583057f057d057b00c400c3057705750571056f056d09e009de09dc09db00c200c009d909d809d709d50e3609d30e3400bd0e3209d109d009ce09cd0e3000bb00ba00b800b600b500b30e2d0e2c09c50e2b09c309c209c000b200b100b009bc00ad00ab00a909ba0c1e0c1c009f009b09af09ac00990c1b09a6055a055905540553099b05520e26099709950993098e098c098b09890987098509830981054c097e097d0c0e054a0c0d09790977) (by decide +kernel) (by decide +kernel)) (z470Ok.routeTo (v:=q112xRight) (code:=0x0f1202580f1106800b0d0fd30fd10d1d0fce0d1a0f070f050d190d180d160d140d120d100d0f02450fcb0b040d0d06f60d0a0d090d060d05023a0d030d0202370b000aff0f030fc70fc60fc50fc30afe0fc20fc10d010efd0afb0fbf02290fbe0efc021d067806750ef906740673067106700fbb0cfe0ef50ef40cfd0cfb066f0ef10cf90cf80eee0cf7066c066a06650eec06640cf40eeb0cf20af10cef0cea0ce80aee0ce70ee30ee20aeb01ef0ce20ae90ce10cdf0cdd0cdb0cd90cd70ae50cd60ae10cd301dc0ade0add0fb40adc0adb0fb20fb00faf0fad0edc0edb0fab0eda0fa90ad70ed80ed70ed60fa70ed501be0fa50ad006620ed40acf0fa30ecf0acd0f9e0f9d0ecd0acb0ecc0ecb0ac706ee0653064f0ac1064e064c0ccc0ec60646064406430abb0aba0f980ab90ab806ec06eb0ab50cc10cbe0ebf0cbc0cba0cb80cb50cb30caf0cad0cab0ebd0ca80ca70ca50ca30eba0ca10aad0eb90aac0c950c920eb50c900c8e0c8c0aa80aa701820c890c88017b0c8701760162063806370eb10eaf0f950eaa0636063406320630062e0ea8062d062b0ea30ea20ea10ea00f910f8f0a9d0c850f8d0c840e9d0e9c0e9b0e990e980a9a0e960e950f890e920f880c830f86014a0a970f850f830a940f7c0a8d0f7b01370e8e0a890e8d0c81012f012d0c800a8606220a830a800a7f0c790a7a0a780a760e840e830a740e810c6b0c690c680c6606e30c610e800a700e7f0a6f0a6e0a6a0e7e0a680c5a0a670c580c570c550a650a640a630603060105fd05fb05fa05f705f505f305f105ef0a600e7805ed0a5d05e90c5205e805e60e760e750e740e730e720e700a560e6e0e6d0a550e6b0e6a0a4e01150f6d0a4c0f6c0a4b010c0e640c500a490c4f0a4701090e610a450a4401050a430e600c4c076f076e0c4a0a3d0a3c0a3b076a076905e40a3205df0a3006df0a2b0a2a0a290a270a250c420c400c3e05c30c3a05c00c370a210a1f0a1e0e4b0c340c320e470c2f0c2e0c2d0a1b0a1a0a180a160c2b0a140a120a1005b60a0f0a0d0a0b0a090c270c250c240a060a040a0205ac05a805a605a405a2059f0597059505930591058f0a00058e058d058c09fc058b05890e3e0f6309f80e3d0588068b0f6109f109f009ef09ee09ed09ec09eb09ea0e3b09e809e600cf0f5b09e50e3a09e3058605840580057e057c00c509e10578057605720570056e056c09df09dd0e3909da00c10e380e370f5a09d609d40e350f590e330f5809d20c2309cf0e310c2209cb09ca09c900b709c809c7056b056a09c609c40e2a0e2909c109bf09be09bd0c210c2000ac00aa09bb0c1f09b409b309b209b009ad09aa06dd056109a309a2099e099d099c099a06dc0c1409960994098f098d0c11098a09880986098409820980097f054b097c097b0549097a0978) (by decide +kernel) (by decide +kernel))
def z489 : Cubes := (q113xInput.drop 0)
theorem z489Ok : Cover pMidSix .small 83 z489 :=
  (q113xDone.slice (offset:=0) (m:=83) (by decide +kernel)).apply (z470Ok.routeTo (v:=(q113xLeft.drop 0)) (code:=0x02d202b202a202a00f470ff10d530d510f450ff00b2e0f420d4e0d4d0d4b0d490291028f0fef0d440b280f3c0fee0f390d420d400d3f028b0f360b26028902880b2402830d380d360d350f310fea0fe80f300f2e0f2d0fe70f2a0fe50fe40fe30fe10f230fdf0fde0f220d2d0280027e027d027b0f200d290d270d260b180d25027a02790fdd0f1b02780b160d21026b026a02600fdb025f0b100fd90f150f14025b025a0259) (by decide +kernel) (by decide +kernel)) (z470Ok.routeTo (v:=(q113xRight.drop 0)) (code:=0x0b3c02b302a302a10d550b2f0d540d520f460d500f440f430d4f0f410d4c0d4a02920d480d470b2a0b290b270f3b0f3a0d430d410f380f370d3e0d3d028a0b250f340fed0d390d370b1c0b1b0feb0fe90b1a0f2f0d340d330f2b0fe60b190f290f250f240fe00d300d2f0d2e0f21027f0d2c027c0d2b0d2a0d280f1f0f1e0f1d0b170f1c0d240d230fdc0d220b130b120d2002610f180f170fda0f160fd80fd70fd60b0e0f13) (by decide +kernel) (by decide +kernel))
def z490 : Cubes := (q120xInput.drop 141)
theorem z490Ok : Cover pMidSix .small 37 z490 :=
  (q120xDone.slice (offset:=141) (m:=37) (by decide +kernel)).apply (z470Ok.routeTo (v:=(q120xLeft.drop 141)) (code:=0x02ab0f3d068602740234022502240cd40ed901b901aa063d0c860c8201450e8f0141013501290a8707710c510e690e680e670e660119011801170e6500f90c4e068a0e3c068900a5043f) (by decide +kernel) (by decide +kernel)) (z470Ok.routeTo (v:=(q120xRight.drop 141)) (code:=0x0b390f4c0688028102530252025102220efb0221022006610cd20cd101a90eca069201a701a606f106f00c7e0e8b0e8a0e890e8806910690068f0e8701250124068e0e53068d068c0484) (by decide +kernel) (by decide +kernel))
def z491 : Cubes := z471.append 4 z472
theorem z491Ok : Cover pMidSix .small 260 z491 :=
  z471Ok.append z472Ok
def z492 : Cubes := z473.append 256 z474
theorem z492Ok : Cover pMidSix .small 335 z492 :=
  z473Ok.append z474Ok
def z493 : Cubes := z475.append 92 z476
theorem z493Ok : Cover pMidSix .small 348 z493 :=
  z475Ok.append z476Ok
def z494 : Cubes := z477.append 165 z478
theorem z494Ok : Cover pMidSix .small 290 z494 :=
  z477Ok.append z478Ok
def z495 : Cubes := z479.append 77 z480
theorem z495Ok : Cover pMidSix .small 106 z495 :=
  z479Ok.append z480Ok
def z496 : Cubes := z481.append 6 z482
theorem z496Ok : Cover pMidSix .small 9 z496 :=
  z481Ok.append z482Ok
def z497 : Cubes := z483.append 164 z484
theorem z497Ok : Cover pMidSix .small 568 z497 :=
  z483Ok.append z484Ok
def z498 : Cubes := z485.append 150 z486
theorem z498Ok : Cover pMidSix .small 479 z498 :=
  z485Ok.append z486Ok
def z499 : Cubes := z487.append 363 z488
theorem z499Ok : Cover pMidSix .small 875 z499 :=
  z487Ok.append z488Ok
def z500 : Cubes := z489.append 83 z490
theorem z500Ok : Cover pMidSix .small 120 z500 :=
  z489Ok.append z490Ok
def z501 : Cubes := z491.append 260 z492
theorem z501Ok : Cover pMidSix .small 595 z501 :=
  z491Ok.append z492Ok
def z502 : Cubes := z493.append 348 z494
theorem z502Ok : Cover pMidSix .small 638 z502 :=
  z493Ok.append z494Ok
def z503 : Cubes := z495.append 106 z496
theorem z503Ok : Cover pMidSix .small 115 z503 :=
  z495Ok.append z496Ok
def z504 : Cubes := z497.append 568 z498
theorem z504Ok : Cover pMidSix .small 1047 z504 :=
  z497Ok.append z498Ok
def z505 : Cubes := z499.append 875 z500
theorem z505Ok : Cover pMidSix .small 995 z505 :=
  z499Ok.append z500Ok
def z506 : Cubes := z501.append 595 z502
theorem z506Ok : Cover pMidSix .small 1233 z506 :=
  z501Ok.append z502Ok
def z507 : Cubes := z503.append 115 z504
theorem z507Ok : Cover pMidSix .small 1162 z507 :=
  z503Ok.append z504Ok
def z508 : Cubes := z506.append 1233 z507
theorem z508Ok : Cover pMidSix .small 2395 z508 :=
  z506Ok.append z507Ok
def z509 : Cubes := z508.append 2395 z505
theorem z509Ok : Cover pMidSix .small 3390 z509 :=
  z508Ok.append z505Ok
def z510 : Cubes := (q32xInput.drop 79)
theorem z510Ok : Cover pMidSix .small 177 z510 :=
  (q32xDone.slice (a:=79) (m:=177) (by decide +kernel)).cover
def z511 : Cubes := q33xInput
theorem z511Ok : Cover pMidSix .small 256 z511 :=
  q33xDone.cover
def z512 : Cubes := (q34xInput.drop 0)
theorem z512Ok : Cover pMidSix .small 29 z512 :=
  (q34xDone.slice (a:=0) (m:=29) (by decide +kernel)).cover
def z513 : Cubes := (q53xInput.drop 165)
theorem z513Ok : Cover pMidSix .small 91 z513 :=
  (q53xDone.slice (a:=165) (m:=91) (by decide +kernel)).cover
def z514 : Cubes := (q54xInput.drop 0)
theorem z514Ok : Cover pMidSix .small 133 z514 :=
  (q54xDone.slice (a:=0) (m:=133) (by decide +kernel)).cover
def z515 : Cubes := (q69xInput.drop 131)
theorem z515Ok : Cover pMidSix .small 112 z515 :=
  (q69xDone.slice (a:=131) (m:=112) (by decide +kernel)).cover
def z516 : Cubes := (q72xInput.drop 167)
theorem z516Ok : Cover pMidSix .small 50 z516 :=
  (q72xDone.slice (a:=167) (m:=50) (by decide +kernel)).cover
def z517 : Cubes := (q75xInput.drop 35)
theorem z517Ok : Cover pMidSix .small 22 z517 :=
  (q75xDone.slice (a:=35) (m:=22) (by decide +kernel)).cover
def z518 : Cubes := (q76xInput.drop 27)
theorem z518Ok : Cover pMidSix .small 4 z518 :=
  (q76xDone.slice (a:=27) (m:=4) (by decide +kernel)).cover
def z519 : Cubes := (q79xInput.drop 8)
theorem z519Ok : Cover pMidSix .small 1 z519 :=
  (q79xDone.slice (a:=8) (m:=1) (by decide +kernel)).cover
def z520 : Cubes := (q92xInput.drop 404)
theorem z520Ok : Cover pMidSix .small 108 z520 :=
  (q92xDone.slice (offset:=404) (m:=108) (by decide +kernel)).apply (z509Ok.routeTo (v:=(q92xLeft.drop 404)) (code:=0x032b07f30322047f05d505d3031c0313030903070000047b02ff02f802f102ed047407d207d002dd02d702d502d202cf02ce07c702cc02ca051007c405a3047102c007c0046b098007bb059802b8059302b402a802a7050d02a502a3050a050807b207b10507058c058b04ff04fd04f704f5029b0299029602920290028602820280057d07a707a607a5057c04ef027e07a407a3046407a102750463096f026f026e0462053d053c079e096e04e4056a056802620542054104e304e104dd07930791055d0790045b045a04550454054f077e054a04d4077c) (by decide +kernel) (by decide +kernel)) (z509Ok.routeTo (v:=(q92xRight.drop 404)) (code:=0x032c07f4032307f005d605d4031d0314030a03080001030405c302f902f202ee05b907d307d102de030b02d602d302d005a9052502cd02cb07c6098507c305c202c107c1059f07be07bc07ba02db02b602b502a902c7050f054002a4050b050907c2051f050e05050504050004fe04f804f6029c029a029702930291028702830281027f04f404f304f204f104f0029409710973057707a2028b0575079f02850284026d05720571026804ee04e5079c079a026305640563056204e204de079409640260025f055a055904e004df04da095d095c04d50547) (by decide +kernel) (by decide +kernel))
def z521 : Cubes := (q93xInput.drop 0)
theorem z521Ok : Cover pMidSix .small 391 z521 :=
  (q93xDone.slice (offset:=0) (m:=391) (by decide +kernel)).apply (z509Ok.routeTo (v:=(q93xLeft.drop 0)) (code:=0x024809590775095809570240023e023c023809550767095307660234023109510950022d022b07580756094f0d130d110d0f0d0d0d0b0d090d06021d02170215074a094d0451094c094b0cf604cd0d3b0cf30cf20cf10cf00cef0cee0ced09470ce40ce30ce20ce10ce00cdf0cdd0cdb0cd90cd70cd50cd302040d3a01ff07430cd207410cd00740073f094301fa0ccf01f80cce0ccd073d0cc50cc301f001ed01eb01e901e701e301e101dd01d701d301cf04cc0447093c093a093809360cb30cb10cae0cac0caa0ca90ca70ca50d3901c801c601c30ca401c001be01bc01ba01b801b601b401b201ae01aa01a801a601a40c95019f0d38019c0d370199019401930191018f018e018b0189044404420440092b043d04380c8d0436043404300925071f0c75092409210920091e091d0185091c0c6e0c6d071d071c071b071a0719017a0178017707120711016301620160015c015a09150d34014f014801430705013e013c0704013b0702070104c409060d320902090108fe08fd08fc0c2408fb06f408fa0c2208f808f60c170c1601350c0b0c090130012e0124012206d8011706d70116011108e006d3010d010b01040102010000fe00fc08df06d108dd08db06ce08d806ca04bc08d308ce08cc08ca06c700f400eb00e706c000e400df00dd00da08bc00d408b406bc051c08aa051b08a808a504b408a306ae08a2089d0895041b0892069e041900b500b100a300a1009f009e009c0519009200900ae5008d008b008a051705150513040904070405087e087c04ad087a08780686087504ab087203fd03fb067f03f4008503eb03e903e603de0081007800740071006d006800660060005e005c06650a740a730a7204a80661005400520861085f03da0656085603d4085003cb03c303c103bd03b903b8003e0a1e003408450a1d0a1b08420841049a0032002f083803a2039808320396038f038c002a002800260380037a0023001f0019081f09ce081d081b037803740816060a00150370036f048a0364080c0809080609b503580354034c03480345034403430341033f033700110331000c05e6000a05e20005032d) (by decide +kernel) (by decide +kernel)) (z509Ok.routeTo (v:=(q93xRight.drop 0)) (code:=0x0249095a07760774024b0241023f023d023909560d3d095402360235023209520230022e022c0759075707550d140d120d100d0e0d0c0d0a0d07074e02180216074d094e045207490d050d0402070d3c0d030d020d010d000cff0cfe0cfd09480cfc0cfb0cfa021a0cf902190cde0cdc0cda0cd80cd60cd402050210020f0945094407420cd101fe01fd01fc01fb073e01f90cf80cf7020a0cc60cc401f101ee01ec01ea01e801e401e201de01d801d401d004490448093d093b093909370cb40cb209350cad0cab01cb0ca80ca601ca01c901c701c4073501c101bf01bd01bb01b901b701b501b301af01ab01a901a701a50c9601a0019e019d019b019a01da01d90192019001ce018c018a044a04430441043f043e092a0c8e043704350929092607200c760c7409220187091f018601c20c700c6f071e018201810180017f017e01b1017901b0016f016e016401a30161015d015b091601550150019801440729013f013d07280703072707260432090706f6091b091a08ff0c290c6509190d3601740c2308f90c1908f70c630c6201360c0c0c0a0131012f01250123014e014b014a014901120d330145010e010c01420103010100ff00fd00f904be08de08dc06cf06cc06cb042308d408cf08cd0bc008c900f500ec00e800e600e500e000de00db0d1e00d508b506bd053308ab053008a908a6041d08a406af08cb08c70896041c0893069f089100b600b200dc00a200a000d9009d069000930091008f008e008c00c2068b05160514040a04080406087f087d06a7087b08790687087604010ad803fe03fc0680069b069a03ec03ea03e706730672007900750072006e009600670061005f005d08850ae408840ae30867005600550053086208600657004f085703d5085103cc03c403c200470649084f003f00360035085e085b08430a14063903d9004e0030083903a30399083303970390002b003a002900270381002500240033001a063a09cf081e081c037903750817060b0016037106060d190365080d080a080709b603590355034d03490619061800130342034005ee00120332000d0017000b0007000605e1) (by decide +kernel) (by decide +kernel))
def z522 : Cubes := (q102xInput.drop 329)
theorem z522Ok : Cover pMidSix .small 183 z522 :=
  (q102xDone.slice (offset:=329) (m:=183) (by decide +kernel)).apply (z509Ok.routeTo (v:=(q102xLeft.drop 329)) (code:=0x000f05ea0333000e05e805e707fb09a505e407fa000307f707f6032e05e009a105de099e05d80320031f047c099c07ed099a05d2099705d0031b03180317031603150311030f05cd030c07e807e707e507e407e205c9052d05c8000205c6052b05290528052605c50302030002fd02fa02f502f305bf05be09940992099005bb07d805ba047505b707d5098f05b4098e02e602e402e302e105b2098b05af02df098802dc02da02d907cd07cb02c805a7052405230522052002c505a202c202bd02bc059d0983098102bb059b0599097d097c0595097b02b302b002af02ae02ab02aa07b407b302a0050c058f050607af058d05030501046809760588029d058504fb04f9058405820975057f0974028c0289027c027a057b057a097202770272026c053f02690573026604ed096c057004eb096a04e6056b09690567056504db05610259055e02570255055b09620557078807870554055204d904d70780054d054b095e0548077d04d204d10544) (by decide +kernel) (by decide +kernel)) (z509Ok.routeTo (v:=(q102xRight.drop 329)) (code:=0x00100335033405e9033009a809a709a605e505e30004032f09a307f5048109a207f2099f05d9032105d7047d099d07ee099b099905d107eb05cf031905ce0996099503120310030e030d07e905cc07e605cb07e305ca07e107e005c70306052c052a07df052703050303030102fe02fb02f605c002f007db0479099305bd05bc047707d7047605b807d605b605b505b302e702e5098d02e202e0047305b0098a098905ae05ad05ac02d402d102c902c605a6098605a40521047002c402c3046f046d07bf09840982059c097e059a0597059607b70594097a02b1059209790590097702a602a202a1029f029e051e07b0058e058a0502046907ae05890587058604fc04fa0298029505810580057e028d028a027d027b027904650579027802730574026b026a053e02670265096d054304ec096b04e704610569053b05660795025c025a055f025802560254096305580789055509610553055004d80781077f054c095f0549095b04d305460545) (by decide +kernel) (by decide +kernel))
def z523 : Cubes := q103xInput
theorem z523Ok : Cover pMidSix .small 512 z523 :=
  q103xDone.apply (z509Ok.routeTo (v:=q103xLeft) (code:=0x0c120c1008f006ef06ee0138013701340133013206e906e7012d012c012a06e306e206e006de06dc06da012801260120011e011c011a0c050c030c010bff0bfd0bfb0bf90bf70bf50bf30bf10bef0bed0beb0be90be70be50be30be10bdf0bdd0bdc0bd9010f0bd70bd50108010500fb00f706d0053a08d906cd0bcd06c90bcc08d10bca0bc90bc70bc50bc30bc10bbe0bbc0bba0bb90bb70bb508c60bb206c60bb006c500f20bad0bac0baa0ba90ba70ba50ba30ba10b9f0b9d0b9b0b990b970b950b930b910d260d240b8f0b8d0b8c0b8a0b880b860b840b820b800b7e00e90b7b053900d200d006bb0b7806b906b806b600cf00cd00cb00c900c700c500c308b308b208b10b7508ad08ac051d04b904b706b20b7006b106b006ac0b6e089f0b6b0b690b6806aa0b660b650b630b610b5f0b5e08980b5b0b590b5700be08970b530b510b4d0b4b0b490b470b4606a30b440b420b4106a00b3f0b3d0b3b0b390b370b350b330b310b2f0d1c0b2c0b2a0b280b260b240b220b200b1e04160b1c0b1b0b190b170b150b140b120b100b0e0b0c0b0a0b080b060b040b020b000afe0afc0afa00b306960af800af0af60af40af20af00aee00ad00ac0aec00ab00aa04100ae80ae6040d0518008800870086088004b00ae00ade0adc0ada040308730ad606840ad40ad30ad10acf0acd0acc0aca0ac80ac60ac40ac20ac004000abe06820abc067e03f90aba0ab80ab60ab40ab20ab10ab006780aae0aac0aaa0aa80aa60aa403df0aa30aa10a9f0a9d0a9b0a990a970a950a930a920a900a8e0a8c0a8a0a88007b0a860a8400760a820a80066c0a7d0a7b0a7a06690a78086a007306670070006f00640062005b0a700a6e066306620a6a005a00580a670a650a64086500570a60005100500a5c085d065d065b0a5b06590a590a570a550a530a510a500a4e0a4c0a4a0a480a4608550a43004d0a40004c004b004906540854085306530a3c03d20a3a0a390a3703c903bf0a350a33064b064a03b500440a2f0a2d00420040084b06460a2a0a280a270a260a2506430a22003c003b0a2108480038003706410a190a180a17063c063b0a120a110a0f03b40a0d0a0b0a090a070a050a0306350031083a0a0009fe063003b0062f09f9062e09f709f509f409f203aa03a603a00629062709f009ed09ec062409ea09e809e603920391002c038b09e50387082d062009e2082a061f061e061c09de09dd038209db037e0829037b09d909d809d609d509d300210020001e001c082109d00615001b0018049109cd081a09cc06100377060e09ca09c709c5060d060c0014037309c30603081208110369048509be09bd060009bb09ba035f05fb05f909b70352035109b3034f034e09b205f2034b05f009af0346033d080109ad05ef033a033809ab09aa07fd07fc05eb) (by decide +kernel) (by decide +kernel)) (z509Ok.routeTo (v:=q103xRight) (code:=0x0c130c110c0f0c0e0c0d013906ed06ec0c0806eb06ea06e806e606e5012b06e40c0706e106df06dd06db012901270121011f011d011b0c060c040c020c000bfe0bfc0bfa0bf80bf60bf40bf20bf00bee0bec0bea0be80be60be40be20be00bde0d2e0bda0d2c0bd80bd60bd40bd306d200f80d2a0d29042504240bce08d506c808d20bcb08d00bc80bc60bc40bc20bbf0bbd0bbb08c80bb80bb60bb40bb30bb108c50baf00f30bae06c40bab06c30ba80ba60ba40ba20ba00b9e0b9c0b9a0b980b960b940b920d270d250b900b8e0d200b8b0b890b870b850b830b810b7f06c10b7c06be00d300d10b7a0b7906ba0b7706b706b500ce00cc00ca00c800c600c400c100c000bf0b7605360535053404ba04b804220420041f041e06ad0b6f0b6d0b6c0b6a089e06ab0b6706a90b640b620b6008990b5d0b5c0b5a0b580b560b5508940b520b4e0b4c0b4a0b4806a4041a0b450b4306a206a10b400b3e0b3c0b3a0b380b360b340b320b300b2e0b2d0b2b0b290b270b250b230b210b1f04170b1d069c0b1a0b180b1606990b130b110b0f0b0d0b0b0b090b070b050b030b010aff0afd0afb00b40af9088a00b00af70af50af30af10aef00ae06950aed0aeb0aea04110ae90ae70089052e08830ae2068c040b04b1068a0adf0add0adb0ad904aa0ad706850ad508710ad20ad00ace06830acb0ac90ac70ac50ac30ac108700abf03ff0abd03fa086f0abb0ab90ab70ab50ab3067b067a06790aaf0aad0aab0aa90aa70aa503e003dd0aa20aa00a9e0a9c0a9a0a980a960a94066f0a910a8f0a8d0a8b0a89066e0a870a8500770a830a810a7f0a7e0a7c066b066a0a790a7706680a7606660a750065006306640a710a6f03db0a6c0a6b0a6900590a680a6608660a630a620a6106600a5f0a5d04a2065e065c065a085c0a5a0a580a560a540a52065808580a4d0a4b0a490a470a450a440a420a4106550a3f004a03d803d703d603d30a3d08520a3b06520a3803ca03c00a360a340a320a3103b600450a300a2e0043004106470a2c0a2b0a29084a064506440a240a23003d064208490a2000390a1f049d0a1a063e063d0a160a150a130840063806370a0e0a0c0a0a0a080a060a0406360a0203b20a0109ff03b1049709fb09fa083409f809f6062c09f303ab03a703a1039d049409f109ee0625083109eb09e909e703930622002d062103890388038609e409e3038509e109e0061d09df061b038309dc037f037d037c09da082809d7082709d4002208240617001d09d209d106160614082004920612048f08190611060f037609cb081809c609c40815060908140605036d0489036b036a048609bf0601080e09bc05fe036005fc080509b8035305f705f6035005f505f405f305f109b109b00347033e033c09ae07fe033b033909ac033609a905ed05ec) (by decide +kernel) (by decide +kernel))
def z524 : Cubes := (q104xInput.drop 0)
theorem z524Ok : Cover pMidSix .small 163 z524 :=
  (q104xDone.slice (offset:=0) (m:=163) (by decide +kernel)).apply (z509Ok.routeTo (v:=(q104xLeft.drop 0)) (code:=0x024e024c0778024a023a0764022f022902270225021b0211020902080cf50cf407480ceb0ce907460ce70ce50201020001f60ccb0cc90cc7073901e501df01db01d501d109410cc107380cbf0cbd01cd0cbb0cb90cb70cb50933073701c501ac0ca20ca00c9e0c9c0c990c9701960c9407320730092d072e072c072a018d01880c910c8f043b043a07230c8b0c890c870c850c830c8104330c7f07210c7d0c7b0c790c780c7709230c710183017c017b0175042e0c6a0c680c660c6407170715071301720170016c016a016801670165070e015f015e01580c5f0c5d0c5b0c590c570c550c540c520c500c4e01570c4b0c490c470c450c430c410c3f0146090e090c014007070706013a06ff090a090906fd090806fc06fa0c3a0c380c3606f9090509030c340c320c300c2e06f70c2a0c270c250c200c1e0c1c0c1a0c1806f10c1508f208f1) (by decide +kernel) (by decide +kernel)) (z509Ok.routeTo (v:=(q104xRight.drop 0)) (code:=0x077a024d07790777023b0765075b022a02280226021c0212045304ce094a094904500cec0cea07470ce80ce60946074401f70ccc0cca0cc8073a01e601e001dc01d601d2044d0cc2044b0cc00cbe04460cbc0cba0cb80cb609340932073601ad0ca30ca10c9f0c9d0c9a0c98092f092e073307310195072f072d072b072507240c920c90043c04cb04390c8c0c8a0c880c860c840c8207220c8004310c7e0c7c0c7a092809270c730c720184017d07180176042f0c6b0c690c6709180c610716071401730171016d016b016907100166070f070d070c01590c600c5e0c5c0c5a0c580c560d350c530c510c4f0c4d0c4c0c4a0c480c460c440c420c40014704c8090d04c70708090b0700042d06fe042c042b042a042904280c3b0c390c3704c206f809040c350c330c310c2f04270c2b0c280c260c210c1f0c1d0c1b06f306f206f008f30c14) (by decide +kernel) (by decide +kernel))
def z525 : Cubes := (q113xInput.drop 83)
theorem z525Ok : Cover pMidSix .small 330 z525 :=
  (q113xDone.slice (offset:=83) (m:=330) (by decide +kernel)).apply (z509Ok.routeTo (v:=(q113xLeft.drop 83)) (code:=0x02510250024f077202470245076f076d02440243076902420d160d1507620760075e075c075a075302240d08022302220220021e0213020e020d020b0206020201f501f301f201ef044e0940093e0cb00caf093101a201a10c930c6c0156070b0152015109120910014d014c0c3d0c3c06fb0c2d0c2c090006f508f408ee08ec08ea0d31011908e8011808e608e408e206d6011501140113010901060d2b0bd00bcf08d608c308c208c00d230d2200f100ef00ee00ed00e200e10d1f00d608ba08b808b608b008af08ae06b406b30b740b730b720b7108a0089c089a0b540b500b4f0d1d088f0d1b00bd00bb00ba0414088c00b900b800b700a900a800a600a40412040f040e051a069100990097088808860095009408810ae10689068808770874068103f703f503f203f003ef03ed008403e503e403e303e200830082086d0080007f086c007d007c007a006b006908680a6d08640a5e0863065f0a4f08590a3e03d103d003cf03ce03cd03c703c5004803bb03ba084e0046084c084708460640063f0a1c0a10083e083c0633083b002e063109fd09fc0836083503ae03ac03a803a503a4039e039c039a09ef03950394038d038a082e082b038408250822061309c909c803720607036e036c09c209c1081009c00367036603620361035d09b9035c05fa080809b4035a03570356034a07ff0009000807f809a0032a0329032803260325032405da031e0998031a05c402fc02f702f402ef02ec099102ea02e902e8098c07cf07ce098707ca07c90512051107c502be05a105a0059e097f02ba02b902b702b202ad02ac07ad07ac0583028f028e0288027602740271027004ea04e9079d056c02640261025e025d04dc025b09680792096709660965078f078d0253078a05560551096007860784078204d6) (by decide +kernel) (by decide +kernel)) (z509Ok.routeTo (v:=(q113xRight.drop 83)) (code:=0x02520d18077b0773077102460770076e076c076b076a0d1704d0023307630761075f075d04cf0754075207510750074f0221021f0214074c074b020c07450203073c01f40942073b044f044c093f01cc04450c9b09300734092c04ca091709140153070a09130911090f070904c604c504c304c104c0042604bf08f508ef08ed08eb08e906d90d300d2f08e708e508e30d2d06d506d408e1010a010700fa04bd08da08d708c40d2808c108bf08be0d2100f006c208bd00e306bf00d800d708bb08b908b704bb053805370532053104b608a704b5042108a104b3089b06a806a606a504180890088e088d00bc069d041504130698088b06970694069300a700a50d1a0692009b009a052f068f009808890887068e068d088204b204af04ae04ac040204a903f803f603f303f1067d03ee03e8067c067706760675067403e1086e0671067003dc007e086b066d006c006a086904a704a604a504a404a304a1085a04a006510650064f064e064d03c803c603be03bc064c03b70648084d049f049e049c049b08440499083f083d063403b3063204980496083703af0495062d03ad03a9062b062a039f0628039b049306260623038e0830082f082c061a082608230490048e048d0608048c06040602048b0813048804870368080f036305ff035e05fd080b048404830804035b05f808030802080009a407f90482048005df07f105dd032705dc05db047e07ef07ec07ea047a07de05c107dd07dc07da047802eb07d907d405b102d8047207cc05ab05aa07c805a805a502bf046e046c046a07bd07b907b807b607b5097805910467046607ab07aa07a907a8057807a009700576056f056e056d04e8079b079907980797079605600460045f045e045d045c055c078e078c078b045904580457045607850783054e) (by decide +kernel) (by decide +kernel))
def z526 : Cubes := (q120xInput.drop 178)
theorem z526Ok : Cover pMidSix .small 8 z526 :=
  (q120xDone.slice (offset:=178) (m:=8) (by decide +kernel)).apply (z509Ok.routeTo (v:=(q120xLeft.drop 178)) (code:=0x023701540bdb01100bd200ea0b7d0404) (by decide +kernel) (by decide +kernel)) (z509Ok.routeTo (v:=(q120xRight.drop 178)) (code:=0x076801970c3e014104c900f60bd1040c) (by decide +kernel) (by decide +kernel))
def z527 : Cubes := z510.append 177 z511
theorem z527Ok : Cover pMidSix .small 433 z527 :=
  z510Ok.append z511Ok
def z528 : Cubes := z512.append 29 z513
theorem z528Ok : Cover pMidSix .small 120 z528 :=
  z512Ok.append z513Ok
def z529 : Cubes := z514.append 133 z515
theorem z529Ok : Cover pMidSix .small 245 z529 :=
  z514Ok.append z515Ok
def z530 : Cubes := z516.append 50 z517
theorem z530Ok : Cover pMidSix .small 72 z530 :=
  z516Ok.append z517Ok
def z531 : Cubes := z518.append 4 z519
theorem z531Ok : Cover pMidSix .small 5 z531 :=
  z518Ok.append z519Ok
def z532 : Cubes := z520.append 108 z521
theorem z532Ok : Cover pMidSix .small 499 z532 :=
  z520Ok.append z521Ok
def z533 : Cubes := z522.append 183 z523
theorem z533Ok : Cover pMidSix .small 695 z533 :=
  z522Ok.append z523Ok
def z534 : Cubes := z524.append 163 z525
theorem z534Ok : Cover pMidSix .small 493 z534 :=
  z524Ok.append z525Ok
def z535 : Cubes := z527.append 433 z528
theorem z535Ok : Cover pMidSix .small 553 z535 :=
  z527Ok.append z528Ok
def z536 : Cubes := z529.append 245 z530
theorem z536Ok : Cover pMidSix .small 317 z536 :=
  z529Ok.append z530Ok
def z537 : Cubes := z531.append 5 z532
theorem z537Ok : Cover pMidSix .small 504 z537 :=
  z531Ok.append z532Ok
def z538 : Cubes := z533.append 695 z534
theorem z538Ok : Cover pMidSix .small 1188 z538 :=
  z533Ok.append z534Ok
def z539 : Cubes := z535.append 553 z536
theorem z539Ok : Cover pMidSix .small 870 z539 :=
  z535Ok.append z536Ok
def z540 : Cubes := z537.append 504 z538
theorem z540Ok : Cover pMidSix .small 1692 z540 :=
  z537Ok.append z538Ok
def z541 : Cubes := z539.append 870 z540
theorem z541Ok : Cover pMidSix .small 2562 z541 :=
  z539Ok.append z540Ok
def z542 : Cubes := z541.append 2562 z526
theorem z542Ok : Cover pMidSix .small 2570 z542 :=
  z541Ok.append z526Ok
def z543 : Cubes := (q34xInput.drop 29)
theorem z543Ok : Cover pMidSix .small 227 z543 :=
  (q34xDone.slice (a:=29) (m:=227) (by decide +kernel)).cover
def z544 : Cubes := (q35xInput.drop 0)
theorem z544Ok : Cover pMidSix .small 104 z544 :=
  (q35xDone.slice (a:=0) (m:=104) (by decide +kernel)).cover
def z545 : Cubes := (q54xInput.drop 133)
theorem z545Ok : Cover pMidSix .small 118 z545 :=
  (q54xDone.slice (a:=133) (m:=118) (by decide +kernel)).cover
def z546 : Cubes := (q69xInput.drop 243)
theorem z546Ok : Cover pMidSix .small 13 z546 :=
  (q69xDone.slice (a:=243) (m:=13) (by decide +kernel)).cover
def z547 : Cubes := (q70xInput.drop 0)
theorem z547Ok : Cover pMidSix .small 58 z547 :=
  (q70xDone.slice (a:=0) (m:=58) (by decide +kernel)).cover
def z548 : Cubes := (q72xInput.drop 217)
theorem z548Ok : Cover pMidSix .small 39 z548 :=
  (q72xDone.slice (a:=217) (m:=39) (by decide +kernel)).cover
def z549 : Cubes := (q75xInput.drop 57)
theorem z549Ok : Cover pMidSix .small 29 z549 :=
  (q75xDone.slice (a:=57) (m:=29) (by decide +kernel)).cover
def z550 : Cubes := (q76xInput.drop 31)
theorem z550Ok : Cover pMidSix .small 1 z550 :=
  (q76xDone.slice (a:=31) (m:=1) (by decide +kernel)).cover
def z551 : Cubes := (q81xInput.drop 0)
theorem z551Ok : Cover pMidSix .small 2 z551 :=
  (q81xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z552 : Cubes := (q93xInput.drop 391)
theorem z552Ok : Cover pMidSix .small 121 z552 :=
  (q93xDone.slice (offset:=391) (m:=121) (by decide +kernel)).apply (z542Ok.routeTo (v:=(q93xLeft.drop 391)) (code:=0x05dd024002cb05d508f105d005ce05cd05cc03c3023408ed0230022f022d022b022903c005bf08ea08e8035605b905b805b7021902180216021402c805b508e503b502c702c608e305b305b205b105b003b105ad05ab05aa03ae020d05a802090343020702060205020305a301fe05a1059f01fb01fa034201f8059e059c059a033d033908da01f501f401f3033401f101ef039d058f08d8058e058d01e7039801e201dc058908d4058501d9036605810580057f057d057b01d402be02bd057408c80377057302ba02b902b802b703760571057008c2056f08c108c008be02b302b202b108ba056808b9056708b80565055e) (by decide +kernel) (by decide +kernel)) (z542Ok.routeTo (v:=(q93xRight.drop 391)) (code:=0x08f8024108f305d608f205d105cf08f0023b0236023508ee023103c2022e022c022a05c008ec08eb08e90357035505da08f503b608e6021702150213021203c508ef05b405c703c405c605c505c4023705ae08e105ac08df020e0232020a03bb03ba0221022003ad020405bd03aa05a205a001fc021f034401f90352059d059b0350033a059601f603690367033501f201f001ee0590039908d701e901e801e401e3058b058a038a01db01da0583058201d6032c057e057c01d50579037f057801d308cd01d2037e037d0577057608cc01d101d008cb01cf08ca01ce056c03710370032108c903240575032303220566055f) (by decide +kernel) (by decide +kernel))
def z553 : Cubes := q94xInput
theorem z553Ok : Cover pMidSix .small 512 z553 :=
  q94xDone.apply (z542Ok.routeTo (v:=q94xLeft) (code:=0x04b7011601140112010e084a084808460844084209d30a08084009d001060839010100ff00fd00fb00f5030f0838083702a9083404ab00ed00e9083002a603030302082c082b082a082908260824082202a5082109c7082009c5081f081e081c081a081909c4081808160814081209c30810080f080c080a0491080908080807080608040802080007fe00e700e300e100dd07f907f809c207f707f507f309c007f107f007ef07ee07ec07ea07e807e609be07e509bd00d909bb07e40a0709b707e307e200d60487048600d507e007df07de00d300d100d000cf00cd00cb00c900c700c400bc00b800b607d707d407d207d007ce07cc07ca07c807c607c409af07c207c007be07bc07ba07b807b607b407b209ad07b009ab07af07ad09a807ac047207aa07a807a607a500b200b000ac09a500a400a200a009a309a209a1036307a407a202fc079f079d079b07990093008f099d078e02a304630788078707860784078209950781077f077d077b077907770775076d076b076907670765076307610990098f075e075c075a07590757098b07490747074507440743045807420740073f0984098200830081007f07340073097a07320977006a006502f1034a03490348029f097304410729072707260972043e097102ea0723072207210720071f071d071b071907170716071507140713043a0711070f096f096e070e04350434070d0968070c070b07090708070609650705070407030964070207010960070006ff06fe06fd06fb095f06f806f606f5095e06f3095c06f006ef06ee06ed06ec043006ea06e806e606e4042f042e095b095a042c005700560055042b00530051004d004b004a00490044004200400347034606da06d906d806d606d406d2003d0422003a042106d00038003603450954041f06cc06ca06c806c606c4029706c3041c003406c106bf06bd06bb06b906b806b5041a06af094a029206ad041606ab094706a906a806a706a506a306a206a0069e069c069a0290028f028e002c002a002800260024069606940020069309410690068e02de068a093d068706850683093c02dc0934092f0407066d066c066a066802860402092706640663092506600400065e03ff0281027f027d027c00190017065406520651064f0011064d03f806450643064106400278063c063b063a091e02750639091c063709180633091606310913062f0912062d091003e8027306280627062603e60624090906210620026f026e03e2026c026a0268026302620260025f000a061e0908061d061c061a06180616061503de0612061003dc060f03da060d060b09060004060a0002025d02d3025b035b0259025702540602060005fe03d005f908fa024f024d05f403cf05f205f0024a024805ee05ec05ea05e805e603cc05e505e305e205df0245) (by decide +kernel) (by decide +kernel)) (z542Ok.routeTo (v:=q94xRight) (code:=0x0850011701150113010f084b08490847084508430841010909d209d1010704af0102010000fe00fc00f60126087d087c0836083504ac00ee00ea083102a704a609c9086a086908680867082708250823085e09d409c8085d09c6085c085b081d081b085a08590858081708150813081108570856080d080b0492084f084e084d04b408050803080107ff010c00e4010a00de083f083e09cf083d07f607f409c107f2083c083b083a07ed07eb07e907e709ce09cd09cc010309bc09ba09b909b809b60a0600d700fa04ae00f907e109b509b400d400d200f800f700ce00cc00ca00f400f300bd00b900b709b007d507d307d107cf07cd07cb07c907c707c507c3047307c107bf07bd07bb07b907b707b507b309ae07b109ac09aa07ae09a909a700b507ab07a907a70a0400b300b100ad09a600a500a300a109a4046b0a03036409a0009707a107a0079e079c079a00940090099e036102a409970789045f099607850783045e09940780077e077c077a07780776076e076c076a07680766076407620760075f098e075d075b098d0758098c074a0748074609870986008e008d0741008b0985098300840082008009810074073309790978006b0066099f04670466099c02a00443077407730728045c045b09920991043d0724077207710770076f071e071c071a07180756075507540753043b07120710098a098907520436096907510750074f074e070a096707070966074d074c074b0988096309620961073e073d073c073b06fc06fa06f906f7073a073906f406f206f10431073707360735008906eb06e906e706e50088005d097c097b00720071007006e106e000540052004e004c006f006e006d00430041034f034e0976072d006406d706d506d3003e003c003b006106d100390037034d042006cf06cd06cb06c906c706c509530952041d003506c206c006be06bc06ba003306b606b00950094b04180417094906ac094806aa0946094506a606a4094406a1069f069d069b0291002f002e002d002b002900270025069706950021094204100691068f040b068b06890688068606840682093809350930028c066e0929066b066909280667066606650926066206610401065f001c02820280027e001b001a0018065506530923065000120010040d03f60644068106800920063d03f10672092d03f00670092c04060636066f0404063209140630062e065b092402840283065903fe0658065706250623062203e5065603fd03fc026d026b0269026402790261001600150922064c064b064a061b061906170649000f0613061100070648000d060e060c0907000c03d8000300010905025c035c025a025802550603060108fc025305fa05f80250024e05f5024c05f305f1024b024905ef05ed05eb05e905e70000035a05e4035905e005de) (by decide +kernel) (by decide +kernel))
def z554 : Cubes := (q95xInput.drop 0)
theorem z554Ok : Cover pMidSix .small 114 z554 :=
  (q95xDone.slice (offset:=0) (m:=114) (by decide +kernel)).apply (z542Ok.routeTo (v:=(q95xLeft.drop 0)) (code:=0x01ca01c801c608b508b408b301b501b4055209f401ae01ac01aa08ae01a309e402ad053b08aa08a802ab08a508a2019608a101940191018f018e018c018a0188089f018501830181017f017d017b01790177089d089c01720170016c016a016801660164050d01620161015f015d015b0159015701550152089a050a0509014a089509dc089308910890088e088c09d9088a04ef04ed04eb04ea014601440142088804e8013d013b04e50138013608860884088308820133012d012b01290880087e011d011b087603130312087402aa0871086f086d086508630862086004bb08530851) (by decide +kernel) (by decide +kernel)) (z542Ok.routeTo (v:=(q95xRight.drop 0)) (code:=0x01cb01c901c708b708b601b701b605550a09055001af01ad08b008af01a4019f054008ab08ad08a908a708a608a3019708ac01a201a1019001a0018d018b018901870186018401820180017e017c017a019c089e09df01730171016d016b0169016701650163019b019a0160015e015c015a015801560153050b01510150014b09dd089409db08920502088f088d09da088b04f004ee04ec014801470145014304e90141013e013c013a013901370887088509d809d70134012e012c012a0881087f011e011c0877050405030875087308720870086e0866086404c5086104bc08540852) (by decide +kernel) (by decide +kernel))
def z555 : Cubes := (q104xInput.drop 163)
theorem z555Ok : Cover pMidSix .small 255 z555 :=
  (q104xDone.slice (offset:=163) (m:=255) (by decide +kernel)).apply (z542Ok.routeTo (v:=(q104xLeft.drop 163)) (code:=0x01cd09ff01c4055c055a09fd01c209fa09f809f601bd01bc055601ba01b8055309f509f209f001b101b0054a09ed05460544054209eb09ea01a901a801a701a601a509e502ac053c05380537053505330531052f052c052a052805260524052205210195051901920515051309e00510050e0154050c014d04fd04f904f704f504f109d604e101320131012704dd04db04d801230121011f09d504d504d304d104cf04ce04cc04ca04c304c104bf04bd04b800f100ef00eb02a804a504a204960493048e00db00da00c300c20481036507da047e047c09b1047a047804740465078d046402a202f3046204600993097f097d00670062034b072c02ef044604450a02072a0442043f02eb0439096c096a06dd0958003f029a029806ce02950951094e094c0943093f0692040a093a001e028d093609330676067506740405092102d70277091f000b03ef091906350634091103eb03ea090d03e3026703df03dd0006060802d00904090008fe08fd08fb03ce03cd03cb03ca05dc05db023e03c8023c05d303c605c90225022305ba03b80353021d021a03b408e205af08dc03ac020003ab03a9034103a7034003a5033f03a2033e033b059802c203a00593039f03380336039c01eb08d9059101ea032d038f01dd038e08d201d70383038108d008ce032a03280326037b0379032508c508c3037208bf056908bc031e0563) (by decide +kernel) (by decide +kernel)) (z542Ok.routeTo (v:=(q104xRight.drop 163)) (code:=0x0a010a0001c5055d055b09fe09fc09fb09f909f701be0558055701bb01b90554055109f309f108b1054c09ef09ee05470545054309ec054109e909e8053f053e09e709e6031b053d053903190536053405320530052d052b052905270525052309e3051f051a01930516051409e1051109de0317089b014e04fe04fa04f804f604f204e404e204e004df012804de04dc04d901240122012004d704d604d404d204d0031104cd04cb04c404c204c004be04b900f200f000ec09cb082804a30497049409bf048c048b04840483048207dc07db0300047d09b2047b04790475099b02f9078c078a02f402f20461045d0980097e00680063035d02a102f004470975072b044402ed044002ec0970096d096b06de06dc042302e7029902e30296041b094f094d02e0040f040e093e093b0939067d09370678067709320931092b064702d803f4027603f3091d091a091702d403ec090f090e03e903e403e1025e000803db060902d103d6090108ff03d305fb0247024602cc08f908f708f6023f023d03c705d405d2023803bc022408e703b90354021e021b08e403b303b208dd0202020101ff01fd01f703a8035103a603a403a303a1033c059902c303680594036a039e033701ed01ec0592039b039a032e01de02bf058608d301d80384038208d108cf032b03290380037c037a037808c608c40373056e056a08bd031f0564) (by decide +kernel) (by decide +kernel))
def z556 : Cubes := (q113xInput.drop 413)
theorem z556Ok : Cover pMidSix .small 99 z556 :=
  (q113xDone.slice (offset:=413) (m:=99) (by decide +kernel)).apply (z542Ok.routeTo (v:=(q113xLeft.drop 413)) (code:=0x028b028a067102890288001d065c0285027a00140013000e03f906460642063e03f2091b03ee03ed062b0274027203e7027102700266026500090005060703d7060509030902025603d203d105fc0252025105e10243024208f405d7023a023905c8023305c103c1022702260358022205bb03b7021c02110210020f020c020b05a7020805a4059708db059501e601e501e101e001df0333033203310330032f058708d5038b038803860584032708c705720374056d056b08bb0320036e036d05610560036b) (by decide +kernel) (by decide +kernel)) (z542Ok.routeTo (v:=(q113xRight.drop 413)) (code:=0x0673092e02da092a04030287065d065a027b03fb064e03fa02d903f703f5063f02d6063802d50915062c090c090b090a062a062903e0061f061403d902d202cf060603d5060403d402ce05ff05fd05f705f602cd024403c905d905d805cb05ca02ca05c305c2022803bf03be03bd05be05bc02c905b608e003b003af05a908de02c505a605a502c402c102c0058c08d6039703960395039403930392039103900588038d038c038903870385057a02bc02bb037502b602b502b4036f02b002af0562036c02ae) (by decide +kernel) (by decide +kernel))
def z557 : Cubes := (q114xInput.drop 0)
theorem z557Ok : Cover pMidSix .small 182 z557 :=
  (q114xDone.slice (offset:=0) (m:=182) (by decide +kernel)).apply (z542Ok.routeTo (v:=(q114xLeft.drop 0)) (code:=0x01c101bf054f08b201b201ab05490548019d053a052e019809e20520051d051b0517017801760174016e08990898089708960505050104ff04fb014904f30140013f0135012f087b087a08790878086b04c804c6011a0119011801110110010d010b04b10108010404ad04aa04a904a804a708330832082f082e082d09ca04a404a0049e049c049a0498049500e800e600e500e200e000df00dc00d8048800c800c500c000be00ba0a05047f07d907d807d6047600b400af00ae00ab00a900a800a6046c009d009b046a0098046904680096009500920091079407920791078f099a078b099909980459008c008a0087008600850453007c007a0078045200750451044f044d006c00690730072e044a0449034c0974043c043704320060005f005e005b005900580050004f029e029d029c029b042704250959042406db095709560955041e06b706b306b1029402930414003200310030002300220940068d068c001f067f067e067b0679) (by decide +kernel) (by decide +kernel)) (z542Ok.routeTo (v:=(q114xRight.drop 0)) (code:=0x055901c001b3054e054d054b031d031c019e031a08a40199031808a0051e051c05180512050f0175016f014f050805070506014c0316050004fc04f4088904e704e604e301300125031504da0314086c04c904c704ba085f085504b604b504b3084c04b204b00105030e030d030c030b030a030903080307030603050304030104a1049f049d049b0499080e0490048f07fd07fc07fb07fa048d048a0489048500c600c100bf00bb09b3048002ff02fe02fd047704710470046f046e00aa046d00a7009f009e009c009a009907a302fb079807970796079502fa07930362079002f802f702f602f5045a04570738045604550454007e007d007b00790077007603600450044e044c044b0731072f035f035e044802ee072504380433095d06e306e2005c005a042d042a042900480047004600450428042606df02e902e802e602e502e402e202e106b406b2041906ae04150413069906980412041102df040c02dd0409040802db067c067a) (by decide +kernel) (by decide +kernel))
def z558 : Cubes := (q120xInput.drop 186)
theorem z558Ok : Cover pMidSix .small 2 z558 :=
  (q120xDone.slice (offset:=186) (m:=2) (by decide +kernel)).apply (z542Ok.routeTo (v:=(q120xLeft.drop 186)) (code:=0x01c307dd) (by decide +kernel) (by decide +kernel)) (z542Ok.routeTo (v:=(q120xRight.drop 186)) (code:=0x01cc0310) (by decide +kernel) (by decide +kernel))
def z559 : Cubes := z543.append 227 z544
theorem z559Ok : Cover pMidSix .small 331 z559 :=
  z543Ok.append z544Ok
def z560 : Cubes := z545.append 118 z546
theorem z560Ok : Cover pMidSix .small 131 z560 :=
  z545Ok.append z546Ok
def z561 : Cubes := z547.append 58 z548
theorem z561Ok : Cover pMidSix .small 97 z561 :=
  z547Ok.append z548Ok
def z562 : Cubes := z549.append 29 z550
theorem z562Ok : Cover pMidSix .small 30 z562 :=
  z549Ok.append z550Ok
def z563 : Cubes := z551.append 2 z552
theorem z563Ok : Cover pMidSix .small 123 z563 :=
  z551Ok.append z552Ok
def z564 : Cubes := z553.append 512 z554
theorem z564Ok : Cover pMidSix .small 626 z564 :=
  z553Ok.append z554Ok
def z565 : Cubes := z555.append 255 z556
theorem z565Ok : Cover pMidSix .small 354 z565 :=
  z555Ok.append z556Ok
def z566 : Cubes := z557.append 182 z558
theorem z566Ok : Cover pMidSix .small 184 z566 :=
  z557Ok.append z558Ok
def z567 : Cubes := z559.append 331 z560
theorem z567Ok : Cover pMidSix .small 462 z567 :=
  z559Ok.append z560Ok
def z568 : Cubes := z561.append 97 z562
theorem z568Ok : Cover pMidSix .small 127 z568 :=
  z561Ok.append z562Ok
def z569 : Cubes := z563.append 123 z564
theorem z569Ok : Cover pMidSix .small 749 z569 :=
  z563Ok.append z564Ok
def z570 : Cubes := z565.append 354 z566
theorem z570Ok : Cover pMidSix .small 538 z570 :=
  z565Ok.append z566Ok
def z571 : Cubes := z567.append 462 z568
theorem z571Ok : Cover pMidSix .small 589 z571 :=
  z567Ok.append z568Ok
def z572 : Cubes := z569.append 749 z570
theorem z572Ok : Cover pMidSix .small 1287 z572 :=
  z569Ok.append z570Ok
def z573 : Cubes := z571.append 589 z572
theorem z573Ok : Cover pMidSix .small 1876 z573 :=
  z571Ok.append z572Ok
def z574 : Cubes := (q35xInput.drop 104)
theorem z574Ok : Cover pMidSix .small 152 z574 :=
  (q35xDone.slice (a:=104) (m:=152) (by decide +kernel)).cover
def z575 : Cubes := (q36xInput.drop 0)
theorem z575Ok : Cover pMidSix .small 45 z575 :=
  (q36xDone.slice (a:=0) (m:=45) (by decide +kernel)).cover
def z576 : Cubes := (q54xInput.drop 251)
theorem z576Ok : Cover pMidSix .small 5 z576 :=
  (q54xDone.slice (a:=251) (m:=5) (by decide +kernel)).cover
def z577 : Cubes := (q55xInput.drop 0)
theorem z577Ok : Cover pMidSix .small 51 z577 :=
  (q55xDone.slice (a:=0) (m:=51) (by decide +kernel)).cover
def z578 : Cubes := (q70xInput.drop 58)
theorem z578Ok : Cover pMidSix .small 38 z578 :=
  (q70xDone.slice (a:=58) (m:=38) (by decide +kernel)).cover
def z579 : Cubes := (q73xInput.drop 0)
theorem z579Ok : Cover pMidSix .small 28 z579 :=
  (q73xDone.slice (a:=0) (m:=28) (by decide +kernel)).cover
def z580 : Cubes := (q75xInput.drop 86)
theorem z580Ok : Cover pMidSix .small 29 z580 :=
  (q75xDone.slice (a:=86) (m:=29) (by decide +kernel)).cover
def z581 : Cubes := (q77xInput.drop 19)
theorem z581Ok : Cover pMidSix .small 1 z581 :=
  (q77xDone.slice (a:=19) (m:=1) (by decide +kernel)).cover
def z582 : Cubes := (q81xInput.drop 2)
theorem z582Ok : Cover pMidSix .small 1 z582 :=
  (q81xDone.slice (a:=2) (m:=1) (by decide +kernel)).cover
def z583 : Cubes := (q95xInput.drop 114)
theorem z583Ok : Cover pMidSix .small 244 z583 :=
  (q95xDone.slice (offset:=114) (m:=244) (by decide +kernel)).apply (z573Ok.routeTo (v:=(q95xLeft.drop 114)) (code:=0x014901430539053806370636013d0207062e062c062a053301c00121011f011d011b0111010f01be010a010701050103051c051b051a051700fd00f100f000eb00ea050b00e700e400e200e100d2073b0739073804fa0733073100cc020105f105f005ee05eb0726072300c100ba00b204ad071b05df05de04ac071704aa0714070c070b07090708070600a900a700a600a400a2008f06fd008e008c06fa01f4008806f20425007e06e806e6007a007806e506e4007406e205c805c706de06d906d60069006001ec005b024906ca06c905bd022e05bc05ba05b803e505b106c306c100490040003e06b50039022b00330241022a022801e506b105ac05aa05a906ac05a706aa06a6002e01b70025002301b50020001e01e301e005a401de05a00344069c059d059b069a01b201b101b000130691000f01da068e068d068c0595000d01d605930319059106880590058e058d068606840682058b01a9068001a4019f067f023d01d001cf05860199058506790583058106730192057e0670057b018a01c8066e0576066c066b018502bc057202b20232017c0661017b0177056b06600173065c016d065a065901640162021e021c0564056306560160024c0282055905570218015f0555055306540157054f054e06490648064605480545020b0540063f02560209) (by decide +kernel) (by decide +kernel)) (z573Ok.routeTo (v:=(q95xRight.drop 114)) (code:=0x014a01440146014506380142013e013b0753062d062b0132053201220120011e011c0112011006160126010801060104051d0100011a0119011800f2011300ec010e010d010c00e500e3010b00d3073c073a05fd00d10734073200cd05f305f2072c05ef05ec0727072400c200bb00b3071d071c0718072b05ed05e8072a071507250722070a0721070700c000a800bf00a500b60090075200b1008d06fb01bd008906f30426007f06e906e7007b0079007700760075024a05cf05ce06df06da06d70080006103e9005c024b041e06e3041d05c905c6041a05b906c705b206db06c200670066003f06cb005d022c003402420380022905ad06b206b006ae036e06ad05a806ab06a7002f01b80026002401b60021001f05a606a305a506a1069e059f069d059e059c069b01b3001b001a001406920010059906a205a2069f05a1000e0699068a059a059206980695058f0687069406850683069301af068101a501a00690023e058702e4067d02e3067b067a058406750674019306720671057c018b0582066f0577066d057501860669066302350233017d0578056e0189056c066a0174065d05730664056a01650163021f021d05710570028502840283055b055a055802810280055605540655015e0550064b064a054d064705490645020c0541053c0542020a) (by decide +kernel) (by decide +kernel))
def z584 : Cubes := (q104xInput.drop 418)
theorem z584Ok : Cover pMidSix .small 94 z584 :=
  (q104xDone.slice (offset:=418) (m:=94) (by decide +kernel)).apply (z573Ok.routeTo (v:=(q104xLeft.drop 418)) (code:=0x00310357002c06a4034f01e1001d001c03450332033101db0327032601ae059601ab03200594031a01d401a801a7067e0006023f0004023c01d2019a01cc06760194019002390237018d057d02c7057901c902c502c102b602b406660665018301810223056f02af02ad02a902a7056d02a5029c029b016e0297016b0169021b06580657027e015c015a0652065001580216064e064c021401c2020f020d026b0543014c02690644024d026302610259025702510208063c063a024f) (by decide +kernel) (by decide +kernel)) (z573Ok.routeTo (v:=(q104xRight.drop 418)) (code:=0x00320030002d06a5035001e205a306a001dd033301b401dc068f0598032201ad01ac068b031d068901d5030002ff02eb02e902e80005000201d302e501cd067702d90191023a023801cb02c902c8057a01ca01c702c2066802b5066702b3057401820236017e02b002ae02aa02a802a601c5029d065e065b0298016c016a022f055d055c027f0279015b0653065101590217064f064d021501c30210020e014e0544014d026a014b024e0264026206410258063e053b063d063b0639) (by decide +kernel) (by decide +kernel))
def z585 : Cubes := (q105xInput.drop 0)
theorem z585Ok : Cover pMidSix .small 136 z585 :=
  (q105xDone.slice (offset:=0) (m:=136) (by decide +kernel)).apply (z573Ok.routeTo (v:=(q105xLeft.drop 0)) (code:=0x01410535063401380136013501330628074f012f0623074a061c01280123052a0117011405290748052201010742051f051e00df00dd00db00d900d604fe04fd0737073504e104df00cb00c900c604d901fd04d404d204c104bf04ba04b900b504b104af071900af00ae071301f604a704a0049e07120711047d047b04790477046e070500a3046a04680457045606ff00970451043d043b06f506f4042e06ee042806eb06e101bc05c505c30414040c06dd0405040303f403f303f106d406d006ce06cc005e06c803e805bb05b601e603df03dd03dc03db05b303ca03c903c7039e06bf039d039b0399039706bc03950056005506ba06b80390004106b606b3003a0038037e037d03780375035a0358) (by decide +kernel) (by decide +kernel)) (z573Ok.routeTo (v:=(q105xRight.drop 0)) (code:=0x053705360635013901370534013405310530052f052d074b061d061b012406170749011501bf05280109010207430605060400e000de00dc00da00d705ff05fe04f504f204e204e0072f00ca00c704da01fe04d504d304c204c004bb071f04b304b201fb071a05dd04ab04a901f704a804a1049f049d049b047e047c047a0478046f046d046c046b0469070207010700045505cb043e043c06f6042f06f106ef06ec0427041c01ef01ee05c40415040d040b0406040403f506d803f206d503ec06cf005f05be0248024701eb01e801e703e003de05b406c603ce03cb06c503c8039f06c006be039c039a039806bd03960394039306bb06b90391004206b705af03870386037f05ab06af0376035b0359) (by decide +kernel) (by decide +kernel))
def z586 : Cubes := (q114xInput.drop 182)
theorem z586Ok : Cover pMidSix .small 330 z586 :=
  (q114xDone.slice (offset:=182) (m:=330) (by decide +kernel)).apply (z573Ok.routeTo (v:=(q114xLeft.drop 182)) (code:=0x04870485048300ad00ac00ab00aa047505d70472047005d507040465046404620460045e00a1009f009e009d0459009c009a009805d30095009405d20453009105d005cd045206f9044f044e044d044b04490447044504430441043f04390437043504330432008b008a00870085008306f0042a0429008106ea04230421007d007c06e0041b0418041604120410040e05c204090407040103ff03fd03fb03f9007306dc00720070006e006c03f005c1006a05c006d103ed006500640063006203e703e605b703e403e203e103d903d703d503d303d103cf03cc03c503c303c103bf03bd03bb06c403b803b603b403b203b003ae03ac03aa03a803a603a403a2005a005800570053005101bb01ba004e004c004a004700450043038f038e01b9022d05b0038c003b038905ae00370036038200350227037b0379037703730371036f036c036a0368036606a903630361035f035d06a8002b002a0029002703520022034d034c034a0348034603420340033e0696033c033a0338033603340019001800170015032c032a001200110325032305970321031e031b0317031503130311030f030d030b030903070305030401aa030101a601a201a1000b000a019d019c02fa02f8058a02f502f3058902f00588000802ec0007019b022602e6067c01980197019602df02dd02db019502d702d502d3057f02d102cf02cd023b018e022502ca018c02c302bf0188018702ba018402b7017f02240234066201790178017602a402a202a0029e017501720170016f02950293056805670566028f016801660222022101610220056102310560055f0230021a0219015d027c027a027702130156015501540153015201510270054a0150014f026c02120211026702650643025f025e025c025a053e053d02540252053a) (by decide +kernel) (by decide +kernel)) (z573Ok.routeTo (v:=(q114xRight.drop 182)) (code:=0x048804860484048204810480047f047604740473047105d604670466070304630461045f045d00a0045c045b045a0458009b009905d4009606fe04540093009205d101f505cc01f3045006f805ca044c044a04480446044404420440043a04380436043406f704310430042d00860084042c042b06ed008201f2042404220420041f01f101f00419041704130411040f01ed040a04080402040003fe03fc03fa03f803f703f60071006f006d06d306d2006b03ef006803ee03eb06cd05bf03ea0246024501ea01e903e305b503da03d803d603d403d203d003cd03c603c403c203c003be03bc03ba03b903b703b503b303b103af03ad03ab03a903a703a503a303a1005903a0005400520050004f0392004d004b004800460044003d0244003c024306b4038d038b038a038803850384038303810240037c037a01e4037403720370036d036b036903670365036403620360035e035c035603550354002803530351034e01df034b0349034703430341033f0697033d033b0339033703350330032f032e0016032d032b0329032801d9032401d801d7031f031c03180316031403120310030e030c030a03080306058c0303030202fe01a3000c02fd02fc019e000902fb02f902f702f602f402f202f102ef02ee02ed02ea02e7000301d101ce02e2067802e102e002de02dc02da02d802d602d4058002d202d002ce02cc018f000102cb02c602c402c002be02bd02bb02b902b80180000002b101c6017a02ac02ab01c402a302a1029f065f029a01710299029602940569029202910290028e0167028d028c028b05650562028a028902880287055e02860552027d027b0278055102760275027402730272054c0271054b026f026e026d054705460268026601c102600642025d025b053f0640025502530250) (by decide +kernel) (by decide +kernel))
def z587 : Cubes := (q115xInput.drop 0)
theorem z587Ok : Cover pMidSix .small 129 z587 :=
  (q115xDone.slice (offset:=0) (m:=129) (by decide +kernel)).apply (z573Ok.routeTo (v:=(q115xLeft.drop 0)) (code:=0x0147013f0632013a0630075006290627074d0624012e012c012a06220620061e061a061801250615061405260611060f05240523060d0746060a060807450744052007410518051500fe051300fc07400511050f073f00fb00f9050e00f800f600f500f300ef00ed0509050700e900e80503050100e600d800d404fc04fb04f804f604f405fc05fb05f904f004ee04ec04ea04e800d000cf04e400ce073004de05f404dc00c8072e072d04d704d604d104cf04ce05e5072904cc05e305e104ca04c904c704c500c400c304bd04bc00be00bc04b704b500b900b704b004ae071605dc04a504a304a2049c0499070f0498070d05d9049404920490048e048d048b0489) (by decide +kernel) (by decide +kernel)) (z573Ok.routeTo (v:=(q115xRight.drop 0)) (code:=0x01480140063307510631062f0206074e06260625052e074c012b052c0621061f01270619052b0205052706130612061005250747060e060c060b060902040521060706060519051600ff051405120603060205100601073e00fa0600050d00f7073d00f4050c00ee050a05080506050505040502050004ff00d50203020204f904f7073604f304f105fa05f804ef04ed04eb04e904e704e604e504e305f705f605f504dd04db020001ff04d805ea05e904d005e705e604cd072805e405e204cb05e004c804c604c404c304be0720071e00bd04b804b604b400b801fc01fa01f901f804a604a405db05da049a0710070e04970496049504930491048f05d8048c048a) (by decide +kernel) (by decide +kernel))
def z588 : Cubes := (q120xInput.drop 188)
theorem z588Ok : Cover pMidSix .small 5 z588 :=
  (q120xDone.slice (offset:=188) (m:=5) (by decide +kernel)).apply (z573Ok.routeTo (v:=(q120xLeft.drop 188)) (code:=0x0131012d011600b406fc) (by decide +kernel) (by decide +kernel)) (z573Ok.routeTo (v:=(q120xRight.drop 188)) (code:=0x013c0130012900c500b0) (by decide +kernel) (by decide +kernel))
def z589 : Cubes := z574.append 152 z575
theorem z589Ok : Cover pMidSix .small 197 z589 :=
  z574Ok.append z575Ok
def z590 : Cubes := z576.append 5 z577
theorem z590Ok : Cover pMidSix .small 56 z590 :=
  z576Ok.append z577Ok
def z591 : Cubes := z578.append 38 z579
theorem z591Ok : Cover pMidSix .small 66 z591 :=
  z578Ok.append z579Ok
def z592 : Cubes := z580.append 29 z581
theorem z592Ok : Cover pMidSix .small 30 z592 :=
  z580Ok.append z581Ok
def z593 : Cubes := z582.append 1 z583
theorem z593Ok : Cover pMidSix .small 245 z593 :=
  z582Ok.append z583Ok
def z594 : Cubes := z584.append 94 z585
theorem z594Ok : Cover pMidSix .small 230 z594 :=
  z584Ok.append z585Ok
def z595 : Cubes := z586.append 330 z587
theorem z595Ok : Cover pMidSix .small 459 z595 :=
  z586Ok.append z587Ok
def z596 : Cubes := z589.append 197 z590
theorem z596Ok : Cover pMidSix .small 253 z596 :=
  z589Ok.append z590Ok
def z597 : Cubes := z591.append 66 z592
theorem z597Ok : Cover pMidSix .small 96 z597 :=
  z591Ok.append z592Ok
def z598 : Cubes := z593.append 245 z594
theorem z598Ok : Cover pMidSix .small 475 z598 :=
  z593Ok.append z594Ok
def z599 : Cubes := z595.append 459 z588
theorem z599Ok : Cover pMidSix .small 464 z599 :=
  z595Ok.append z588Ok
def z600 : Cubes := z596.append 253 z597
theorem z600Ok : Cover pMidSix .small 349 z600 :=
  z596Ok.append z597Ok
def z601 : Cubes := z598.append 475 z599
theorem z601Ok : Cover pMidSix .small 939 z601 :=
  z598Ok.append z599Ok
def z602 : Cubes := z600.append 349 z601
theorem z602Ok : Cover pMidSix .small 1288 z602 :=
  z600Ok.append z601Ok
def z603 : Cubes := (q36xInput.drop 45)
theorem z603Ok : Cover pMidSix .small 109 z603 :=
  (q36xDone.slice (a:=45) (m:=109) (by decide +kernel)).cover
def z604 : Cubes := (q55xInput.drop 51)
theorem z604Ok : Cover pMidSix .small 9 z604 :=
  (q55xDone.slice (a:=51) (m:=9) (by decide +kernel)).cover
def z605 : Cubes := (q70xInput.drop 96)
theorem z605Ok : Cover pMidSix .small 40 z605 :=
  (q70xDone.slice (a:=96) (m:=40) (by decide +kernel)).cover
def z606 : Cubes := (q73xInput.drop 28)
theorem z606Ok : Cover pMidSix .small 19 z606 :=
  (q73xDone.slice (a:=28) (m:=19) (by decide +kernel)).cover
def z607 : Cubes := (q75xInput.drop 115)
theorem z607Ok : Cover pMidSix .small 20 z607 :=
  (q75xDone.slice (a:=115) (m:=20) (by decide +kernel)).cover
def z608 : Cubes := (q77xInput.drop 20)
theorem z608Ok : Cover pMidSix .small 2 z608 :=
  (q77xDone.slice (a:=20) (m:=2) (by decide +kernel)).cover
def z609 : Cubes := (q81xInput.drop 3)
theorem z609Ok : Cover pMidSix .small 1 z609 :=
  (q81xDone.slice (a:=3) (m:=1) (by decide +kernel)).cover
def z610 : Cubes := (q95xInput.drop 358)
theorem z610Ok : Cover pMidSix .small 152 z610 :=
  (q95xDone.slice (offset:=358) (m:=152) (by decide +kernel)).apply (z602Ok.routeTo (v:=(q95xLeft.drop 358)) (code:=0x03370335033200b9050700ac00a8032d032b032a00a600a400a204f104f0032902440243024200990097023f0093032404ed008e008d023b0322031f04e004df022d04c60072011e0223031004ae0222030d04a3021e006a006502170303005e005d005b0492030202fd02fc00560054004d004b0461004600440203003e003c00370440011202e204290423002d002b002a02d400fb02d201e5041f02ba01de02b802b7001f001d001b0019013c013902ab010d02a701c202a602a501bc01bb001101ba00f900f801b9001000f7000d000a0151013603b8029f000901b1029d029b01ad00f000e901350294010901060105019100e2018f0286037e00e000df00de01320143027d027a0274017b017a01790178013f026e00ce00c80261016200c6025e015d02580160025702540252) (by decide +kernel) (by decide +kernel)) (z602Ok.routeTo (v:=(q95xRight.drop 358)) (code:=0x02500336033300ba00b400ad00a904fc04f9032e00a700a500a304f8050600b100b000af00ae009a00980095009404ef04ee00a100a0023c023a0320023702360090031a0073022b0319031804af022a031704bb04ba006b006603050304006e006d005c0493021202fe048e00680055004e004c0049006100450460003f003d003802e5045e02ee04460424002e002c003601f602e401e701e6043903f501df03f002d50020001e001c001a03e7013a02b502a901d301d202b102b002af02ae01cd02ad00fa01cc01cb01ca01c90015000b0152013802a102a00012000803b6029c01ae00f1014d014c00000292019c028b00e800e7038e0290038d00e500e400e3013301440288018c028000d100d0013101300128026f00cf016a0124012300c7026000c5033c033b025f03380253) (by decide +kernel) (by decide +kernel))
def z611 : Cubes := (q105xInput.drop 136)
theorem z611Ok : Cover pMidSix .small 370 z611 :=
  (q105xDone.slice (offset:=136) (m:=370) (by decide +kernel)).apply (z602Ok.routeTo (v:=(q105xLeft.drop 136)) (code:=0x00c300c200c100bf024e00bd00bb024a04ff04fd0334024700b700b6032f04fa00b204f6024504f504f3009f009e009b00910325023e04eb04e904e704e504e4032304e204e10238023504dc04da04d804d604d404d104cf00860084023004cd04cb04c90082022e007f031d031b04c40228015c04c204c004bf022604bc022504b704b5007a007804b304b00220011b04ac030e04aa04a804a604a404a1049f049e006c011a049c049a04980496006400630062011804950494021802150213011603000490048c048a04880486021104830481047f047e047d047c047b005a00590058005704790477047404720470046e046c046a0051046804630207050300480047045c045a04580456045404520450044e044d0042044a02e8044701fe044304420441003b00390113043f02e3043d043c043a0437043504330431042f0035042c02d9042a042702d80425002f015a01ea01e902d301e8041e02ce041a04180416041504130411040f040d040b040901e2040604040402040003ff03fd02bc03fb03f903f603f303f101dd03ee03ec00280027002601db002403e800220021015601d7013e013d01d403e503e4001803e2001703e003de03dc03da03d801ce03d503d302ac01c8001601c601c503d001c303cd02a801c001bd03c903c703c503c303c103bf03bd03bc000e01b603ba03b901b2029e01ac03b203b101a903b001a603ae03ac03aa03a803a503a303a100ed039f039d01a0039a0398029800030394014f014e014a039301490134019b02910199038f038c038b028e0389038703850383038101460145028a0190018d037b037a0378028302810377027e0188018703740186027b01010370036e036d036c036a036900d400d20273036803670365036302710361035f035d0176012f035b0359012e012d01400356012b01290174017201700127016e016c03530352026902670265012500fe0169034f0167034d0165034b034903470164034402620342016103410259033f033d015e03390255) (by decide +kernel) (by decide +kernel)) (z602Ok.routeTo (v:=(q105xRight.drop 136)) (code:=0x00c40251050200c0024f024b00bc0122050004fe0249024800b80331033004fb00b304f70121032c04f402410505009c009200fc011f04ec04ea04e804e6023d008f04e30321023904de04dd04db04d904d704d504d204d000870085023104ce04cc04ca022f04c80080031e031c04c50229022704c304c1031604be04bd04b904b804b60224007904b404b10221011c021f030f04ab04a904a704a504a204a0021d021c0069049d049b0499049703080504021a011903070306021902160214011703010491048d048b0489048704850484048204800210020f020e020d020c020b020a0209047a0478047504730471046f046d046b0052046904640462020602050204045d045b04590457045504530451044f02eb0201044b0449044801ff044401fd01fc01fb01f7011401f30111043e02e1043b04380436043404320430042e042d01f1042b0428042602d701ed01ec01eb01590158042001e402cf041b0419041702cb041404120410040e040c040a0408040704050403040101e103fe02bd03fc03fa03f703f403f202b903ef03ed01dc02b603eb002503ea03e9002301da01d901d80155015401d503e602b302b203e303e101d103df03dd03db03d903d703d603d403d203d101c7010e02aa01c403cf03ce03cc01c103cb03ca03c803c603c403c203c003be01b803bb02a402a201b401b303b703b403b301ab01aa01a801a703af03ad03ab03a903a603a403a200ee03a0039e039c039b03990397039603950001019f014b0293019d014803920107019a0390019701960195038a03880386038403820380028c01940287037d037c018a037902840282027f037601890375010400dd018401020277036f01820181036b017f00d500d3017e017d017c03660364027203620360035e01770142035c035a0141035802700357012c012a017501730171016f00cd016d0354016b026a02680266035100ff026303500168034e0166034c034a03480346034501630343025c025b025a0340033e015f033a0256) (by decide +kernel) (by decide +kernel))
def z612 : Cubes := (q115xInput.drop 129)
theorem z612Ok : Cover pMidSix .small 119 z612 :=
  (q115xDone.slice (offset:=129) (m:=119) (by decide +kernel)).apply (z602Ok.routeTo (v:=(q115xLeft.drop 129)) (code:=0x050100be00b500aa04f20327009d0096008c008a0089008800830081007e007c03140313007700750074006f04ad030b0309006702ff02fa02f802f602f502f30053004f02f102f00466015b045f02ec0200044c004002e60445003a01f801f402df02dd01f202da003301f00031003002d60421041d041c02cc02c902c802c602c402c202c002be03f80029013b01d602b401cf001301be00f6000c013702a301b503b501af01a4029a000701a200f400f2000600ef00ec00ea02960002019e039100e601470193037f028500e1018500dc00db00da00d902790278027500d700d600cc00cb00ca00c90126025d) (by decide +kernel) (by decide +kernel)) (z602Ok.routeTo (v:=(q115xRight.drop 129)) (code:=0x024d024c024600ab012003280326024004d3008b023402330232022c04c7007d031504b20312007603110070011d030c030a021b048f02fb02f902f7047602f40208005002f2046702ef0043020202ed02ea02e9004102e7011501fa01f901f502e002de02dc02db00340032042201ef01ee015702d102d002cd02ca01e302c702c502c302c102bf02bb01e001530110010f01d0001401bf000f01b70150010c010b01b0010a01a501a3029903a700f500f301a10005000400eb0297029501080198028f028d02890192018e018b027c037303720183037101030100027600d80180026d0355026c026b026400fd) (by decide +kernel) (by decide +kernel))
def z613 : Cubes := (q120xInput.drop 193)
theorem z613Ok : Cover pMidSix .small 3 z613 :=
  (q120xDone.slice (offset:=193) (m:=3) (by decide +kernel)).apply (z602Ok.routeTo (v:=(q120xLeft.drop 193)) (code:=0x00710465004a) (by decide +kernel) (by decide +kernel)) (z602Ok.routeTo (v:=(q120xRight.drop 193)) (code:=0x007b0060005f) (by decide +kernel) (by decide +kernel))
def z614 : Cubes := z603.append 109 z604
theorem z614Ok : Cover pMidSix .small 118 z614 :=
  z603Ok.append z604Ok
def z615 : Cubes := z605.append 40 z606
theorem z615Ok : Cover pMidSix .small 59 z615 :=
  z605Ok.append z606Ok
def z616 : Cubes := z607.append 20 z608
theorem z616Ok : Cover pMidSix .small 22 z616 :=
  z607Ok.append z608Ok
def z617 : Cubes := z609.append 1 z610
theorem z617Ok : Cover pMidSix .small 153 z617 :=
  z609Ok.append z610Ok
def z618 : Cubes := z611.append 370 z612
theorem z618Ok : Cover pMidSix .small 489 z618 :=
  z611Ok.append z612Ok
def z619 : Cubes := z614.append 118 z615
theorem z619Ok : Cover pMidSix .small 177 z619 :=
  z614Ok.append z615Ok
def z620 : Cubes := z616.append 22 z617
theorem z620Ok : Cover pMidSix .small 175 z620 :=
  z616Ok.append z617Ok
def z621 : Cubes := z618.append 489 z613
theorem z621Ok : Cover pMidSix .small 492 z621 :=
  z618Ok.append z613Ok
def z622 : Cubes := z619.append 177 z620
theorem z622Ok : Cover pMidSix .small 352 z622 :=
  z619Ok.append z620Ok
def z623 : Cubes := z622.append 352 z621
theorem z623Ok : Cover pMidSix .small 844 z623 :=
  z622Ok.append z621Ok
def z624 : Cubes := (q36xInput.drop 154)
theorem z624Ok : Cover pMidSix .small 65 z624 :=
  (q36xDone.slice (a:=154) (m:=65) (by decide +kernel)).cover
def z625 : Cubes := (q55xInput.drop 60)
theorem z625Ok : Cover pMidSix .small 2 z625 :=
  (q55xDone.slice (a:=60) (m:=2) (by decide +kernel)).cover
def z626 : Cubes := (q70xInput.drop 136)
theorem z626Ok : Cover pMidSix .small 25 z626 :=
  (q70xDone.slice (a:=136) (m:=25) (by decide +kernel)).cover
def z627 : Cubes := (q73xInput.drop 47)
theorem z627Ok : Cover pMidSix .small 2 z627 :=
  (q73xDone.slice (a:=47) (m:=2) (by decide +kernel)).cover
def z628 : Cubes := (q75xInput.drop 135)
theorem z628Ok : Cover pMidSix .small 2 z628 :=
  (q75xDone.slice (a:=135) (m:=2) (by decide +kernel)).cover
def z629 : Cubes := (q77xInput.drop 22)
theorem z629Ok : Cover pMidSix .small 1 z629 :=
  (q77xDone.slice (a:=22) (m:=1) (by decide +kernel)).cover
def z630 : Cubes := (q81xInput.drop 4)
theorem z630Ok : Cover pMidSix .small 1 z630 :=
  (q81xDone.slice (a:=4) (m:=1) (by decide +kernel)).cover
def z631 : Cubes := (q95xInput.drop 510)
theorem z631Ok : Cover pMidSix .small 2 z631 :=
  (q95xDone.slice (offset:=510) (m:=2) (by decide +kernel)).apply (z623Ok.routeTo (v:=(q95xLeft.drop 510)) (code:=0x01690166) (by decide +kernel) (by decide +kernel)) (z623Ok.routeTo (v:=(q95xRight.drop 510)) (code:=0x01750167) (by decide +kernel) (by decide +kernel))
def z632 : Cubes := (q96xInput.drop 0)
theorem z632Ok : Cover pMidSix .small 223 z632 :=
  (q96xDone.slice (offset:=0) (m:=223) (by decide +kernel)).apply (z623Ok.routeTo (v:=(q96xLeft.drop 0)) (code:=0x02d002cc02cb0063005d02c802c6005702c4005500530051004f004d004b0040003e02be02bd0154015302bc034302bb0342003a014c014b02b702b502b302b102af02ac02aa02a802a7033e02a602a502a202a0029e029d029b0139028b0289028702860285028402830282028102800331027e0330027d027c032f027b0133003102750131032e026d026b02690267026502630261025f0128002d032c025d025a0259025703270024011e023b02390238023703180236023402330232023102300314022f022e022d001b022a011900140224030d030c0221021f030a021d021b0219021702150213021202100304020e020c010f0209001202030201000e01eb01ea01e901e8010601e701e6000601e502fd01e401e301e201e101e001df01de01dd01dc01db02fb00f7000300ab01d600f100bc02f601d401d201d001ce01cc02f402f202f002ef01c901c802ec01c601c401c202eb01c001be01bd008300e702e502e4007202e301a901a802e201a701a601a501a401a301a201a101a000b40080019e019d02df02dd02da02d8019601940191018f018d018b0187018501830181007d007c007b0173017201710170016f016e016d016c016b016a) (by decide +kernel) (by decide +kernel)) (z623Ok.routeTo (v:=(q96xRight.drop 0)) (code:=0x02d102ce00650064005e02c902c7005802c50056005400520050004e004c0041003f02c302c200450044015a02c0004303450042003d003c02b802b602b402b202b002ad02ab02a90340033f033d003702a302a1029f0038029c029a029902970296029502940293029202910290028f0338028d03370336028c03350334013d003202760273026f026e026c026a026802660264026202600129002e032d025e025b032802580256002501220322024f024e024d024c024b02490248024702460245031e02440243031d001c023d001f001d0112030e022302220220030b021e021c021a02180216021403050211020f0303020d020b020a001902040202000f01fc030001fb01fa01f901f801f7000901f602ff01f501f401f301f201f101f001ef01ee01ed01ec02fe0008000700b001d700f2000202f701d501d301d101cf01cd02f502f302f101cb01ca02ee02ed01c701c501c301c102ea01bf000001bc01b902e801b6007301b501b402e701b301b201b101b001af01ae02e601ad01ac00b5019f00dc02e102e002de019802d90197019501920190018e018c018801860184018200d4017e017d017b02d6017a02d5017902d401780177017602d3) (by decide +kernel) (by decide +kernel))
def z633 : Cubes := (q105xInput.drop 506)
theorem z633Ok : Cover pMidSix .small 6 z633 :=
  (q105xDone.slice (offset:=506) (m:=6) (by decide +kernel)).apply (z623Ok.routeTo (v:=(q105xLeft.drop 506)) (code:=0x00d000ce00cd016301620160) (by decide +kernel) (by decide +kernel)) (z623Ok.routeTo (v:=(q105xRight.drop 506)) (code:=0x00d100cf00c7016400ca0161) (by decide +kernel) (by decide +kernel))
def z634 : Cubes := (q106xInput.drop 0)
theorem z634Ok : Cover pMidSix .small 114 z634 :=
  (q106xDone.slice (offset:=0) (m:=114) (by decide +kernel)).apply (z623Ok.routeTo (v:=(q106xLeft.drop 0)) (code:=0x006b0066015f03470061005b0059015b004902c1003b015803440151014d014a0147009c014501430140013e00c6013c0034028a0137013500c502770132012f002f012c0270012a032a025c02550324002c002b034902530125024a031f031c01200021031a009102350315031303100015011602270226022501130308030601100205000d000c000b01fe01fd0108030100af01040102010000fe00fc00fa02fc000400c000f500ae00ac01da02f800f300aa00ee000100a800b800a602e901ba008400e500a400b200a202dc02db019300d800d6018900a0009e017f00d3017400d2) (by decide +kernel) (by decide +kernel)) (z623Ok.routeTo (v:=(q106xRight.drop 0)) (code:=0x006c006702cd03480062005c005a0346004a0046015902bf01550152014e03410148009d014601440141033a028e00970332009502880136027f009402740130012e012d0271012b032b03290326032501270126034a02540252032103200242012100220020009203170316011b001a0117001300c400c3030f01140309030701110011010c010b010a000a00c20302008b000501050103010100ff00fd00fb00f900f800f602fa00bf00bd008902f900f400bb00ef00ea00ba00b900b600e901bb008500e600b300dd00a300db019c00da00d900d7018a00d5009f0180006e007e006d) (by decide +kernel) (by decide +kernel))
def z635 : Cubes := (q115xInput.drop 248)
theorem z635Ok : Cover pMidSix .small 77 z635 :=
  (q115xDone.slice (offset:=248) (m:=77) (by decide +kernel)).apply (z623Ok.routeTo (v:=(q115xLeft.drop 248)) (code:=0x00690068005f015e015c00470156014f003902b902ae00360035033b009b029800990098013a01380033027900300272002a00290028002703230240023e031b001e0319011d011c022b011a03120311001800160228011502080206001001ff0109010700ad01d901d800f00075007400a900a701b700e801ab00e400e200710070006f00a500a1019a019902d70168016500cc00cb00c900c8) (by decide +kernel) (by decide +kernel)) (z623Ok.routeTo (v:=(q115xRight.drop 248)) (code:=0x006a02cf006002ca015d00480157015002ba0149014202a4033c013f0339009a034b0333013b00960134027a02780093025102500124012300260241023f0023011f023c0090023a022c008f008e008d011800170229008c010e0207010d020000c1008a00be00880087008600ed00ec00eb00b701b80082008101aa00e300e100e000df00de00b1019b007f017c02d2007a0079007800770076) (by decide +kernel) (by decide +kernel))
def z636 : Cubes := z624.append 65 z625
theorem z636Ok : Cover pMidSix .small 67 z636 :=
  z624Ok.append z625Ok
def z637 : Cubes := z626.append 25 z627
theorem z637Ok : Cover pMidSix .small 27 z637 :=
  z626Ok.append z627Ok
def z638 : Cubes := z628.append 2 z629
theorem z638Ok : Cover pMidSix .small 3 z638 :=
  z628Ok.append z629Ok
def z639 : Cubes := z630.append 1 z631
theorem z639Ok : Cover pMidSix .small 3 z639 :=
  z630Ok.append z631Ok
def z640 : Cubes := z632.append 223 z633
theorem z640Ok : Cover pMidSix .small 229 z640 :=
  z632Ok.append z633Ok
def z641 : Cubes := z634.append 114 z635
theorem z641Ok : Cover pMidSix .small 191 z641 :=
  z634Ok.append z635Ok
def z642 : Cubes := z636.append 67 z637
theorem z642Ok : Cover pMidSix .small 94 z642 :=
  z636Ok.append z637Ok
def z643 : Cubes := z638.append 3 z639
theorem z643Ok : Cover pMidSix .small 6 z643 :=
  z638Ok.append z639Ok
def z644 : Cubes := z640.append 229 z641
theorem z644Ok : Cover pMidSix .small 420 z644 :=
  z640Ok.append z641Ok
def z645 : Cubes := z642.append 94 z643
theorem z645Ok : Cover pMidSix .small 100 z645 :=
  z642Ok.append z643Ok
def z646 : Cubes := z645.append 100 z644
theorem z646Ok : Cover pMidSix .small 520 z646 :=
  z645Ok.append z644Ok
def z647 : Cubes := (q36xInput.drop 219)
theorem z647Ok : Cover pMidSix .small 19 z647 :=
  (q36xDone.slice (a:=219) (m:=19) (by decide +kernel)).cover
def z648 : Cubes := (q70xInput.drop 161)
theorem z648Ok : Cover pMidSix .small 15 z648 :=
  (q70xDone.slice (a:=161) (m:=15) (by decide +kernel)).cover
def z649 : Cubes := (q77xInput.drop 23)
theorem z649Ok : Cover pMidSix .small 1 z649 :=
  (q77xDone.slice (a:=23) (m:=1) (by decide +kernel)).cover
def z650 : Cubes := (q81xInput.drop 5)
theorem z650Ok : Cover pMidSix .small 1 z650 :=
  (q81xDone.slice (a:=5) (m:=1) (by decide +kernel)).cover
def z651 : Cubes := (q96xInput.drop 223)
theorem z651Ok : Cover pMidSix .small 55 z651 :=
  (q96xDone.slice (offset:=223) (m:=55) (by decide +kernel)).apply (z646Ok.routeTo (v:=(q96xLeft.drop 223)) (code:=0x005e003c00350033013e01b4013b0134002d002b01ae01ff002a01ab01a701fb0027002201a20021019a001c019900f50195019301ee01ec01eb0186018501e000dd0014018301df004e017b01da000b000900080175004b01d4016201cb015301c2004700460043004201490061) (by decide +kernel) (by decide +kernel)) (z646Ok.routeTo (v:=(q96xRight.drop 223)) (code:=0x005f003d00390038003701b50031002f002e002c01b10133013201b001a801fc0028002301f80025019b001d01f0001b0196019401ef01ed0019018d018c01e801890015018801e701dc017c01db000c000a001101810172016301d301cd015401c30152014f014c014b01c10041) (by decide +kernel) (by decide +kernel))
def z652 : Cubes := (q106xInput.drop 114)
theorem z652Ok : Cover pMidSix .small 82 z652 :=
  (q106xDone.slice (offset:=114) (m:=82) (by decide +kernel)).apply (z646Ok.routeTo (v:=(q106xLeft.drop 114)) (code:=0x003a0036005b005a01310201012e0127002901aa01240123011f011d011700600026002401a301f401090107001e010100f3001a00ec005001e500e700e101e10013018000d800ca000f000d00c30174017301d600be00bc0006017100ba00b800b200ad016600a8016100a700a001d1009d009b009501cf015e015a00930092009001c9008b01c70157005c0081007f007d0077007300440070006e01c0006201bd01bb) (by decide +kernel) (by decide +kernel)) (z646Ok.routeTo (v:=(q106xRight.drop 114)) (code:=0x003b013f01b2020201af0130012f012801fe0126012501a90120011e01fa01a401f701f600570115010a0108001f019d00f4019000ed0051018700e800e201e201de001000d900cb00c6000e01d9000701d700c200bf00bd00bb0005017000b900b300ae000300a9000101d200a1009f009e009c009601d00000015b015901cc009101ca008c01c8008201c400480080007e007800740045014a006f0147014601be01bc) (by decide +kernel) (by decide +kernel))
def z653 : Cubes := (q115xInput.drop 325)
theorem z653Ok : Cover pMidSix .small 123 z653 :=
  (q115xDone.slice (offset:=325) (m:=123) (by decide +kernel)).apply (z646Ok.routeTo (v:=(q115xLeft.drop 325)) (code:=0x0207003f0206003e01b7014000340032013d020301390137013600300200012d012b012901fd0121011b011a011801a5005801f50114011301120110019f010d010b019e0105010301020020019c010000ff00fe00fc00fa00f800f600f100ef0191018e0017001601ea01e901e600eb00e900e500e300df00de01e300db01dd0012017e017d00d600d400d200d000ce00cc00c900c7017900c4017701d800c000b600b4016e016c016a00b001690167000401d500ab016400aa00a600a400a200990097009401ce005d008f008d0089008701c601c500830155007b0079015101500071014d006c006a006800660064014801450143) (by decide +kernel) (by decide +kernel)) (z646Ok.routeTo (v:=(q115xRight.drop 325)) (code:=0x01ba0040014201b901b8014101b602050204013c013a013801b3013501ad01ac012c012a012201a6011c00590119011601f90056005501a101a00111010f010e010c01f30106010401f201f1005400530198019700fd00fb00f900f700f200f00192018f001800ee018b018a005201e400ea00e600e400e00184004f00dc018200da017f004d00d700d500d300d100cf00cd017a00c8004c00c50178017600c100b700b5016f016d016b00b100af016800ac00020165004a0049016000a500a3009a0098015f015d015c0158008e008a00880086008500840156007c007a007600750072014e006d006b006900670065006301bf0144) (by decide +kernel) (by decide +kernel))
def z654 : Cubes := z647.append 19 z648
theorem z654Ok : Cover pMidSix .small 34 z654 :=
  z647Ok.append z648Ok
def z655 : Cubes := z649.append 1 z650
theorem z655Ok : Cover pMidSix .small 2 z655 :=
  z649Ok.append z650Ok
def z656 : Cubes := z651.append 55 z652
theorem z656Ok : Cover pMidSix .small 137 z656 :=
  z651Ok.append z652Ok
def z657 : Cubes := z654.append 34 z655
theorem z657Ok : Cover pMidSix .small 36 z657 :=
  z654Ok.append z655Ok
def z658 : Cubes := z656.append 137 z653
theorem z658Ok : Cover pMidSix .small 260 z658 :=
  z656Ok.append z653Ok
def z659 : Cubes := z657.append 36 z658
theorem z659Ok : Cover pMidSix .small 296 z659 :=
  z657Ok.append z658Ok
def z660 : Cubes := (q36xInput.drop 238)
theorem z660Ok : Cover pMidSix .small 17 z660 :=
  (q36xDone.slice (a:=238) (m:=17) (by decide +kernel)).cover
def z661 : Cubes := (q70xInput.drop 176)
theorem z661Ok : Cover pMidSix .small 11 z661 :=
  (q70xDone.slice (a:=176) (m:=11) (by decide +kernel)).cover
def z662 : Cubes := (q75xInput.drop 137)
theorem z662Ok : Cover pMidSix .small 2 z662 :=
  (q75xDone.slice (a:=137) (m:=2) (by decide +kernel)).cover
def z663 : Cubes := (q77xInput.drop 24)
theorem z663Ok : Cover pMidSix .small 1 z663 :=
  (q77xDone.slice (a:=24) (m:=1) (by decide +kernel)).cover
def z664 : Cubes := (q81xInput.drop 6)
theorem z664Ok : Cover pMidSix .small 1 z664 :=
  (q81xDone.slice (a:=6) (m:=1) (by decide +kernel)).cover
def z665 : Cubes := (q96xInput.drop 278)
theorem z665Ok : Cover pMidSix .small 23 z665 :=
  (q96xDone.slice (offset:=278) (m:=23) (by decide +kernel)).apply (z659Ok.routeTo (v:=(q96xLeft.drop 278)) (code:=0x000c000700a900a40110000400020106010301020096010101000046004500f60087003200140023005d005c005b) (by decide +kernel) (by decide +kernel)) (z659Ok.routeTo (v:=(q96xRight.drop 278)) (code:=0x000f000800aa0051009e00060003009d009c009b00490099010d004800220093008800e7006f0024005e00ae00ad) (by decide +kernel) (by decide +kernel))
def z666 : Cubes := (q106xInput.drop 196)
theorem z666Ok : Cover pMidSix .small 89 z666 :=
  (q106xDone.slice (offset:=196) (m:=89) (by decide +kernel)).apply (z659Ok.routeTo (v:=(q106xLeft.drop 196)) (code:=0x000b0124000a00090122005800570056011e0054011c011a005200a601180116004e001d004c0114004b0005001c010e010b010901070104000100ff00fd00fb004300f800f7003f00f5000000f2009000ef00ed008e00eb008d003a00380037003600e400e200e0003400dc00860030002f00d8007f00d600d1007a00cd002e00cb007800ca00c800c6007000c3006e002c00c100bf00bd006800670066002a00b900b700b50060005f002500b300b100af) (by decide +kernel) (by decide +kernel)) (z659Ok.routeTo (v:=(q106xRight.drop 196)) (code:=0x00210125005900ac012300ab0121001f011f0055011d011b0053005001190117004f001e00a101150113004a010f009a010c010a010801050047004400fe00fc00fa00f900410040003e00f400f3009100f000ee003c00ec00ea003b003900e90018008a00e300e100dd003300db003100160083008000d700d200cf00ce00cc002d0079007700c900c700c500c40015006d006b00c000be00bc00bb0013002b00ba00b800b600610027002600b400b200b0) (by decide +kernel) (by decide +kernel))
def z667 : Cubes := (q115xInput.drop 448)
theorem z667Ok : Cover pMidSix .small 36 z667 :=
  (q115xDone.slice (offset:=448) (m:=36) (by decide +kernel)).apply (z659Ok.routeTo (v:=(q115xLeft.drop 448)) (code:=0x0012001001270126002000a7004d00a2009f011100970095004200f10092003d00e800e600e500df00de00d900840081007d00d400d300d000750073007100c20069006400630062) (by decide +kernel) (by decide +kernel)) (z659Ok.routeTo (v:=(q115xRight.drop 448)) (code:=0x005a0011000e000d012000a800a500a300a001120098001b0094001a0019008f008c008b00170035008900da00850082007e00d5007c007b007600740072006c006a006500290028) (by decide +kernel) (by decide +kernel))
def z668 : Cubes := z660.append 17 z661
theorem z668Ok : Cover pMidSix .small 28 z668 :=
  z660Ok.append z661Ok
def z669 : Cubes := z662.append 2 z663
theorem z669Ok : Cover pMidSix .small 3 z669 :=
  z662Ok.append z663Ok
def z670 : Cubes := z664.append 1 z665
theorem z670Ok : Cover pMidSix .small 24 z670 :=
  z664Ok.append z665Ok
def z671 : Cubes := z666.append 89 z667
theorem z671Ok : Cover pMidSix .small 125 z671 :=
  z666Ok.append z667Ok
def z672 : Cubes := z668.append 28 z669
theorem z672Ok : Cover pMidSix .small 31 z672 :=
  z668Ok.append z669Ok
def z673 : Cubes := z670.append 24 z671
theorem z673Ok : Cover pMidSix .small 149 z673 :=
  z670Ok.append z671Ok
def z674 : Cubes := z672.append 31 z673
theorem z674Ok : Cover pMidSix .small 180 z674 :=
  z672Ok.append z673Ok
def z675 : Cubes := (q36xInput.drop 255)
theorem z675Ok : Cover pMidSix .small 1 z675 :=
  (q36xDone.slice (a:=255) (m:=1) (by decide +kernel)).cover
def z676 : Cubes := (q37xInput.drop 0)
theorem z676Ok : Cover pMidSix .small 8 z676 :=
  (q37xDone.slice (a:=0) (m:=8) (by decide +kernel)).cover
def z677 : Cubes := (q70xInput.drop 187)
theorem z677Ok : Cover pMidSix .small 7 z677 :=
  (q70xDone.slice (a:=187) (m:=7) (by decide +kernel)).cover
def z678 : Cubes := (q75xInput.drop 139)
theorem z678Ok : Cover pMidSix .small 3 z678 :=
  (q75xDone.slice (a:=139) (m:=3) (by decide +kernel)).cover
def z679 : Cubes := (q77xInput.drop 25)
theorem z679Ok : Cover pMidSix .small 1 z679 :=
  (q77xDone.slice (a:=25) (m:=1) (by decide +kernel)).cover
def z680 : Cubes := (q96xInput.drop 301)
theorem z680Ok : Cover pMidSix .small 44 z680 :=
  (q96xDone.slice (offset:=301) (m:=44) (by decide +kernel)).apply (z674Ok.routeTo (v:=(q96xLeft.drop 301)) (code:=0x000c000b000800050003008700ac007d007c00ab007b0079003000a8007200710070006f00a7006e00630016005e005d005c0059009e009d00140050004f004e004d004c004b0095004a0049004100920040003f0091003e) (by decide +kernel) (by decide +kernel)) (z674Ok.routeTo (v:=(q96xRight.drop 301)) (code:=0x001c000f000900070004008b00ae008200810080007f0031001e0078007700760075002f00a9007400690068006700a40066006000a300a200570056009c0055009b00540053009800520051004700940046009300450044) (by decide +kernel) (by decide +kernel))
def z681 : Cubes := (q106xInput.drop 285)
theorem z681Ok : Cover pMidSix .small 27 z681 :=
  (q106xDone.slice (offset:=285) (m:=27) (by decide +kernel)).apply (z674Ok.routeTo (v:=(q106xLeft.drop 285)) (code:=0x001d00b00006008800020033007e000100320073002c0017002a002800a5006100a1009f005a0058009900960024003b003900370023) (by decide +kernel) (by decide +kernel)) (z674Ok.routeTo (v:=(q106xRight.drop 285)) (code:=0x001000b100af001b003500ad0019007a00aa002e002d0018002b002900a60062005f00a000260025009a00970048003c003a0038001f) (by decide +kernel) (by decide +kernel))
def z682 : Cubes := (q115xInput.drop 484)
theorem z682Ok : Cover pMidSix .small 19 z682 :=
  (q115xDone.slice (offset:=484) (m:=19) (by decide +kernel)).apply (z674Ok.routeTo (v:=(q115xLeft.drop 484)) (code:=0x00b300b20036008e008c00890085001a00340027006b00000064005b0042003d002200210020) (by decide +kernel) (by decide +kernel)) (z674Ok.routeTo (v:=(q115xRight.drop 484)) (code:=0x000e000d000a008f008d008a008600840083006d006c006a0065001500430090001300120011) (by decide +kernel) (by decide +kernel))
def z683 : Cubes := z675.append 1 z676
theorem z683Ok : Cover pMidSix .small 9 z683 :=
  z675Ok.append z676Ok
def z684 : Cubes := z677.append 7 z678
theorem z684Ok : Cover pMidSix .small 10 z684 :=
  z677Ok.append z678Ok
def z685 : Cubes := z679.append 1 z680
theorem z685Ok : Cover pMidSix .small 45 z685 :=
  z679Ok.append z680Ok
def z686 : Cubes := z681.append 27 z682
theorem z686Ok : Cover pMidSix .small 46 z686 :=
  z681Ok.append z682Ok
def z687 : Cubes := z683.append 9 z684
theorem z687Ok : Cover pMidSix .small 19 z687 :=
  z683Ok.append z684Ok
def z688 : Cubes := z685.append 45 z686
theorem z688Ok : Cover pMidSix .small 91 z688 :=
  z685Ok.append z686Ok
def z689 : Cubes := z687.append 19 z688
theorem z689Ok : Cover pMidSix .small 110 z689 :=
  z687Ok.append z688Ok
def z690 : Cubes := (q70xInput.drop 194)
theorem z690Ok : Cover pMidSix .small 3 z690 :=
  (q70xDone.slice (a:=194) (m:=3) (by decide +kernel)).cover
def z691 : Cubes := (q75xInput.drop 142)
theorem z691Ok : Cover pMidSix .small 1 z691 :=
  (q75xDone.slice (a:=142) (m:=1) (by decide +kernel)).cover
def z692 : Cubes := (q77xInput.drop 26)
theorem z692Ok : Cover pMidSix .small 1 z692 :=
  (q77xDone.slice (a:=26) (m:=1) (by decide +kernel)).cover
def z693 : Cubes := (q96xInput.drop 345)
theorem z693Ok : Cover pMidSix .small 19 z693 :=
  (q96xDone.slice (offset:=345) (m:=19) (by decide +kernel)).apply (z689Ok.routeTo (v:=(q96xLeft.drop 345)) (code:=0x0007006a0069003d0004003b006700660056005300520034006400630062004a00490045005e) (by decide +kernel) (by decide +kernel)) (z689Ok.routeTo (v:=(q96xRight.drop 345)) (code:=0x00110059006b00060005000300680058003c000200550001005100500000004c00610046005f) (by decide +kernel) (by decide +kernel))
def z694 : Cubes := (q106xInput.drop 312)
theorem z694Ok : Cover pMidSix .small 17 z694 :=
  (q106xDone.slice (offset:=312) (m:=17) (by decide +kernel)).apply (z689Ok.routeTo (v:=(q106xLeft.drop 312)) (code:=0x0012006c001300350032004d0030002e002c004b002700480023001e0041005d005b) (by decide +kernel) (by decide +kernel)) (z689Ok.routeTo (v:=(q106xRight.drop 312)) (code:=0x0008006d00650036004f004e0031002f002d002b00280060000e001f00420040005c) (by decide +kernel) (by decide +kernel))
def z695 : Cubes := (q115xInput.drop 503)
theorem z695Ok : Cover pMidSix .small 9 z695 :=
  (q115xDone.slice (offset:=503) (m:=9) (by decide +kernel)).apply (z689Ok.routeTo (v:=(q115xLeft.drop 503)) (code:=0x00210020001c001a00440018001600140043) (by decide +kernel) (by decide +kernel)) (z689Ok.routeTo (v:=(q115xRight.drop 503)) (code:=0x000c000b001d001b000a0019001700150009) (by decide +kernel) (by decide +kernel))
def z696 : Cubes := (q116xInput.drop 0)
theorem z696Ok : Cover pMidSix .small 10 z696 :=
  (q116xDone.slice (offset:=0) (m:=10) (by decide +kernel)).apply (z689Ok.routeTo (v:=(q116xLeft.drop 0)) (code:=0x005a003e003a00390037000f0029002500240022) (by decide +kernel) (by decide +kernel)) (z689Ok.routeTo (v:=(q116xRight.drop 0)) (code:=0x0010003f0057005400380033002a00260047000d) (by decide +kernel) (by decide +kernel))
def z697 : Cubes := z690.append 3 z691
theorem z697Ok : Cover pMidSix .small 4 z697 :=
  z690Ok.append z691Ok
def z698 : Cubes := z692.append 1 z693
theorem z698Ok : Cover pMidSix .small 20 z698 :=
  z692Ok.append z693Ok
def z699 : Cubes := z694.append 17 z695
theorem z699Ok : Cover pMidSix .small 26 z699 :=
  z694Ok.append z695Ok
def z700 : Cubes := z697.append 4 z698
theorem z700Ok : Cover pMidSix .small 24 z700 :=
  z697Ok.append z698Ok
def z701 : Cubes := z699.append 26 z696
theorem z701Ok : Cover pMidSix .small 36 z701 :=
  z699Ok.append z696Ok
def z702 : Cubes := z700.append 24 z701
theorem z702Ok : Cover pMidSix .small 60 z702 :=
  z700Ok.append z701Ok
def z703 : Cubes := (q37xInput.drop 8)
theorem z703Ok : Cover pMidSix .small 6 z703 :=
  (q37xDone.slice (a:=8) (m:=6) (by decide +kernel)).cover
def z704 : Cubes := (q70xInput.drop 197)
theorem z704Ok : Cover pMidSix .small 1 z704 :=
  (q70xDone.slice (a:=197) (m:=1) (by decide +kernel)).cover
def z705 : Cubes := (q75xInput.drop 143)
theorem z705Ok : Cover pMidSix .small 1 z705 :=
  (q75xDone.slice (a:=143) (m:=1) (by decide +kernel)).cover
def z706 : Cubes := (q96xInput.drop 364)
theorem z706Ok : Cover pMidSix .small 2 z706 :=
  (q96xDone.slice (offset:=364) (m:=2) (by decide +kernel)).apply (z702Ok.routeTo (v:=(q96xLeft.drop 364)) (code:=0x0036001d) (by decide +kernel) (by decide +kernel)) (z702Ok.routeTo (v:=(q96xRight.drop 364)) (code:=0x0004001f) (by decide +kernel) (by decide +kernel))
def z707 : Cubes := (q106xInput.drop 329)
theorem z707Ok : Cover pMidSix .small 19 z707 :=
  (q106xDone.slice (offset:=329) (m:=19) (by decide +kernel)).apply (z702Ok.routeTo (v:=(q106xLeft.drop 329)) (code:=0x00030017003a001500130011000f00370023002100090035003300320030002e002b00050018) (by decide +kernel) (by decide +kernel)) (z702Ok.routeTo (v:=(q106xRight.drop 329)) (code:=0x0028003b00270016001400390010003800240022000a00080034001c0031002f002c002a0019) (by decide +kernel) (by decide +kernel))
def z708 : Cubes := (q116xInput.drop 10)
theorem z708Ok : Cover pMidSix .small 9 z708 :=
  (q116xDone.slice (offset:=10) (m:=9) (by decide +kernel)).apply (z702Ok.routeTo (v:=(q116xLeft.drop 10)) (code:=0x00020001000e000c000b00070006002d001a) (by decide +kernel) (by decide +kernel)) (z702Ok.routeTo (v:=(q116xRight.drop 10)) (code:=0x001200260025000d0020001e001b00000029) (by decide +kernel) (by decide +kernel))
def z709 : Cubes := z703.append 6 z704
theorem z709Ok : Cover pMidSix .small 7 z709 :=
  z703Ok.append z704Ok
def z710 : Cubes := z705.append 1 z706
theorem z710Ok : Cover pMidSix .small 3 z710 :=
  z705Ok.append z706Ok
def z711 : Cubes := z707.append 19 z708
theorem z711Ok : Cover pMidSix .small 28 z711 :=
  z707Ok.append z708Ok
def z712 : Cubes := z709.append 7 z710
theorem z712Ok : Cover pMidSix .small 10 z712 :=
  z709Ok.append z710Ok
def z713 : Cubes := z712.append 10 z711
theorem z713Ok : Cover pMidSix .small 38 z713 :=
  z712Ok.append z711Ok
def z714 : Cubes := (q37xInput.drop 14)
theorem z714Ok : Cover pMidSix .small 2 z714 :=
  (q37xDone.slice (a:=14) (m:=2) (by decide +kernel)).cover
def z715 : Cubes := (q70xInput.drop 198)
theorem z715Ok : Cover pMidSix .small 1 z715 :=
  (q70xDone.slice (a:=198) (m:=1) (by decide +kernel)).cover
def z716 : Cubes := (q96xInput.drop 366)
theorem z716Ok : Cover pMidSix .small 6 z716 :=
  (q96xDone.slice (offset:=366) (m:=6) (by decide +kernel)).apply (z713Ok.routeTo (v:=(q96xLeft.drop 366)) (code:=0x001c0002000000240006000a) (by decide +kernel) (by decide +kernel)) (z713Ok.routeTo (v:=(q96xRight.drop 366)) (code:=0x0005000400010025001e001d) (by decide +kernel) (by decide +kernel))
def z717 : Cubes := (q106xInput.drop 348)
theorem z717Ok : Cover pMidSix .small 7 z717 :=
  (q106xDone.slice (offset:=348) (m:=7) (by decide +kernel)).apply (z713Ok.routeTo (v:=(q106xLeft.drop 348)) (code:=0x0007000300090012000e000d000b) (by decide +kernel) (by decide +kernel)) (z713Ok.routeTo (v:=(q106xRight.drop 348)) (code:=0x001b001a00220021000f001f000c) (by decide +kernel) (by decide +kernel))
def z718 : Cubes := (q116xInput.drop 19)
theorem z718Ok : Cover pMidSix .small 6 z718 :=
  (q116xDone.slice (offset:=19) (m:=6) (by decide +kernel)).apply (z713Ok.routeTo (v:=(q116xLeft.drop 19)) (code:=0x001800160023001300200010) (by decide +kernel) (by decide +kernel)) (z713Ok.routeTo (v:=(q116xRight.drop 19)) (code:=0x001900170015001400110008) (by decide +kernel) (by decide +kernel))
def z719 : Cubes := z714.append 2 z715
theorem z719Ok : Cover pMidSix .small 3 z719 :=
  z714Ok.append z715Ok
def z720 : Cubes := z716.append 6 z717
theorem z720Ok : Cover pMidSix .small 13 z720 :=
  z716Ok.append z717Ok
def z721 : Cubes := z719.append 3 z720
theorem z721Ok : Cover pMidSix .small 16 z721 :=
  z719Ok.append z720Ok
def z722 : Cubes := z721.append 16 z718
theorem z722Ok : Cover pMidSix .small 22 z722 :=
  z721Ok.append z718Ok
def z723 : Cubes := (q37xInput.drop 16)
theorem z723Ok : Cover pMidSix .small 1 z723 :=
  (q37xDone.slice (a:=16) (m:=1) (by decide +kernel)).cover
def z724 : Cubes := (q75xInput.drop 144)
theorem z724Ok : Cover pMidSix .small 2 z724 :=
  (q75xDone.slice (a:=144) (m:=2) (by decide +kernel)).cover
def z725 : Cubes := (q96xInput.drop 372)
theorem z725Ok : Cover pMidSix .small 3 z725 :=
  (q96xDone.slice (offset:=372) (m:=3) (by decide +kernel)).apply (z722Ok.routeTo (v:=(q96xLeft.drop 372)) (code:=0x0008000e0007) (by decide +kernel) (by decide +kernel)) (z722Ok.routeTo (v:=(q96xRight.drop 372)) (code:=0x0001000f0000) (by decide +kernel) (by decide +kernel))
def z726 : Cubes := (q106xInput.drop 355)
theorem z726Ok : Cover pMidSix .small 4 z726 :=
  (q106xDone.slice (offset:=355) (m:=4) (by decide +kernel)).apply (z722Ok.routeTo (v:=(q106xLeft.drop 355)) (code:=0x00060005000d0010) (by decide +kernel) (by decide +kernel)) (z722Ok.routeTo (v:=(q106xRight.drop 355)) (code:=0x0015001400130011) (by decide +kernel) (by decide +kernel))
def z727 : Cubes := (q116xInput.drop 25)
theorem z727Ok : Cover pMidSix .small 4 z727 :=
  (q116xDone.slice (offset:=25) (m:=4) (by decide +kernel)).apply (z722Ok.routeTo (v:=(q116xLeft.drop 25)) (code:=0x000c000a00090003) (by decide +kernel) (by decide +kernel)) (z722Ok.routeTo (v:=(q116xRight.drop 25)) (code:=0x0012000b00040002) (by decide +kernel) (by decide +kernel))
def z728 : Cubes := z723.append 1 z724
theorem z728Ok : Cover pMidSix .small 3 z728 :=
  z723Ok.append z724Ok
def z729 : Cubes := z725.append 3 z726
theorem z729Ok : Cover pMidSix .small 7 z729 :=
  z725Ok.append z726Ok
def z730 : Cubes := z728.append 3 z729
theorem z730Ok : Cover pMidSix .small 10 z730 :=
  z728Ok.append z729Ok
def z731 : Cubes := z730.append 10 z727
theorem z731Ok : Cover pMidSix .small 14 z731 :=
  z730Ok.append z727Ok
def z732 : Cubes := (q75xInput.drop 146)
theorem z732Ok : Cover pMidSix .small 1 z732 :=
  (q75xDone.slice (a:=146) (m:=1) (by decide +kernel)).cover
def z733 : Cubes := (q96xInput.drop 375)
theorem z733Ok : Cover pMidSix .small 7 z733 :=
  (q96xDone.slice (offset:=375) (m:=7) (by decide +kernel)).apply (z731Ok.routeTo (v:=(q96xLeft.drop 375)) (code:=0x0001000400030008000d000c000a) (by decide +kernel) (by decide +kernel)) (z731Ok.routeTo (v:=(q96xRight.drop 375)) (code:=0x000200050000000900070006000b) (by decide +kernel) (by decide +kernel))
def z734 : Cubes := z732.append 1 z733
theorem z734Ok : Cover pMidSix .small 8 z734 :=
  z732Ok.append z733Ok
def z735 : Cubes := (q75xInput.drop 147)
theorem z735Ok : Cover pMidSix .small 2 z735 :=
  (q75xDone.slice (a:=147) (m:=2) (by decide +kernel)).cover
def z736 : Cubes := (q96xInput.drop 382)
theorem z736Ok : Cover pMidSix .small 3 z736 :=
  (q96xDone.slice (offset:=382) (m:=3) (by decide +kernel)).apply (z734Ok.routeTo (v:=(q96xLeft.drop 382)) (code:=0x000700030001) (by decide +kernel) (by decide +kernel)) (z734Ok.routeTo (v:=(q96xRight.drop 382)) (code:=0x000000040002) (by decide +kernel) (by decide +kernel))
def z737 : Cubes := (q116xInput.drop 29)
theorem z737Ok : Cover pMidSix .small 1 z737 :=
  (q116xDone.slice (offset:=29) (m:=1) (by decide +kernel)).apply (z734Ok.routeTo (v:=(q116xLeft.drop 29)) (code:=0x0005) (by decide +kernel) (by decide +kernel)) (z734Ok.routeTo (v:=(q116xRight.drop 29)) (code:=0x0006) (by decide +kernel) (by decide +kernel))
def z738 : Cubes := z735.append 2 z736
theorem z738Ok : Cover pMidSix .small 5 z738 :=
  z735Ok.append z736Ok
def z739 : Cubes := z738.append 5 z737
theorem z739Ok : Cover pMidSix .small 6 z739 :=
  z738Ok.append z737Ok
def z740 : Cubes := (q75xInput.drop 149)
theorem z740Ok : Cover pMidSix .small 1 z740 :=
  (q75xDone.slice (a:=149) (m:=1) (by decide +kernel)).cover
def z741 : Cubes := (q96xInput.drop 385)
theorem z741Ok : Cover pMidSix .small 3 z741 :=
  (q96xDone.slice (offset:=385) (m:=3) (by decide +kernel)).apply (z739Ok.routeTo (v:=(q96xLeft.drop 385)) (code:=0x000000050002) (by decide +kernel) (by decide +kernel)) (z739Ok.routeTo (v:=(q96xRight.drop 385)) (code:=0x000100040003) (by decide +kernel) (by decide +kernel))
def z742 : Cubes := z740.append 1 z741
theorem z742Ok : Cover pMidSix .small 4 z742 :=
  z740Ok.append z741Ok
def z743 : Cubes := (q96xInput.drop 388)
theorem z743Ok : Cover pMidSix .small 2 z743 :=
  (q96xDone.slice (offset:=388) (m:=2) (by decide +kernel)).apply (z742Ok.routeTo (v:=(q96xLeft.drop 388)) (code:=0x00030001) (by decide +kernel) (by decide +kernel)) (z742Ok.routeTo (v:=(q96xRight.drop 388)) (code:=0x00000002) (by decide +kernel) (by decide +kernel))
def z744 : Cubes := (q75xInput.drop 150)
theorem z744Ok : Cover pMidSix .small 1 z744 :=
  (q75xDone.slice (a:=150) (m:=1) (by decide +kernel)).cover
def z745 : Cubes := (q96xInput.drop 390)
theorem z745Ok : Cover pMidSix .small 1 z745 :=
  (q96xDone.slice (offset:=390) (m:=1) (by decide +kernel)).apply (z743Ok.routeTo (v:=(q96xLeft.drop 390)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z743Ok.routeTo (v:=(q96xRight.drop 390)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z746 : Cubes := z744.append 1 z745
theorem z746Ok : Cover pMidSix .small 2 z746 :=
  z744Ok.append z745Ok
def z747 : Cubes := (q96xInput.drop 391)
theorem z747Ok : Cover pMidSix .small 1 z747 :=
  (q96xDone.slice (offset:=391) (m:=1) (by decide +kernel)).apply (z746Ok.routeTo (v:=(q96xLeft.drop 391)) (code:=0x0001) (by decide +kernel) (by decide +kernel)) (z746Ok.routeTo (v:=(q96xRight.drop 391)) (code:=0x0000) (by decide +kernel) (by decide +kernel))
theorem complete : Certified pMidSix .small (start pMidSix .small) :=
  z747Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenSixSmall
