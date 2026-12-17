import FreeOrder.FullInfo.FourSmall.B0001
import FreeOrder.FullInfo.FourSmall.B0002
import FreeOrder.FullInfo.FourSmall.B0003
import FreeOrder.FullInfo.FourSmall.B0004
import FreeOrder.FullInfo.FourSmall.B0005
import FreeOrder.FullInfo.FourSmall.B0006
import FreeOrder.FullInfo.FourSmall.B0007
import FreeOrder.FullInfo.FourSmall.B0008
import FreeOrder.FullInfo.FourSmall.B0009
import FreeOrder.FullInfo.FourSmall.B0010
import FreeOrder.FullInfo.FourSmall.B0011
import FreeOrder.FullInfo.FourSmall.B0012
import FreeOrder.FullInfo.FourSmall.B0013
import FreeOrder.FullInfo.FourSmall.B0014
import FreeOrder.FullInfo.FourSmall.B0015
import FreeOrder.FullInfo.FourSmall.B0016
import FreeOrder.FullInfo.FourSmall.B0017
import FreeOrder.FullInfo.FourSmall.B0018
import FreeOrder.FullInfo.FourSmall.B0019
import FreeOrder.FullInfo.FourSmall.B0020
import FreeOrder.FullInfo.FourSmall.B0021
import FreeOrder.FullInfo.FourSmall.B0022
import FreeOrder.FullInfo.FourSmall.B0023
import FreeOrder.FullInfo.FourSmall.B0024
import FreeOrder.FullInfo.FourSmall.B0025
import FreeOrder.FullInfo.FourSmall.B0026
import FreeOrder.FullInfo.FourSmall.B0027
import FreeOrder.FullInfo.FourSmall.B0028
import FreeOrder.FullInfo.FourSmall.B0029
import FreeOrder.FullInfo.FourSmall.B0030
import FreeOrder.FullInfo.FourSmall.B0031
import FreeOrder.FullInfo.FourSmall.B0032
import FreeOrder.FullInfo.FourSmall.B0033
import FreeOrder.FullInfo.FourSmall.B0034
import FreeOrder.FullInfo.FourSmall.B0035
import FreeOrder.FullInfo.FourSmall.B0036
import FreeOrder.FullInfo.FourSmall.B0037
import FreeOrder.FullInfo.FourSmall.B0038
import FreeOrder.FullInfo.FourSmall.B0039
import FreeOrder.FullInfo.FourSmall.B0040
import FreeOrder.FullInfo.FourSmall.B0041
import FreeOrder.FullInfo.FourSmall.B0042
import FreeOrder.FullInfo.FourSmall.B0043
import FreeOrder.FullInfo.FourSmall.B0044
import FreeOrder.FullInfo.FourSmall.B0045
import FreeOrder.FullInfo.FourSmall.B0046
import FreeOrder.FullInfo.FourSmall.B0047
import FreeOrder.FullInfo.FourSmall.B0048
import FreeOrder.FullInfo.FourSmall.B0049
import FreeOrder.FullInfo.FourSmall.B0050
import FreeOrder.FullInfo.FourSmall.B0051
import FreeOrder.FullInfo.FourSmall.B0052
import FreeOrder.FullInfo.FourSmall.B0053
import FreeOrder.FullInfo.FourSmall.B0054
import FreeOrder.FullInfo.FourSmall.B0055
import FreeOrder.FullInfo.FourSmall.B0056
import FreeOrder.FullInfo.FourSmall.B0057
import FreeOrder.FullInfo.FourSmall.B0058
import FreeOrder.FullInfo.FourSmall.B0059
import FreeOrder.FullInfo.FourSmall.B0060
import FreeOrder.FullInfo.FourSmall.B0061
import FreeOrder.FullInfo.FourSmall.B0062
import FreeOrder.FullInfo.FourSmall.B0063
import FreeOrder.FullInfo.FourSmall.B0064
import FreeOrder.FullInfo.FourSmall.B0065
import FreeOrder.FullInfo.FourSmall.B0066
import FreeOrder.FullInfo.FourSmall.B0067
import FreeOrder.FullInfo.FourSmall.B0068
import FreeOrder.FullInfo.FourSmall.B0069
import FreeOrder.FullInfo.FourSmall.B0070
import FreeOrder.FullInfo.FourSmall.B0071
import FreeOrder.FullInfo.FourSmall.B0072
import FreeOrder.FullInfo.FourSmall.B0073
import FreeOrder.FullInfo.FourSmall.B0074
import FreeOrder.FullInfo.FourSmall.B0075
import FreeOrder.FullInfo.FourSmall.B0076
import FreeOrder.FullInfo.FourSmall.Raw000
import FreeOrder.FullInfo.FourSmall.Raw001
import FreeOrder.FullInfo.MiddleFour
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFourSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q54xInput.drop 0)
theorem z1Ok : Cover pMiddleFour .small 7 z1 :=
  (q54xDone.slice (a:=0) (m:=7) (by decide +kernel)).cover
def z2 : Cubes := (q65xInput.drop 0)
theorem z2Ok : Cover pMiddleFour .small 15 z2 :=
  (q65xDone.slice (a:=0) (m:=15) (by decide +kernel)).cover
def z3 : Cubes := (q69xInput.drop 0)
theorem z3Ok : Cover pMiddleFour .small 8 z3 :=
  (q69xDone.slice (a:=0) (m:=8) (by decide +kernel)).cover
def z4 : Cubes := z1.append 7 z2
theorem z4Ok : Cover pMiddleFour .small 22 z4 :=
  z1Ok.append z2Ok
def z5 : Cubes := z4.append 22 z3
theorem z5Ok : Cover pMiddleFour .small 30 z5 :=
  z4Ok.append z3Ok
def z6 : Cubes := (q54xInput.drop 7)
theorem z6Ok : Cover pMiddleFour .small 5 z6 :=
  (q54xDone.slice (a:=7) (m:=5) (by decide +kernel)).cover
def z7 : Cubes := (q65xInput.drop 15)
theorem z7Ok : Cover pMiddleFour .small 14 z7 :=
  (q65xDone.slice (a:=15) (m:=14) (by decide +kernel)).cover
def z8 : Cubes := (q69xInput.drop 8)
theorem z8Ok : Cover pMiddleFour .small 13 z8 :=
  (q69xDone.slice (a:=8) (m:=13) (by decide +kernel)).cover
def z9 : Cubes := (q74xInput.drop 0)
theorem z9Ok : Cover pMiddleFour .small 1 z9 :=
  (q74xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z10 : Cubes := (q77xInput.drop 0)
theorem z10Ok : Cover pMiddleFour .small 9 z10 :=
  (q77xDone.slice (offset:=0) (m:=9) (by decide +kernel)).apply (z5Ok.routeTo (v:=(q77xLeft.drop 0)) (code:=0x000f000e000d000c000b000a000900080007) (by decide +kernel) (by decide +kernel)) (z5Ok.routeTo (v:=(q77xRight.drop 0)) (code:=0x0000001d001c001b001a0019001800170016) (by decide +kernel) (by decide +kernel))
def z11 : Cubes := (q103xInput.drop 0)
theorem z11Ok : Cover pMiddleFour .small 6 z11 :=
  (q103xDone.slice (offset:=0) (m:=6) (by decide +kernel)).apply (z5Ok.routeTo (v:=(q103xLeft.drop 0)) (code:=0x001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z5Ok.routeTo (v:=(q103xRight.drop 0)) (code:=0x000600050004000300020001) (by decide +kernel) (by decide +kernel))
def z12 : Cubes := z6.append 5 z7
theorem z12Ok : Cover pMiddleFour .small 19 z12 :=
  z6Ok.append z7Ok
def z13 : Cubes := z8.append 13 z9
theorem z13Ok : Cover pMiddleFour .small 14 z13 :=
  z8Ok.append z9Ok
def z14 : Cubes := z10.append 9 z11
theorem z14Ok : Cover pMiddleFour .small 15 z14 :=
  z10Ok.append z11Ok
def z15 : Cubes := z12.append 19 z13
theorem z15Ok : Cover pMiddleFour .small 33 z15 :=
  z12Ok.append z13Ok
def z16 : Cubes := z15.append 33 z14
theorem z16Ok : Cover pMiddleFour .small 48 z16 :=
  z15Ok.append z14Ok
def z17 : Cubes := (q54xInput.drop 12)
theorem z17Ok : Cover pMiddleFour .small 20 z17 :=
  (q54xDone.slice (a:=12) (m:=20) (by decide +kernel)).cover
def z18 : Cubes := (q65xInput.drop 29)
theorem z18Ok : Cover pMiddleFour .small 18 z18 :=
  (q65xDone.slice (a:=29) (m:=18) (by decide +kernel)).cover
def z19 : Cubes := (q69xInput.drop 21)
theorem z19Ok : Cover pMiddleFour .small 13 z19 :=
  (q69xDone.slice (a:=21) (m:=13) (by decide +kernel)).cover
def z20 : Cubes := (q74xInput.drop 1)
theorem z20Ok : Cover pMiddleFour .small 5 z20 :=
  (q74xDone.slice (a:=1) (m:=5) (by decide +kernel)).cover
def z21 : Cubes := (q77xInput.drop 9)
theorem z21Ok : Cover pMiddleFour .small 5 z21 :=
  (q77xDone.slice (offset:=9) (m:=5) (by decide +kernel)).apply (z16Ok.routeTo (v:=(q77xLeft.drop 9)) (code:=0x000e000d000c00070006) (by decide +kernel) (by decide +kernel)) (z16Ok.routeTo (v:=(q77xRight.drop 9)) (code:=0x001b001a001900140013) (by decide +kernel) (by decide +kernel))
def z22 : Cubes := (q87xInput.drop 0)
theorem z22Ok : Cover pMiddleFour .small 9 z22 :=
  (q87xDone.slice (offset:=0) (m:=9) (by decide +kernel)).apply (z16Ok.routeTo (v:=(q87xLeft.drop 0)) (code:=0x002e002c002a001500280026002400220021) (by decide +kernel) (by decide +kernel)) (z16Ok.routeTo (v:=(q87xRight.drop 0)) (code:=0x002f002d002b002900080027002500230005) (by decide +kernel) (by decide +kernel))
def z23 : Cubes := (q96xInput.drop 0)
theorem z23Ok : Cover pMiddleFour .small 5 z23 :=
  (q96xDone.slice (offset:=0) (m:=5) (by decide +kernel)).apply (z16Ok.routeTo (v:=(q96xLeft.drop 0)) (code:=0x0010000f000b000a0009) (by decide +kernel) (by decide +kernel)) (z16Ok.routeTo (v:=(q96xRight.drop 0)) (code:=0x001d001c001800170016) (by decide +kernel) (by decide +kernel))
def z24 : Cubes := (q103xInput.drop 6)
theorem z24Ok : Cover pMiddleFour .small 5 z24 :=
  (q103xDone.slice (offset:=6) (m:=5) (by decide +kernel)).apply (z16Ok.routeTo (v:=(q103xLeft.drop 6)) (code:=0x00120011001f001e0020) (by decide +kernel) (by decide +kernel)) (z16Ok.routeTo (v:=(q103xRight.drop 6)) (code:=0x00040003000200010000) (by decide +kernel) (by decide +kernel))
def z25 : Cubes := z17.append 20 z18
theorem z25Ok : Cover pMiddleFour .small 38 z25 :=
  z17Ok.append z18Ok
def z26 : Cubes := z19.append 13 z20
theorem z26Ok : Cover pMiddleFour .small 18 z26 :=
  z19Ok.append z20Ok
def z27 : Cubes := z21.append 5 z22
theorem z27Ok : Cover pMiddleFour .small 14 z27 :=
  z21Ok.append z22Ok
def z28 : Cubes := z23.append 5 z24
theorem z28Ok : Cover pMiddleFour .small 10 z28 :=
  z23Ok.append z24Ok
def z29 : Cubes := z25.append 38 z26
theorem z29Ok : Cover pMiddleFour .small 56 z29 :=
  z25Ok.append z26Ok
def z30 : Cubes := z27.append 14 z28
theorem z30Ok : Cover pMiddleFour .small 24 z30 :=
  z27Ok.append z28Ok
def z31 : Cubes := z29.append 56 z30
theorem z31Ok : Cover pMiddleFour .small 80 z31 :=
  z29Ok.append z30Ok
def z32 : Cubes := (q54xInput.drop 32)
theorem z32Ok : Cover pMiddleFour .small 15 z32 :=
  (q54xDone.slice (a:=32) (m:=15) (by decide +kernel)).cover
def z33 : Cubes := (q65xInput.drop 47)
theorem z33Ok : Cover pMiddleFour .small 25 z33 :=
  (q65xDone.slice (a:=47) (m:=25) (by decide +kernel)).cover
def z34 : Cubes := (q69xInput.drop 34)
theorem z34Ok : Cover pMiddleFour .small 20 z34 :=
  (q69xDone.slice (a:=34) (m:=20) (by decide +kernel)).cover
def z35 : Cubes := (q74xInput.drop 6)
theorem z35Ok : Cover pMiddleFour .small 2 z35 :=
  (q74xDone.slice (a:=6) (m:=2) (by decide +kernel)).cover
def z36 : Cubes := (q77xInput.drop 14)
theorem z36Ok : Cover pMiddleFour .small 11 z36 :=
  (q77xDone.slice (offset:=14) (m:=11) (by decide +kernel)).apply (z31Ok.routeTo (v:=(q77xLeft.drop 14)) (code:=0x004500230048001a001900410017003f0016003d0014) (by decide +kernel) (by decide +kernel)) (z31Ok.routeTo (v:=(q77xRight.drop 14)) (code:=0x00320044002c00430042000100400000003e00270026) (by decide +kernel) (by decide +kernel))
def z37 : Cubes := (q87xInput.drop 9)
theorem z37Ok : Cover pMiddleFour .small 7 z37 :=
  (q87xDone.slice (offset:=9) (m:=7) (by decide +kernel)).apply (z31Ok.routeTo (v:=(q87xLeft.drop 9)) (code:=0x004e004c003000460033002a0028) (by decide +kernel) (by decide +kernel)) (z31Ok.routeTo (v:=(q87xRight.drop 9)) (code:=0x004f004d00310047003400390038) (by decide +kernel) (by decide +kernel))
def z38 : Cubes := (q96xInput.drop 5)
theorem z38Ok : Cover pMiddleFour .small 4 z38 :=
  (q96xDone.slice (offset:=5) (m:=4) (by decide +kernel)).apply (z31Ok.routeTo (v:=(q96xLeft.drop 5)) (code:=0x001d001c001b004b) (by decide +kernel) (by decide +kernel)) (z31Ok.routeTo (v:=(q96xRight.drop 5)) (code:=0x002f002e002d002b) (by decide +kernel) (by decide +kernel))
def z39 : Cubes := (q103xInput.drop 11)
theorem z39Ok : Cover pMiddleFour .small 18 z39 :=
  (q103xDone.slice (offset:=11) (m:=18) (by decide +kernel)).apply (z31Ok.routeTo (v:=(q103xLeft.drop 11)) (code:=0x00250024002200210020001f001e004a0049003c003b003a003700360035001800290015) (by decide +kernel) (by decide +kernel)) (z31Ok.routeTo (v:=(q103xRight.drop 11)) (code:=0x0013001200110010000f000e000d000c000b000a00090008000700060005000400030002) (by decide +kernel) (by decide +kernel))
def z40 : Cubes := z32.append 15 z33
theorem z40Ok : Cover pMiddleFour .small 40 z40 :=
  z32Ok.append z33Ok
def z41 : Cubes := z34.append 20 z35
theorem z41Ok : Cover pMiddleFour .small 22 z41 :=
  z34Ok.append z35Ok
def z42 : Cubes := z36.append 11 z37
theorem z42Ok : Cover pMiddleFour .small 18 z42 :=
  z36Ok.append z37Ok
def z43 : Cubes := z38.append 4 z39
theorem z43Ok : Cover pMiddleFour .small 22 z43 :=
  z38Ok.append z39Ok
def z44 : Cubes := z40.append 40 z41
theorem z44Ok : Cover pMiddleFour .small 62 z44 :=
  z40Ok.append z41Ok
def z45 : Cubes := z42.append 18 z43
theorem z45Ok : Cover pMiddleFour .small 40 z45 :=
  z42Ok.append z43Ok
def z46 : Cubes := z44.append 62 z45
theorem z46Ok : Cover pMiddleFour .small 102 z46 :=
  z44Ok.append z45Ok
def z47 : Cubes := (q54xInput.drop 47)
theorem z47Ok : Cover pMiddleFour .small 26 z47 :=
  (q54xDone.slice (a:=47) (m:=26) (by decide +kernel)).cover
def z48 : Cubes := (q65xInput.drop 72)
theorem z48Ok : Cover pMiddleFour .small 49 z48 :=
  (q65xDone.slice (a:=72) (m:=49) (by decide +kernel)).cover
def z49 : Cubes := (q69xInput.drop 54)
theorem z49Ok : Cover pMiddleFour .small 28 z49 :=
  (q69xDone.slice (a:=54) (m:=28) (by decide +kernel)).cover
def z50 : Cubes := (q77xInput.drop 25)
theorem z50Ok : Cover pMiddleFour .small 23 z50 :=
  (q77xDone.slice (offset:=25) (m:=23) (by decide +kernel)).apply (z46Ok.routeTo (v:=(q77xLeft.drop 25)) (code:=0x006500640048004f004e0022006300620020001f001e001c001b001a00180017001600150014001300110010000f) (by decide +kernel) (by decide +kernel)) (z46Ok.routeTo (v:=(q77xRight.drop 25)) (code:=0x003800370036000a00090047004d003500210045004b0008003100070019002f004a002d0049002b002900280000) (by decide +kernel) (by decide +kernel))
def z51 : Cubes := (q87xInput.drop 16)
theorem z51Ok : Cover pMiddleFour .small 12 z51 :=
  (q87xDone.slice (offset:=16) (m:=12) (by decide +kernel)).apply (z46Ok.routeTo (v:=(q87xLeft.drop 16)) (code:=0x006000530051005d005b004600590057002e002c002a003e) (by decide +kernel) (by decide +kernel)) (z46Ok.routeTo (v:=(q87xRight.drop 16)) (code:=0x0061005f0052005e005c005a005000580056005500540012) (by decide +kernel) (by decide +kernel))
def z52 : Cubes := (q96xInput.drop 9)
theorem z52Ok : Cover pMiddleFour .small 12 z52 :=
  (q96xDone.slice (offset:=9) (m:=12) (by decide +kernel)).apply (z46Ok.routeTo (v:=(q96xLeft.drop 9)) (code:=0x002700260025004c003d003c000600050004000300020001) (by decide +kernel) (by decide +kernel)) (z46Ok.routeTo (v:=(q96xRight.drop 9)) (code:=0x003b003a003900340033003200440043004200410040003f) (by decide +kernel) (by decide +kernel))
def z53 : Cubes := (q103xInput.drop 29)
theorem z53Ok : Cover pMiddleFour .small 4 z53 :=
  (q103xDone.slice (offset:=29) (m:=4) (by decide +kernel)).apply (z46Ok.routeTo (v:=(q103xLeft.drop 29)) (code:=0x00240023001d0030) (by decide +kernel) (by decide +kernel)) (z46Ok.routeTo (v:=(q103xRight.drop 29)) (code:=0x000e000d000c000b) (by decide +kernel) (by decide +kernel))
def z54 : Cubes := z47.append 26 z48
theorem z54Ok : Cover pMiddleFour .small 75 z54 :=
  z47Ok.append z48Ok
def z55 : Cubes := z49.append 28 z50
theorem z55Ok : Cover pMiddleFour .small 51 z55 :=
  z49Ok.append z50Ok
def z56 : Cubes := z51.append 12 z52
theorem z56Ok : Cover pMiddleFour .small 24 z56 :=
  z51Ok.append z52Ok
def z57 : Cubes := z54.append 75 z55
theorem z57Ok : Cover pMiddleFour .small 126 z57 :=
  z54Ok.append z55Ok
def z58 : Cubes := z56.append 24 z53
theorem z58Ok : Cover pMiddleFour .small 28 z58 :=
  z56Ok.append z53Ok
def z59 : Cubes := z57.append 126 z58
theorem z59Ok : Cover pMiddleFour .small 154 z59 :=
  z57Ok.append z58Ok
def z60 : Cubes := (q54xInput.drop 73)
theorem z60Ok : Cover pMiddleFour .small 49 z60 :=
  (q54xDone.slice (a:=73) (m:=49) (by decide +kernel)).cover
def z61 : Cubes := (q65xInput.drop 121)
theorem z61Ok : Cover pMiddleFour .small 49 z61 :=
  (q65xDone.slice (a:=121) (m:=49) (by decide +kernel)).cover
def z62 : Cubes := (q69xInput.drop 82)
theorem z62Ok : Cover pMiddleFour .small 25 z62 :=
  (q69xDone.slice (a:=82) (m:=25) (by decide +kernel)).cover
def z63 : Cubes := (q74xInput.drop 8)
theorem z63Ok : Cover pMiddleFour .small 4 z63 :=
  (q74xDone.slice (a:=8) (m:=4) (by decide +kernel)).cover
def z64 : Cubes := (q77xInput.drop 48)
theorem z64Ok : Cover pMiddleFour .small 39 z64 :=
  (q77xDone.slice (offset:=48) (m:=39) (by decide +kernel)).apply (z59Ok.routeTo (v:=(q77xLeft.drop 48)) (code:=0x009500940093003d003c003b003a007800890088008700920036008300340030002f002e002d00710070002b002a002900280027008d0026002500240023002200210020007e00690068001e001a) (by decide +kernel) (by decide +kernel)) (z59Ok.routeTo (v:=(q77xRight.drop 48)) (code:=0x0060005f005e007d007c007b007a00790059005800570053007400520073007200500007000600050004008f006e008e0081004e0003008b006b006a008a007f004d004c000200010000001f004b) (by decide +kernel) (by decide +kernel))
def z65 : Cubes := (q87xInput.drop 28)
theorem z65Ok : Cover pMiddleFour .small 7 z65 :=
  (q87xDone.slice (offset:=28) (m:=7) (by decide +kernel)).apply (z59Ok.routeTo (v:=(q87xLeft.drop 28)) (code:=0x005b0098007600750097004f006f) (by decide +kernel) (by decide +kernel)) (z59Ok.routeTo (v:=(q87xRight.drop 28)) (code:=0x005c00990077003700310096002c) (by decide +kernel) (by decide +kernel))
def z66 : Cubes := (q96xInput.drop 21)
theorem z66Ok : Cover pMiddleFour .small 13 z66 :=
  (q96xDone.slice (offset:=21) (m:=13) (by decide +kernel)).apply (z59Ok.routeTo (v:=(q96xLeft.drop 21)) (code:=0x004a004900480047004600450042008600850084003500330032) (by decide +kernel) (by decide +kernel)) (z59Ok.routeTo (v:=(q96xRight.drop 21)) (code:=0x006600650064006300620061005a005600550054008200910090) (by decide +kernel) (by decide +kernel))
def z67 : Cubes := (q103xInput.drop 33)
theorem z67Ok : Cover pMiddleFour .small 18 z67 :=
  (q103xDone.slice (offset:=33) (m:=18) (by decide +kernel)).apply (z59Ok.routeTo (v:=(q103xLeft.drop 33)) (code:=0x005d0044004300410040003f003e003900380051006d006c008c00800067001d001c001b) (by decide +kernel) (by decide +kernel)) (z59Ok.routeTo (v:=(q103xRight.drop 33)) (code:=0x000f000e000d000c000b000a000900190018000800170016001500140013001200110010) (by decide +kernel) (by decide +kernel))
def z68 : Cubes := z60.append 49 z61
theorem z68Ok : Cover pMiddleFour .small 98 z68 :=
  z60Ok.append z61Ok
def z69 : Cubes := z62.append 25 z63
theorem z69Ok : Cover pMiddleFour .small 29 z69 :=
  z62Ok.append z63Ok
def z70 : Cubes := z64.append 39 z65
theorem z70Ok : Cover pMiddleFour .small 46 z70 :=
  z64Ok.append z65Ok
def z71 : Cubes := z66.append 13 z67
theorem z71Ok : Cover pMiddleFour .small 31 z71 :=
  z66Ok.append z67Ok
def z72 : Cubes := z68.append 98 z69
theorem z72Ok : Cover pMiddleFour .small 127 z72 :=
  z68Ok.append z69Ok
def z73 : Cubes := z70.append 46 z71
theorem z73Ok : Cover pMiddleFour .small 77 z73 :=
  z70Ok.append z71Ok
def z74 : Cubes := z72.append 127 z73
theorem z74Ok : Cover pMiddleFour .small 204 z74 :=
  z72Ok.append z73Ok
def z75 : Cubes := (q54xInput.drop 122)
theorem z75Ok : Cover pMiddleFour .small 53 z75 :=
  (q54xDone.slice (a:=122) (m:=53) (by decide +kernel)).cover
def z76 : Cubes := (q65xInput.drop 170)
theorem z76Ok : Cover pMiddleFour .small 22 z76 :=
  (q65xDone.slice (a:=170) (m:=22) (by decide +kernel)).cover
def z77 : Cubes := (q66xInput.drop 0)
theorem z77Ok : Cover pMiddleFour .small 6 z77 :=
  (q66xDone.slice (a:=0) (m:=6) (by decide +kernel)).cover
def z78 : Cubes := (q69xInput.drop 107)
theorem z78Ok : Cover pMiddleFour .small 21 z78 :=
  (q69xDone.slice (a:=107) (m:=21) (by decide +kernel)).cover
def z79 : Cubes := (q74xInput.drop 12)
theorem z79Ok : Cover pMiddleFour .small 4 z79 :=
  (q74xDone.slice (a:=12) (m:=4) (by decide +kernel)).cover
def z80 : Cubes := (q77xInput.drop 87)
theorem z80Ok : Cover pMiddleFour .small 31 z80 :=
  (q77xDone.slice (offset:=87) (m:=31) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q77xLeft.drop 87)) (code:=0x005f0058005700560055005400530052005100500048004700460045004400430042004100a600c100c000bf00be003d003c003b003a003900bd00ba007f) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q77xRight.drop 87)) (code:=0x00ab00a200a100a0009f009e00aa009d009c009b00960095009400930092009100a700670006006600050004000300850084008300820081000200010000) (by decide +kernel) (by decide +kernel))
def z81 : Cubes := (q87xInput.drop 35)
theorem z81Ok : Cover pMiddleFour .small 8 z81 :=
  (q87xDone.slice (offset:=35) (m:=8) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q87xLeft.drop 35)) (code:=0x00b400a400cb00c900c3007b006900bb) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q87xRight.drop 35)) (code:=0x00b500a500a300ca00c4007c00c200bc) (by decide +kernel) (by decide +kernel))
def z82 : Cubes := (q96xInput.drop 34)
theorem z82Ok : Cover pMiddleFour .small 23 z82 :=
  (q96xDone.slice (offset:=34) (m:=23) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q96xLeft.drop 34)) (code:=0x000900080007005d005c005b005a005900c800c700c600c5004f004e004d004c00a9009900490097007e007d0031) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q96xRight.drop 34)) (code:=0x00b900b800b30079007800770076007500740073007200710070006f00b0009a006e006d0098006c006b006a0063) (by decide +kernel) (by decide +kernel))
def z83 : Cubes := (q103xInput.drop 51)
theorem z83Ok : Cover pMiddleFour .small 40 z83 :=
  (q103xDone.slice (offset:=51) (m:=40) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q103xLeft.drop 51)) (code:=0x0061006000b700b600ac005e00b200b1004b004a00af00ae00ad006800a80090008f008e008d008c0040003f008b0065003e008a00890088008700860064003800370036003500340033003200800062) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q103xRight.drop 51)) (code:=0x000c000b0030002f002e000a002d002c007a002b002a0029002800270026002500240023002200210020001f001e001d001c001b001a0019001800170016001500140013001200110010000f000e000d) (by decide +kernel) (by decide +kernel))
def z84 : Cubes := z75.append 53 z76
theorem z84Ok : Cover pMiddleFour .small 75 z84 :=
  z75Ok.append z76Ok
def z85 : Cubes := z77.append 6 z78
theorem z85Ok : Cover pMiddleFour .small 27 z85 :=
  z77Ok.append z78Ok
def z86 : Cubes := z79.append 4 z80
theorem z86Ok : Cover pMiddleFour .small 35 z86 :=
  z79Ok.append z80Ok
def z87 : Cubes := z81.append 8 z82
theorem z87Ok : Cover pMiddleFour .small 31 z87 :=
  z81Ok.append z82Ok
def z88 : Cubes := z84.append 75 z85
theorem z88Ok : Cover pMiddleFour .small 102 z88 :=
  z84Ok.append z85Ok
def z89 : Cubes := z86.append 35 z87
theorem z89Ok : Cover pMiddleFour .small 66 z89 :=
  z86Ok.append z87Ok
def z90 : Cubes := z88.append 102 z89
theorem z90Ok : Cover pMiddleFour .small 168 z90 :=
  z88Ok.append z89Ok
def z91 : Cubes := z90.append 168 z83
theorem z91Ok : Cover pMiddleFour .small 208 z91 :=
  z90Ok.append z83Ok
def z92 : Cubes := (q54xInput.drop 175)
theorem z92Ok : Cover pMiddleFour .small 17 z92 :=
  (q54xDone.slice (a:=175) (m:=17) (by decide +kernel)).cover
def z93 : Cubes := (q55xInput.drop 0)
theorem z93Ok : Cover pMiddleFour .small 9 z93 :=
  (q55xDone.slice (a:=0) (m:=9) (by decide +kernel)).cover
def z94 : Cubes := (q66xInput.drop 6)
theorem z94Ok : Cover pMiddleFour .small 29 z94 :=
  (q66xDone.slice (a:=6) (m:=29) (by decide +kernel)).cover
def z95 : Cubes := (q69xInput.drop 128)
theorem z95Ok : Cover pMiddleFour .small 17 z95 :=
  (q69xDone.slice (a:=128) (m:=17) (by decide +kernel)).cover
def z96 : Cubes := (q77xInput.drop 118)
theorem z96Ok : Cover pMiddleFour .small 12 z96 :=
  (q77xDone.slice (offset:=118) (m:=12) (by decide +kernel)).apply (z91Ok.routeTo (v:=(q77xLeft.drop 118)) (code:=0x004f004e00c5004000c0003a003900380037003600350089) (by decide +kernel) (by decide +kernel)) (z91Ok.routeTo (v:=(q77xRight.drop 118)) (code:=0x009c008c005a00c1005200b700b600b500b400b300b20051) (by decide +kernel) (by decide +kernel))
def z97 : Cubes := (q87xInput.drop 43)
theorem z97Ok : Cover pMiddleFour .small 21 z97 :=
  (q87xDone.slice (offset:=43) (m:=21) (by decide +kernel)).apply (z91Ok.routeTo (v:=(q87xLeft.drop 43)) (code:=0x00ce00a600cc00a500a300a100c600c300be00bc00ba0075007300b800b100af00ad00ab00a9006a00a8) (by decide +kernel) (by decide +kernel)) (z91Ok.routeTo (v:=(q87xRight.drop 43)) (code:=0x00cf00a700cd00ca00a400a200c700c400bf00bd00bb00b900740072006c00b000ae00ac00aa006b0091) (by decide +kernel) (by decide +kernel))
def z98 : Cubes := (q96xInput.drop 57)
theorem z98Ok : Cover pMiddleFour .small 28 z98 :=
  (q96xDone.slice (offset:=57) (m:=28) (by decide +kernel)).apply (z91Ok.routeTo (v:=(q96xLeft.drop 57)) (code:=0x000b000a0009000800070006000500040003000200870086008500840083008200810080007f00010000004d004a00490046004500440043) (by decide +kernel) (by decide +kernel)) (z91Ok.routeTo (v:=(q96xRight.drop 57)) (code:=0x0090008f008e00cb0088008d00a0009f009e009d0063006200610060005f005e005d005c005b00c900c800930092008b0069006800c20067) (by decide +kernel) (by decide +kernel))
def z99 : Cubes := (q103xInput.drop 91)
theorem z99Ok : Cover pMiddleFour .small 43 z99 :=
  (q103xDone.slice (offset:=91) (m:=43) (by decide +kernel)).apply (z91Ok.routeTo (v:=(q103xLeft.drop 91)) (code:=0x0050009b009a009900980097009600950094004c004b00480047008a0059006600420058005700560055004100540053007e007d007c007b007a0079007800770076003f003e003d003c003b00710070006f006e006d) (by decide +kernel) (by decide +kernel)) (z91Ok.routeTo (v:=(q103xRight.drop 91)) (code:=0x00340033003200310030002f002e002d002c002b002a002900280027002600250024006500640023002200210020001f001e001d001c001b001a0019001800170016001500140013001200110010000f000e000d000c) (by decide +kernel) (by decide +kernel))
def z100 : Cubes := z92.append 17 z93
theorem z100Ok : Cover pMiddleFour .small 26 z100 :=
  z92Ok.append z93Ok
def z101 : Cubes := z94.append 29 z95
theorem z101Ok : Cover pMiddleFour .small 46 z101 :=
  z94Ok.append z95Ok
def z102 : Cubes := z96.append 12 z97
theorem z102Ok : Cover pMiddleFour .small 33 z102 :=
  z96Ok.append z97Ok
def z103 : Cubes := z98.append 28 z99
theorem z103Ok : Cover pMiddleFour .small 71 z103 :=
  z98Ok.append z99Ok
def z104 : Cubes := z100.append 26 z101
theorem z104Ok : Cover pMiddleFour .small 72 z104 :=
  z100Ok.append z101Ok
def z105 : Cubes := z102.append 33 z103
theorem z105Ok : Cover pMiddleFour .small 104 z105 :=
  z102Ok.append z103Ok
def z106 : Cubes := z104.append 72 z105
theorem z106Ok : Cover pMiddleFour .small 176 z106 :=
  z104Ok.append z105Ok
def z107 : Cubes := (q55xInput.drop 9)
theorem z107Ok : Cover pMiddleFour .small 22 z107 :=
  (q55xDone.slice (a:=9) (m:=22) (by decide +kernel)).cover
def z108 : Cubes := (q66xInput.drop 35)
theorem z108Ok : Cover pMiddleFour .small 32 z108 :=
  (q66xDone.slice (a:=35) (m:=32) (by decide +kernel)).cover
def z109 : Cubes := (q69xInput.drop 145)
theorem z109Ok : Cover pMiddleFour .small 24 z109 :=
  (q69xDone.slice (a:=145) (m:=24) (by decide +kernel)).cover
def z110 : Cubes := (q77xInput.drop 130)
theorem z110Ok : Cover pMiddleFour .small 33 z110 :=
  (q77xDone.slice (offset:=130) (m:=33) (by decide +kernel)).apply (z106Ok.routeTo (v:=(q77xLeft.drop 130)) (code:=0x006800670081003600350034003300310061002b006900a0009f0028002600240023002200210020001f001e001d001c001b001a0059005800570056004800550054) (by decide +kernel) (by decide +kernel)) (z106Ok.routeTo (v:=(q77xRight.drop 130)) (code:=0x0045004400430080007f006500af00320042006a004100400005003f005e004e004d004c004b004a004900890088008700860085005a003700040003000200010000) (by decide +kernel) (by decide +kernel))
def z111 : Cubes := (q87xInput.drop 64)
theorem z111Ok : Cover pMiddleFour .small 22 z111 :=
  (q87xDone.slice (offset:=64) (m:=22) (by decide +kernel)).apply (z106Ok.routeTo (v:=(q87xLeft.drop 64)) (code:=0x007d007b007a0078007000ab005100a500a300a1009b005000980096003d009400920090004f008e008c008a) (by decide +kernel) (by decide +kernel)) (z106Ok.routeTo (v:=(q87xRight.drop 64)) (code:=0x007e007c00530079007100ac00a800a600a400a2009c009a00990097003e009500930091008f0027008d008b) (by decide +kernel) (by decide +kernel))
def z112 : Cubes := (q96xInput.drop 85)
theorem z112Ok : Cover pMiddleFour .small 15 z112 :=
  (q96xDone.slice (offset:=85) (m:=15) (by decide +kernel)).apply (z106Ok.routeTo (v:=(q96xLeft.drop 85)) (code:=0x00090008000700060030002f002e002d002a00290060005f005d005c005b) (by decide +kernel) (by decide +kernel)) (z106Ok.routeTo (v:=(q96xRight.drop 85)) (code:=0x006600ae00ad005200aa00a9006200a7009e009d003c003b003a00390038) (by decide +kernel) (by decide +kernel))
def z113 : Cubes := (q103xInput.drop 134)
theorem z113Ok : Cover pMiddleFour .small 18 z113 :=
  (q103xDone.slice (offset:=134) (m:=18) (by decide +kernel)).apply (z106Ok.routeTo (v:=(q103xLeft.drop 134)) (code:=0x00840083008200640063007700760075007400730072006f006e006d006c006b002c0025) (by decide +kernel) (by decide +kernel)) (z106Ok.routeTo (v:=(q103xRight.drop 134)) (code:=0x0019001800170016001500140013001200110010000f000e000d000c000b000a00470046) (by decide +kernel) (by decide +kernel))
def z114 : Cubes := z107.append 22 z108
theorem z114Ok : Cover pMiddleFour .small 54 z114 :=
  z107Ok.append z108Ok
def z115 : Cubes := z109.append 24 z110
theorem z115Ok : Cover pMiddleFour .small 57 z115 :=
  z109Ok.append z110Ok
def z116 : Cubes := z111.append 22 z112
theorem z116Ok : Cover pMiddleFour .small 37 z116 :=
  z111Ok.append z112Ok
def z117 : Cubes := z114.append 54 z115
theorem z117Ok : Cover pMiddleFour .small 111 z117 :=
  z114Ok.append z115Ok
def z118 : Cubes := z116.append 37 z113
theorem z118Ok : Cover pMiddleFour .small 55 z118 :=
  z116Ok.append z113Ok
def z119 : Cubes := z117.append 111 z118
theorem z119Ok : Cover pMiddleFour .small 166 z119 :=
  z117Ok.append z118Ok
def z120 : Cubes := (q1xInput.drop 0)
theorem z120Ok : Cover pMiddleFour .small 3 z120 :=
  (q1xDone.slice (a:=0) (m:=3) (by decide +kernel)).cover
def z121 : Cubes := (q55xInput.drop 31)
theorem z121Ok : Cover pMiddleFour .small 23 z121 :=
  (q55xDone.slice (a:=31) (m:=23) (by decide +kernel)).cover
def z122 : Cubes := (q66xInput.drop 67)
theorem z122Ok : Cover pMiddleFour .small 17 z122 :=
  (q66xDone.slice (a:=67) (m:=17) (by decide +kernel)).cover
def z123 : Cubes := (q69xInput.drop 169)
theorem z123Ok : Cover pMiddleFour .small 23 z123 :=
  (q69xDone.slice (a:=169) (m:=23) (by decide +kernel)).cover
def z124 : Cubes := (q70xInput.drop 0)
theorem z124Ok : Cover pMiddleFour .small 7 z124 :=
  (q70xDone.slice (a:=0) (m:=7) (by decide +kernel)).cover
def z125 : Cubes := (q77xInput.drop 163)
theorem z125Ok : Cover pMiddleFour .small 32 z125 :=
  (q77xDone.slice (offset:=163) (m:=32) (by decide +kernel)).apply (z119Ok.routeTo (v:=(q77xLeft.drop 163)) (code:=0x009300a500a400a3006c003100300080002e007f002d007e002c0066002b007b0089002900880028008700270086002600850023002200210020001f001e001d) (by decide +kernel) (by decide +kernel)) (z119Ok.routeTo (v:=(q77xRight.drop 163)) (code:=0x004b004a00490048000500840083004600900045008d0044007d0043007c0002003d0071003c0060003b00700001006f000000540053005200510050004f004e) (by decide +kernel) (by decide +kernel))
def z126 : Cubes := (q87xInput.drop 86)
theorem z126Ok : Cover pMiddleFour .small 19 z126 :=
  (q87xDone.slice (offset:=86) (m:=19) (by decide +kernel)).apply (z119Ok.routeTo (v:=(q87xLeft.drop 86)) (code:=0x0068009f009d009b00670091008e009a009800960065008a0042005f005d005b005900570055) (by decide +kernel) (by decide +kernel)) (z119Ok.routeTo (v:=(q87xRight.drop 86)) (code:=0x003300a0009e009c002f0092008f008c009900970095008b00610094005e005c005a00580056) (by decide +kernel) (by decide +kernel))
def z127 : Cubes := (q96xInput.drop 100)
theorem z127Ok : Cover pMiddleFour .small 14 z127 :=
  (q96xDone.slice (offset:=100) (m:=14) (by decide +kernel)).apply (z119Ok.routeTo (v:=(q96xLeft.drop 100)) (code:=0x00040003006200790077002a0075007400730072001c001b001a0019) (by decide +kernel) (by decide +kernel)) (z119Ok.routeTo (v:=(q96xRight.drop 100)) (code:=0x00a200a10063007a0078004100760040003f003e0039003800370036) (by decide +kernel) (by decide +kernel))
def z128 : Cubes := (q103xInput.drop 152)
theorem z128Ok : Cover pMiddleFour .small 18 z128 :=
  (q103xDone.slice (offset:=152) (m:=18) (by decide +kernel)).apply (z119Ok.routeTo (v:=(q103xLeft.drop 152)) (code:=0x006e006d004700350034006b006a00690032008200810064003a00250024001800170016) (by decide +kernel) (by decide +kernel)) (z119Ok.routeTo (v:=(q103xRight.drop 152)) (code:=0x0010000f000e000d000c000b000a0009004d004c00080007000600150014001300120011) (by decide +kernel) (by decide +kernel))
def z129 : Cubes := z120.append 3 z121
theorem z129Ok : Cover pMiddleFour .small 26 z129 :=
  z120Ok.append z121Ok
def z130 : Cubes := z122.append 17 z123
theorem z130Ok : Cover pMiddleFour .small 40 z130 :=
  z122Ok.append z123Ok
def z131 : Cubes := z124.append 7 z125
theorem z131Ok : Cover pMiddleFour .small 39 z131 :=
  z124Ok.append z125Ok
def z132 : Cubes := z126.append 19 z127
theorem z132Ok : Cover pMiddleFour .small 33 z132 :=
  z126Ok.append z127Ok
def z133 : Cubes := z129.append 26 z130
theorem z133Ok : Cover pMiddleFour .small 66 z133 :=
  z129Ok.append z130Ok
def z134 : Cubes := z131.append 39 z132
theorem z134Ok : Cover pMiddleFour .small 72 z134 :=
  z131Ok.append z132Ok
def z135 : Cubes := z133.append 66 z134
theorem z135Ok : Cover pMiddleFour .small 138 z135 :=
  z133Ok.append z134Ok
def z136 : Cubes := z135.append 138 z128
theorem z136Ok : Cover pMiddleFour .small 156 z136 :=
  z135Ok.append z128Ok
def z137 : Cubes := (q1xInput.drop 3)
theorem z137Ok : Cover pMiddleFour .small 41 z137 :=
  (q1xDone.slice (a:=3) (m:=41) (by decide +kernel)).cover
def z138 : Cubes := (q55xInput.drop 54)
theorem z138Ok : Cover pMiddleFour .small 51 z138 :=
  (q55xDone.slice (a:=54) (m:=51) (by decide +kernel)).cover
def z139 : Cubes := (q66xInput.drop 84)
theorem z139Ok : Cover pMiddleFour .small 19 z139 :=
  (q66xDone.slice (a:=84) (m:=19) (by decide +kernel)).cover
def z140 : Cubes := (q70xInput.drop 7)
theorem z140Ok : Cover pMiddleFour .small 7 z140 :=
  (q70xDone.slice (a:=7) (m:=7) (by decide +kernel)).cover
def z141 : Cubes := (q77xInput.drop 195)
theorem z141Ok : Cover pMiddleFour .small 27 z141 :=
  (q77xDone.slice (offset:=195) (m:=27) (by decide +kernel)).apply (z136Ok.routeTo (v:=(q77xLeft.drop 195)) (code:=0x002a007b0093007700760029007500280074002700730026007200250024008600850022008200810080005800560054005200500003) (by decide +kernel) (by decide +kernel)) (z136Ok.routeTo (v:=(q77xRight.drop 195)) (code:=0x009400890088007800610060005f005e005d005c005b005a005900710070004600450084000b000a0009000800070006000500040002) (by decide +kernel) (by decide +kernel))
def z142 : Cubes := (q87xInput.drop 105)
theorem z142Ok : Cover pMiddleFour .small 9 z142 :=
  (q87xDone.slice (offset:=105) (m:=9) (by decide +kernel)).apply (z136Ok.routeTo (v:=(q87xLeft.drop 105)) (code:=0x009a006700650099009700950087003b008d) (by decide +kernel) (by decide +kernel)) (z136Ok.routeTo (v:=(q87xRight.drop 105)) (code:=0x009b006800660064009800960090008f008e) (by decide +kernel) (by decide +kernel))
def z143 : Cubes := (q96xInput.drop 114)
theorem z143Ok : Cover pMiddleFour .small 29 z143 :=
  (q96xDone.slice (offset:=114) (m:=29) (by decide +kernel)).apply (z136Ok.routeTo (v:=(q96xLeft.drop 114)) (code:=0x000f000e000d000c002300210020001f001e0057005500530051006e006d006c006b006a0069004f004e004d004c004b004a0049008c008b008a) (by decide +kernel) (by decide +kernel)) (z136Ok.routeTo (v:=(q96xRight.drop 114)) (code:=0x00920091007a0079006f00440043004200410040003f003e003d003c003a0039003800370036003500340033003200310030002f002d002c002b) (by decide +kernel) (by decide +kernel))
def z144 : Cubes := (q103xInput.drop 170)
theorem z144Ok : Cover pMiddleFour .small 13 z144 :=
  (q103xDone.slice (offset:=170) (m:=13) (by decide +kernel)).apply (z136Ok.routeTo (v:=(q103xLeft.drop 170)) (code:=0x006300620083001d001c001b002e007f001a007e007d007c0000) (by decide +kernel) (by decide +kernel)) (z136Ok.routeTo (v:=(q103xRight.drop 170)) (code:=0x0048004700190018001700160015001400130012001100100001) (by decide +kernel) (by decide +kernel))
def z145 : Cubes := z137.append 41 z138
theorem z145Ok : Cover pMiddleFour .small 92 z145 :=
  z137Ok.append z138Ok
def z146 : Cubes := z139.append 19 z140
theorem z146Ok : Cover pMiddleFour .small 26 z146 :=
  z139Ok.append z140Ok
def z147 : Cubes := z141.append 27 z142
theorem z147Ok : Cover pMiddleFour .small 36 z147 :=
  z141Ok.append z142Ok
def z148 : Cubes := z143.append 29 z144
theorem z148Ok : Cover pMiddleFour .small 42 z148 :=
  z143Ok.append z144Ok
def z149 : Cubes := z145.append 92 z146
theorem z149Ok : Cover pMiddleFour .small 118 z149 :=
  z145Ok.append z146Ok
def z150 : Cubes := z147.append 36 z148
theorem z150Ok : Cover pMiddleFour .small 78 z150 :=
  z147Ok.append z148Ok
def z151 : Cubes := z149.append 118 z150
theorem z151Ok : Cover pMiddleFour .small 196 z151 :=
  z149Ok.append z150Ok
def z152 : Cubes := (q1xInput.drop 44)
theorem z152Ok : Cover pMiddleFour .small 113 z152 :=
  (q1xDone.slice (a:=44) (m:=113) (by decide +kernel)).cover
def z153 : Cubes := (q55xInput.drop 105)
theorem z153Ok : Cover pMiddleFour .small 50 z153 :=
  (q55xDone.slice (a:=105) (m:=50) (by decide +kernel)).cover
def z154 : Cubes := (q66xInput.drop 103)
theorem z154Ok : Cover pMiddleFour .small 14 z154 :=
  (q66xDone.slice (a:=103) (m:=14) (by decide +kernel)).cover
def z155 : Cubes := (q70xInput.drop 14)
theorem z155Ok : Cover pMiddleFour .small 7 z155 :=
  (q70xDone.slice (a:=14) (m:=7) (by decide +kernel)).cover
def z156 : Cubes := (q77xInput.drop 222)
theorem z156Ok : Cover pMiddleFour .small 29 z156 :=
  (q77xDone.slice (offset:=222) (m:=29) (by decide +kernel)).apply (z151Ok.routeTo (v:=(q77xLeft.drop 222)) (code:=0x006d006c006700c100b000af00ae00ad00ac00ab00aa00a900a8006500bc006300620027003100240030001900170015002b000f000900060000) (by decide +kernel) (by decide +kernel)) (z151Ok.routeTo (v:=(q77xRight.drop 222)) (code:=0x0095009400b30073007e007d007c007b007a0079007800770092009100bd007100360028002600250023001a0018001600130010000a00070001) (by decide +kernel) (by decide +kernel))
def z157 : Cubes := (q87xInput.drop 114)
theorem z157Ok : Cover pMiddleFour .small 23 z157 :=
  (q87xDone.slice (offset:=114) (m:=23) (by decide +kernel)).apply (z151Ok.routeTo (v:=(q87xLeft.drop 114)) (code:=0x008f00c300b600b400c000be006400b9009c009a0021001f001d001b002e007600140011000d000b000800040002) (by decide +kernel) (by decide +kernel)) (z151Ok.routeTo (v:=(q87xRight.drop 114)) (code:=0x0090008e00c200b5006600bf00bb00ba00b8009b00220020001e001c002f002d002c0012000e000c002a00050003) (by decide +kernel) (by decide +kernel))
def z158 : Cubes := (q96xInput.drop 143)
theorem z158Ok : Cover pMiddleFour .small 3 z158 :=
  (q96xDone.slice (offset:=143) (m:=3) (by decide +kernel)).apply (z151Ok.routeTo (v:=(q96xLeft.drop 143)) (code:=0x0099003700b7) (by decide +kernel) (by decide +kernel)) (z151Ok.routeTo (v:=(q96xRight.drop 143)) (code:=0x0075008d0029) (by decide +kernel) (by decide +kernel))
def z159 : Cubes := (q103xInput.drop 183)
theorem z159Ok : Cover pMiddleFour .small 43 z159 :=
  (q103xDone.slice (offset:=183) (m:=43) (by decide +kernel)).apply (z151Ok.routeTo (v:=(q103xLeft.drop 183)) (code:=0x0098009700960074006b006a00690068008c008b008a008900880087008600850084008300930082008100b20080007f00b1007200a700a600a500a400a300a200a100a0009f009e009d00610060005f005e005d005c) (by decide +kernel) (by decide +kernel)) (z151Ok.routeTo (v:=(q103xRight.drop 183)) (code:=0x005b005a00590058006e00570056005500540053005200510050004f004e004d004c004b004a0049004800470046004500440043004200410040003f003e003d003c003b003a003900380070006f0035003400330032) (by decide +kernel) (by decide +kernel))
def z160 : Cubes := z152.append 113 z153
theorem z160Ok : Cover pMiddleFour .small 163 z160 :=
  z152Ok.append z153Ok
def z161 : Cubes := z154.append 14 z155
theorem z161Ok : Cover pMiddleFour .small 21 z161 :=
  z154Ok.append z155Ok
def z162 : Cubes := z156.append 29 z157
theorem z162Ok : Cover pMiddleFour .small 52 z162 :=
  z156Ok.append z157Ok
def z163 : Cubes := z158.append 3 z159
theorem z163Ok : Cover pMiddleFour .small 46 z163 :=
  z158Ok.append z159Ok
def z164 : Cubes := z160.append 163 z161
theorem z164Ok : Cover pMiddleFour .small 184 z164 :=
  z160Ok.append z161Ok
def z165 : Cubes := z162.append 52 z163
theorem z165Ok : Cover pMiddleFour .small 98 z165 :=
  z162Ok.append z163Ok
def z166 : Cubes := z164.append 184 z165
theorem z166Ok : Cover pMiddleFour .small 282 z166 :=
  z164Ok.append z165Ok
def z167 : Cubes := (q1xInput.drop 157)
theorem z167Ok : Cover pMiddleFour .small 35 z167 :=
  (q1xDone.slice (a:=157) (m:=35) (by decide +kernel)).cover
def z168 : Cubes := (q2xInput.drop 0)
theorem z168Ok : Cover pMiddleFour .small 163 z168 :=
  (q2xDone.slice (a:=0) (m:=163) (by decide +kernel)).cover
def z169 : Cubes := (q55xInput.drop 155)
theorem z169Ok : Cover pMiddleFour .small 37 z169 :=
  (q55xDone.slice (a:=155) (m:=37) (by decide +kernel)).cover
def z170 : Cubes := (q56xInput.drop 0)
theorem z170Ok : Cover pMiddleFour .small 14 z170 :=
  (q56xDone.slice (a:=0) (m:=14) (by decide +kernel)).cover
def z171 : Cubes := (q66xInput.drop 117)
theorem z171Ok : Cover pMiddleFour .small 16 z171 :=
  (q66xDone.slice (a:=117) (m:=16) (by decide +kernel)).cover
def z172 : Cubes := (q70xInput.drop 21)
theorem z172Ok : Cover pMiddleFour .small 24 z172 :=
  (q70xDone.slice (a:=21) (m:=24) (by decide +kernel)).cover
def z173 : Cubes := (q77xInput.drop 251)
theorem z173Ok : Cover pMiddleFour .small 83 z173 :=
  (q77xDone.slice (offset:=251) (m:=83) (by decide +kernel)).apply (z166Ok.routeTo (v:=(q77xLeft.drop 251)) (code:=0x00ee011600af00ae00ad00ac0110010e010c010a0108010601040102010100ff00fe00aa00a700a600a500a400a3006d006b008d008c00630061008b005a00530051008900e10088008700e000460086004300df00850084003e0083003b00de008100bf0080003200be007c00bd00db0027007a00da00790025007800d90077007600d8001f001d00d700b900180074001500d600d5000e000c000a000800ec000500030000) (by decide +kernel) (by decide +kernel)) (z166Ok.routeTo (v:=(q77xRight.drop 251)) (code:=0x00b7008f01140113011200e80111010f010d010b010901070105010300d1010000b3008e00e700c700e600e500ab006e006c0066006500640062005d005b00540052004d004b004a00490048004700450044004200410040003f003d003c003a0036003500340033002e002d002c002b0028002a0029002600bb0024002300220021002000ba001e001b001a00190017001600140012000f000d000b00090007000600040001) (by decide +kernel) (by decide +kernel))
def z174 : Cubes := (q87xInput.drop 137)
theorem z174Ok : Cover pMiddleFour .small 30 z174 :=
  (q87xDone.slice (offset:=137) (m:=30) (by decide +kernel)).apply (z166Ok.routeTo (v:=(q87xLeft.drop 137)) (code:=0x011500fc00fa00f800f600c600a800f300f100ef00690067005f00c3005c0058005500c100c00039003700dd0030002f00bc001c0013001000b80002) (by decide +kernel) (by decide +kernel)) (z166Ok.routeTo (v:=(q87xRight.drop 137)) (code:=0x00b000fd00fb00f900f700f500a900f400f200f0006a00680060005e00c20059008a0050004c00820038007f0031007e007b00750073001100720071) (by decide +kernel) (by decide +kernel))
def z175 : Cubes := (q96xInput.drop 146)
theorem z175Ok : Cover pMiddleFour .small 6 z175 :=
  (q96xDone.slice (offset:=146) (m:=6) (by decide +kernel)).apply (z166Ok.routeTo (v:=(q96xLeft.drop 146)) (code:=0x01190118011700e400e300dc) (by decide +kernel) (by decide +kernel)) (z166Ok.routeTo (v:=(q96xRight.drop 146)) (code:=0x00b600b500b400b200b1007d) (by decide +kernel) (by decide +kernel))
def z176 : Cubes := (q103xInput.drop 226)
theorem z176Ok : Cover pMiddleFour .small 22 z176 :=
  (q103xDone.slice (offset:=226) (m:=22) (by decide +kernel)).apply (z166Ok.routeTo (v:=(q103xLeft.drop 226)) (code:=0x00d400d300eb00ea00e900d200ed00d000cf00ce00cd00cc00cb00ca00c900c800e200c500c4006f004f004e) (by decide +kernel) (by decide +kernel)) (z166Ok.routeTo (v:=(q103xRight.drop 226)) (code:=0x009f009e009d009c009b009a009900980097009600950094009300920091009000a200a100a0007000570056) (by decide +kernel) (by decide +kernel))
def z177 : Cubes := z167.append 35 z168
theorem z177Ok : Cover pMiddleFour .small 198 z177 :=
  z167Ok.append z168Ok
def z178 : Cubes := z169.append 37 z170
theorem z178Ok : Cover pMiddleFour .small 51 z178 :=
  z169Ok.append z170Ok
def z179 : Cubes := z171.append 16 z172
theorem z179Ok : Cover pMiddleFour .small 40 z179 :=
  z171Ok.append z172Ok
def z180 : Cubes := z173.append 83 z174
theorem z180Ok : Cover pMiddleFour .small 113 z180 :=
  z173Ok.append z174Ok
def z181 : Cubes := z175.append 6 z176
theorem z181Ok : Cover pMiddleFour .small 28 z181 :=
  z175Ok.append z176Ok
def z182 : Cubes := z177.append 198 z178
theorem z182Ok : Cover pMiddleFour .small 249 z182 :=
  z177Ok.append z178Ok
def z183 : Cubes := z179.append 40 z180
theorem z183Ok : Cover pMiddleFour .small 153 z183 :=
  z179Ok.append z180Ok
def z184 : Cubes := z182.append 249 z183
theorem z184Ok : Cover pMiddleFour .small 402 z184 :=
  z182Ok.append z183Ok
def z185 : Cubes := z184.append 402 z181
theorem z185Ok : Cover pMiddleFour .small 430 z185 :=
  z184Ok.append z181Ok
def z186 : Cubes := (q2xInput.drop 163)
theorem z186Ok : Cover pMiddleFour .small 29 z186 :=
  (q2xDone.slice (a:=163) (m:=29) (by decide +kernel)).cover
def z187 : Cubes := q3xInput
theorem z187Ok : Cover pMiddleFour .small 192 z187 :=
  q3xDone.cover
def z188 : Cubes := (q4xInput.drop 0)
theorem z188Ok : Cover pMiddleFour .small 148 z188 :=
  (q4xDone.slice (a:=0) (m:=148) (by decide +kernel)).cover
def z189 : Cubes := (q56xInput.drop 14)
theorem z189Ok : Cover pMiddleFour .small 93 z189 :=
  (q56xDone.slice (a:=14) (m:=93) (by decide +kernel)).cover
def z190 : Cubes := (q66xInput.drop 133)
theorem z190Ok : Cover pMiddleFour .small 24 z190 :=
  (q66xDone.slice (a:=133) (m:=24) (by decide +kernel)).cover
def z191 : Cubes := (q70xInput.drop 45)
theorem z191Ok : Cover pMiddleFour .small 25 z191 :=
  (q70xDone.slice (a:=45) (m:=25) (by decide +kernel)).cover
def z192 : Cubes := (q77xInput.drop 334)
theorem z192Ok : Cover pMiddleFour .small 56 z192 :=
  (q77xDone.slice (offset:=334) (m:=56) (by decide +kernel)).apply (z185Ok.routeTo (v:=(q77xLeft.drop 334)) (code:=0x0197019601950108019101710170016f00ff00fe00fd00fc00fb00fa00c200be00eb00b500b2015b0093008d008100df0070006e00d900d8005f00590198005700550053004800d10042003f017a00370036002b002800260021001f001a001800c9001600140011000e000500020000) (by decide +kernel) (by decide +kernel)) (z185Ok.routeTo (v:=(q77xRight.drop 334)) (code:=0x011f011e011d01ad01ac01ab01aa01a90100018b01610160018a018900c300bf019a00b600b300a50094008e0082007f0071006f006a00610060005a01990058005600540049017e00430040017b00630062002c00290027012d0020012b00190177001700150012000f000600030001) (by decide +kernel) (by decide +kernel))
def z193 : Cubes := (q87xInput.drop 167)
theorem z193Ok : Cover pMiddleFour .small 103 z193 :=
  (q87xDone.slice (offset:=167) (m:=103) (by decide +kernel)).apply (z185Ok.routeTo (v:=(q87xLeft.drop 167)) (code:=0x01a7016c016a0168016601a601a401a201a0019e016300c500c400c100c000ba00b700b400b100af015c00ad00e500ac00aa00a800a600a300a100a0009e009c0098009700950091015a008b0089008801590086015801570083007d007b007a015600db0079007600740072006b00660064005d005b015201510150014f014c014b0149004f004e0146004c004a0045004400410140003c003b003a00380030002e002d01380136013401330130017800230022001d001b012c0176012801270126012501240009012301220121) (by decide +kernel) (by decide +kernel)) (z185Ok.routeTo (v:=(q87xRight.drop 167)) (code:=0x01a8016d016b01690167016501a501a301a1019f016400ef00ee00ed00ec00bb00ea00e900e800b000ae00e700e600e400ab00a900a700a400a20187009f009d009900e30096009200e2008c008a00e100e00087008500840185007e007c00de00dd00dc00da007700750073018100670153005e005c00d7017f00d600d500d4005200d30050014800d20145004b004600d00141017c003d013c01790039013a002f013900cf002a00ce00cd013100cc002400cb001e001c00ca0013001000c8000d000c00c7000a000800c60004) (by decide +kernel) (by decide +kernel))
def z194 : Cubes := (q96xInput.drop 152)
theorem z194Ok : Cover pMiddleFour .small 29 z194 :=
  (q96xDone.slice (offset:=152) (m:=29) (by decide +kernel)).apply (z185Ok.routeTo (v:=(q96xLeft.drop 152)) (code:=0x01720190018f018e018d018c019d019c019b01620107010601050188015f015e015d00f9008f008000680051004d00470142003e013d00250007) (by decide +kernel) (by decide +kernel)) (z185Ok.routeTo (v:=(q96xRight.drop 152)) (code:=0x011c011a011901180117011601140113011201110110010f010e010d010c010b010a0109009001840069014a0147017d0143013f013e012e0174) (by decide +kernel) (by decide +kernel))
def z195 : Cubes := (q103xInput.drop 248)
theorem z195Ok : Cover pMiddleFour .small 27 z195 :=
  (q103xDone.slice (offset:=248) (m:=27) (by decide +kernel)).apply (z185Ok.routeTo (v:=(q103xLeft.drop 248)) (code:=0x0173011b016e011501940193010401030102010100b900b80078018301550180014e014d01440192013701350132012f012a01290175) (by decide +kernel) (by decide +kernel)) (z185Ok.routeTo (v:=(q103xRight.drop 248)) (code:=0x00f500f4012000f800f700f600f300f200f100f000bd00bc009b0186009a0182006d006c01540065003500340033013b00320031000b) (by decide +kernel) (by decide +kernel))
def z196 : Cubes := z186.append 29 z187
theorem z196Ok : Cover pMiddleFour .small 221 z196 :=
  z186Ok.append z187Ok
def z197 : Cubes := z188.append 148 z189
theorem z197Ok : Cover pMiddleFour .small 241 z197 :=
  z188Ok.append z189Ok
def z198 : Cubes := z190.append 24 z191
theorem z198Ok : Cover pMiddleFour .small 49 z198 :=
  z190Ok.append z191Ok
def z199 : Cubes := z192.append 56 z193
theorem z199Ok : Cover pMiddleFour .small 159 z199 :=
  z192Ok.append z193Ok
def z200 : Cubes := z194.append 29 z195
theorem z200Ok : Cover pMiddleFour .small 56 z200 :=
  z194Ok.append z195Ok
def z201 : Cubes := z196.append 221 z197
theorem z201Ok : Cover pMiddleFour .small 462 z201 :=
  z196Ok.append z197Ok
def z202 : Cubes := z198.append 49 z199
theorem z202Ok : Cover pMiddleFour .small 208 z202 :=
  z198Ok.append z199Ok
def z203 : Cubes := z201.append 462 z202
theorem z203Ok : Cover pMiddleFour .small 670 z203 :=
  z201Ok.append z202Ok
def z204 : Cubes := z203.append 670 z200
theorem z204Ok : Cover pMiddleFour .small 726 z204 :=
  z203Ok.append z200Ok
def z205 : Cubes := (q4xInput.drop 148)
theorem z205Ok : Cover pMiddleFour .small 44 z205 :=
  (q4xDone.slice (a:=148) (m:=44) (by decide +kernel)).cover
def z206 : Cubes := q5xInput
theorem z206Ok : Cover pMiddleFour .small 192 z206 :=
  q5xDone.cover
def z207 : Cubes := q6xInput
theorem z207Ok : Cover pMiddleFour .small 192 z207 :=
  q6xDone.cover
def z208 : Cubes := (q7xInput.drop 0)
theorem z208Ok : Cover pMiddleFour .small 66 z208 :=
  (q7xDone.slice (a:=0) (m:=66) (by decide +kernel)).cover
def z209 : Cubes := (q33xInput.drop 0)
theorem z209Ok : Cover pMiddleFour .small 8 z209 :=
  (q33xDone.slice (a:=0) (m:=8) (by decide +kernel)).cover
def z210 : Cubes := (q56xInput.drop 107)
theorem z210Ok : Cover pMiddleFour .small 85 z210 :=
  (q56xDone.slice (a:=107) (m:=85) (by decide +kernel)).cover
def z211 : Cubes := (q57xInput.drop 0)
theorem z211Ok : Cover pMiddleFour .small 52 z211 :=
  (q57xDone.slice (a:=0) (m:=52) (by decide +kernel)).cover
def z212 : Cubes := (q66xInput.drop 157)
theorem z212Ok : Cover pMiddleFour .small 13 z212 :=
  (q66xDone.slice (a:=157) (m:=13) (by decide +kernel)).cover
def z213 : Cubes := (q70xInput.drop 70)
theorem z213Ok : Cover pMiddleFour .small 15 z213 :=
  (q70xDone.slice (a:=70) (m:=15) (by decide +kernel)).cover
def z214 : Cubes := (q77xInput.drop 390)
theorem z214Ok : Cover pMiddleFour .small 122 z214 :=
  (q77xDone.slice (offset:=390) (m:=122) (by decide +kernel)).apply (z204Ok.routeTo (v:=(q77xLeft.drop 390)) (code:=0x02b202b102b001e201e101e001df01de01dd01dc01db01da01d901d801d701d601d501d401d30166015801540152014c014a014701430141013f013d013901350132012f012c012a0122011c011901a70115011301120110010c010a010801040102010000fc00fb00f700f000ed019e00e9028c00e400d000cd00cb00c000b200b000ae00a900a60192009e009a0191018f0092018d008e00840082026e0080007c02c90078007301860268006a0065018502630184005a025a017d00530051004f004902550043017902c2003d0177003b00380031024d002d0174002502440021001d017100170014000c000a000500020000) (by decide +kernel) (by decide +kernel)) (z204Ok.routeTo (v:=(q77xRight.drop 390)) (code:=0x01ca01c901ef02cf0231023002ce02cd02cc029c029b029a0299029802ad02ac02ab02aa02a90167015901550153014d014b0148014401420140013e013a013601330130012d012b0156011d011a0118012e011401290128010d010b010901050103010100fd02ca00f800f100ee00ec00ea00e700e500d100ce00cc00c100b300b100af00aa00a700a2009f009b0099009500930090008f00850083026f0081007d007a0079007400720269006b006600640264005d005b025b0055005400520050004a0256004400420252003e0250003c00390032024f002e002c002602450022001e001a00180015000d000b000600030001) (by decide +kernel) (by decide +kernel))
def z215 : Cubes := (q78xInput.drop 0)
theorem z215Ok : Cover pMiddleFour .small 7 z215 :=
  (q78xDone.slice (offset:=0) (m:=7) (by decide +kernel)).apply (z204Ok.routeTo (v:=(q78xLeft.drop 0)) (code:=0x02b902b802b702d102d002b402b3) (by decide +kernel) (by decide +kernel)) (z204Ok.routeTo (v:=(q78xRight.drop 0)) (code:=0x01f401f301f202d201f101f001cb) (by decide +kernel) (by decide +kernel))
def z216 : Cubes := (q87xInput.drop 270)
theorem z216Ok : Cover pMiddleFour .small 143 z216 :=
  (q87xDone.slice (offset:=270) (m:=143) (by decide +kernel)).apply (z204Ok.routeTo (v:=(q87xLeft.drop 270)) (code:=0x0236023402d402ae01e40170016f016e016d016a0168016501640163016101600292015e015d015a01570228029001510150014f014e0149014601450227013c013701340131012401210120011f011e011b0116011102cb01a4010e010600fe00f9022500f600f400f300f200ef00e800e600e30224028a028800e0028700de00dc0285028400da00d800d600d400d200ca00c900c3027b027a00bf00bd00bb00b900b700b600b400ad00ab00a800a300a0009c009602200091008c008a00880086018b007f007e0188007b0076007502c7006f0067021a0060005e0058005702a50056004e004c004b0048021400450211003f020d02c0020c002a020b0027020902430242001f02bd0204001b00190016000f000e00090008020001ff) (by decide +kernel) (by decide +kernel)) (z204Ok.routeTo (v:=(q87xRight.drop 270)) (code:=0x02d5023502ba02af01e501c501c401c301c2016b016901c101c001bf016201be01bd01bc029101bb01ba01b901b801b701b601b501b401b3028f01b201b101b001af01ae01ad012501ac01ab01aa01a901a8011701a6022601a5010f01a300ff00fa028d01a200f501a101a0019f019d019c019b00e2028b019a00e1019900df00dd028600db028300d900d700d500d30198022300c4027c0222019500be00bc00ba00b8019400b5022100ac019300a400a1009d00970094021f008d008b00890087018c026c018a0189026b0077018702c8021d021b00620061005f02c40181025d02a4017c004d017b025700470212004102a102c1024a0246002b0029029f020a00240023002002070205001c02030202023a02bb0201023700070004) (by decide +kernel) (by decide +kernel))
def z217 : Cubes := (q96xInput.drop 181)
theorem z217Ok : Cover pMiddleFour .small 45 z217 :=
  (q96xDone.slice (offset:=181) (m:=45) (by decide +kernel)).apply (z204Ok.routeTo (v:=(q96xLeft.drop 181)) (code:=0x02330232022f02d3029d0297029602950294029301e3022e022d022c022b022a022901d201cf0279009802750272006c0063005c02620059026002c5025e025c02590046021302530040024b024902bf003000280241020802bc) (by decide +kernel) (by decide +kernel)) (z204Ok.routeTo (v:=(q96xRight.drop 181)) (code:=0x01fe01fd01fc01fb01fa01f901f801f701f601f501ee01ed01ec01eb01ea01e901e801e701e6019602760190018e026702c60218018302610182025f0180017f017e02c3017a01780210017601750248024702be017301720206) (by decide +kernel) (by decide +kernel))
def z218 : Cubes := (q103xInput.drop 275)
theorem z218Ok : Cover pMiddleFour .small 46 z218 :=
  (q103xDone.slice (offset:=275) (m:=46) (by decide +kernel)).apply (z204Ok.routeTo (v:=(q103xLeft.drop 275)) (code:=0x02b602b501d101d001ce015f013b0138010700eb028900cf02a80278027700a502740273027102a70270026d026a021e0219021702160215025802a302a2025402a00251024e024c002f0240023f023e023d023c023b02390238029e) (by decide +kernel) (by decide +kernel)) (z204Ok.routeTo (v:=(q103xRight.drop 275)) (code:=0x01cd01cc01c801c701c6016c015c015b01270126028e012300c800c7028200c600c502810280027f027e0197027d00c200710070006e006d021c006902a6026600680265020f020e003a003700360035003400330013001200110010) (by decide +kernel) (by decide +kernel))
def z219 : Cubes := z205.append 44 z206
theorem z219Ok : Cover pMiddleFour .small 236 z219 :=
  z205Ok.append z206Ok
def z220 : Cubes := z207.append 192 z208
theorem z220Ok : Cover pMiddleFour .small 258 z220 :=
  z207Ok.append z208Ok
def z221 : Cubes := z209.append 8 z210
theorem z221Ok : Cover pMiddleFour .small 93 z221 :=
  z209Ok.append z210Ok
def z222 : Cubes := z211.append 52 z212
theorem z222Ok : Cover pMiddleFour .small 65 z222 :=
  z211Ok.append z212Ok
def z223 : Cubes := z213.append 15 z214
theorem z223Ok : Cover pMiddleFour .small 137 z223 :=
  z213Ok.append z214Ok
def z224 : Cubes := z215.append 7 z216
theorem z224Ok : Cover pMiddleFour .small 150 z224 :=
  z215Ok.append z216Ok
def z225 : Cubes := z217.append 45 z218
theorem z225Ok : Cover pMiddleFour .small 91 z225 :=
  z217Ok.append z218Ok
def z226 : Cubes := z219.append 236 z220
theorem z226Ok : Cover pMiddleFour .small 494 z226 :=
  z219Ok.append z220Ok
def z227 : Cubes := z221.append 93 z222
theorem z227Ok : Cover pMiddleFour .small 158 z227 :=
  z221Ok.append z222Ok
def z228 : Cubes := z223.append 137 z224
theorem z228Ok : Cover pMiddleFour .small 287 z228 :=
  z223Ok.append z224Ok
def z229 : Cubes := z226.append 494 z227
theorem z229Ok : Cover pMiddleFour .small 652 z229 :=
  z226Ok.append z227Ok
def z230 : Cubes := z228.append 287 z225
theorem z230Ok : Cover pMiddleFour .small 378 z230 :=
  z228Ok.append z225Ok
def z231 : Cubes := z229.append 652 z230
theorem z231Ok : Cover pMiddleFour .small 1030 z231 :=
  z229Ok.append z230Ok
def z232 : Cubes := (q7xInput.drop 66)
theorem z232Ok : Cover pMiddleFour .small 126 z232 :=
  (q7xDone.slice (a:=66) (m:=126) (by decide +kernel)).cover
def z233 : Cubes := q8xInput
theorem z233Ok : Cover pMiddleFour .small 192 z233 :=
  q8xDone.cover
def z234 : Cubes := q9xInput
theorem z234Ok : Cover pMiddleFour .small 192 z234 :=
  q9xDone.cover
def z235 : Cubes := (q10xInput.drop 0)
theorem z235Ok : Cover pMiddleFour .small 72 z235 :=
  (q10xDone.slice (a:=0) (m:=72) (by decide +kernel)).cover
def z236 : Cubes := (q33xInput.drop 8)
theorem z236Ok : Cover pMiddleFour .small 10 z236 :=
  (q33xDone.slice (a:=8) (m:=10) (by decide +kernel)).cover
def z237 : Cubes := (q57xInput.drop 52)
theorem z237Ok : Cover pMiddleFour .small 140 z237 :=
  (q57xDone.slice (a:=52) (m:=140) (by decide +kernel)).cover
def z238 : Cubes := (q58xInput.drop 0)
theorem z238Ok : Cover pMiddleFour .small 1 z238 :=
  (q58xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z239 : Cubes := (q66xInput.drop 170)
theorem z239Ok : Cover pMiddleFour .small 14 z239 :=
  (q66xDone.slice (a:=170) (m:=14) (by decide +kernel)).cover
def z240 : Cubes := (q70xInput.drop 85)
theorem z240Ok : Cover pMiddleFour .small 12 z240 :=
  (q70xDone.slice (a:=85) (m:=12) (by decide +kernel)).cover
def z241 : Cubes := (q75xInput.drop 0)
theorem z241Ok : Cover pMiddleFour .small 2 z241 :=
  (q75xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z242 : Cubes := (q78xInput.drop 7)
theorem z242Ok : Cover pMiddleFour .small 185 z242 :=
  (q78xDone.slice (offset:=7) (m:=185) (by decide +kernel)).apply (z231Ok.routeTo (v:=(q78xLeft.drop 7)) (code:=0x03a70299028103cc03cb027f03ca03c903c803c70306030501e401e0027301dd03a5027103a30270026f026e026c026a026802670266026501bd01bb01b901b402610259025701a1039f019e039e025402530196018f0250039a01770396024c016f016d024b0249015901570155024802470395014e03940149024401390135012f012d012c012a02fd0240038f02fb0123023e038c023d011f011b011a03fe023c02f5038802f302380386023702360235010d0233010a0109038202ee02eb0380022c02e703fd00f900f500f302e300f202e2037a00e90376022a0229037400da00d803730223037103fa02d800c200b700ad03f9021e02d60359021d035702d402d300a6035402d10094009202cf035102cd008b00860084008202ca034c034a02c20344021002c0007300630061005f005e005c0058033d020b004e00480338033700440205020301ff0030002f01fe01fb00250023032c03ae001e001a00170320029e03d8000701f701f600030000) (by decide +kernel) (by decide +kernel)) (z231Ok.routeTo (v:=(q78xRight.drop 7)) (code:=0x02780279028203d203d1028003d003cf03ce031b031a031901e501e101df01de01db03a401da01d901d601d501d303a201cc01ca01c701c603a101bc01ba01b501b301ab01a901a201a0019f019c019b019a0197039b0400018a0178017501710170016e0167015d015a01580156015301520150014f02fe014a0392013a01360130012e0390012b0129012802fc0127012401220121038b0120011c03ff02f6038a011902f4011801110110010f03850384010e0383010b02ef0108010700fe02ea02e800fb02e600fa00f600f402e4037b00f102e100ea00e400e3037500e100db00d902dc037202da02d900c400c300b800ae02d7036200c1035a035800ab02d500aa00a7009f0096009500930352009102ce008c008700850083034e034d034b02c30079034302c1007400640062006002bd005d0059033e033b004f004902b400470045003e03b40031003c003b02ad032e00260024032d0022001f001b00180321029f000900080006031f00040001) (by decide +kernel) (by decide +kernel))
def z243 : Cubes := (q87xInput.drop 413)
theorem z243Ok : Cover pMiddleFour .small 99 z243 :=
  (q87xDone.slice (offset:=413) (m:=99) (by decide +kernel)).apply (z231Ok.routeTo (v:=(q87xLeft.drop 413)) (code:=0x00ce00cc00cb00ca00c9036a00c50365036300b900b500b300b100b000af03c4035c035b03f802d200a500a300a200a0009d009c009a009800970217035302d0008f008d008903f403c10081007d02c902c602c40346007700750071006f006a0068005a0056005503bd005403b90051005002b803b7004c02b702b602b5033600460042004003b602b102b003b3020102ae02aa02a903b203b00029002802a802a702a602a4001c02a303ad0014032402a10011000e02a0000d000c000b000a029d029c029b) (by decide +kernel) (by decide +kernel)) (z231Ok.routeTo (v:=(q87xRight.drop 413)) (code:=0x00cf00cd03fb036e036d036b02200366036400ba00b600b400b2035f035e021f035d00ac035500a9021c00a4021b00a1009e021a009b00990219021803f602160090008e008a035002cc021402cb007c034903470211007800760072007003ee03c0005b005703ed020c03ec020a03ea033a03b80209004d0207004b004a020602b300430041033403e702040332020203e5002e03e301fd03b1002a03e1002701fa00210328001d001901f90015001203df03de000f03dd03dc03db03da03d9031d031c0002) (by decide +kernel) (by decide +kernel))
def z244 : Cubes := (q88xInput.drop 0)
theorem z244Ok : Cover pMiddleFour .small 123 z244 :=
  (q88xDone.slice (offset:=0) (m:=123) (by decide +kernel)).apply (z231Ok.routeTo (v:=(q88xLeft.drop 0)) (code:=0x03d603d4040403170315031301ed01ec01eb01ea01e901e801e701e60287040101e201dc01d401d201d101cd01c801c401c201c101c001be01b801b6030101b201b101b001af01ae01ad01ac01aa01a801a701a501a301980195039c019301910190018d018b018801860185017e017c017a0300017601740172016a01680165016301620160015e015b0151014c014b01470146014501420140013e013b03910137013301310241038d012602f902f7011d038902f1011401130112010c0231010502ed03810103010100ff022e037d00fc02e500f700ee00ec037800eb00e700e500e200df02de00dd00dc00d600d5022400d200d0) (by decide +kernel) (by decide +kernel)) (z231Ok.routeTo (v:=(q88xRight.drop 0)) (code:=0x03d703d5040503180316031401f501f401f301f201f101f001ef01ee028803c501e30272026d026b026901ce01c901c501c30264026301bf03a001b702620260025f025e025d025c025b025a02580256025501a601a40199039d0194025201920251018e018c018901870399017f0397017b024f024e024d0173016b016901660164024a0161015f015c02ff014d039301480246024501430141013f013c02430138013401320242023f02fa012502f8011e023b0117023a02f002390234023201060230010402ec01020100022f037e022d037c00f800ef00ed022b037700e800e602df00e000de02dd022800d70227022500d300d1) (by decide +kernel) (by decide +kernel))
def z245 : Cubes := (q96xInput.drop 226)
theorem z245Ok : Cover pMiddleFour .small 61 z245 :=
  (q96xDone.slice (offset:=226) (m:=61) (by decide +kernel)).apply (z231Ok.routeTo (v:=(q96xLeft.drop 226)) (code:=0x03110310030f030e030d030c030b030a0309030803070403040201d701cf00fd00f003fc00d4036f036c00c800c6036700c000a803c303f50080007f007e03f103f0007b007a006d006c006b034003bf033f02bb03be03eb0053005203e903e8003f003d02af003a002d0330002c00200016001303e003230005) (by decide +kernel) (by decide +kernel)) (z231Ok.routeTo (v:=(q96xRight.drop 226)) (code:=0x029802970296029502940293029202910290028f028e028d028c01d801d0037f0379022602db02220221036900c70368036103f7021503c203f3034f03f20213021203480345034203ef02bf020f02bc020e020d02ba03bb03ba033c020803b502b203e6020003e403e201fc032f02a5032603ab01f802a2031e) (by decide +kernel) (by decide +kernel))
def z246 : Cubes := (q103xInput.drop 321)
theorem z246Ok : Cover pMiddleFour .small 47 z246 :=
  (q103xDone.slice (offset:=321) (m:=47) (by decide +kernel)).apply (z231Ok.routeTo (v:=(q103xLeft.drop 321)) (code:=0x03aa03a903a8029a03d303cd028602850284028303040303030203c6019d0179016c01540144013d038e02f202e902e003700356008802c802c702c5006e02b903bc033903350333033103af002b032b032a0329032703ac032500100322) (by decide +kernel) (by decide +kernel)) (z231Ok.routeTo (v:=(q103xRight.drop 321)) (code:=0x027e027d027c027b027a031203a6028b028a0289027702760275027401cb018401830182018101800398017d01160115038700bf00be00bd00bc036000bb0069034102be00670066006502ac00390038003702ab00360035003400330032) (by decide +kernel) (by decide +kernel))
def z247 : Cubes := z232.append 126 z233
theorem z247Ok : Cover pMiddleFour .small 318 z247 :=
  z232Ok.append z233Ok
def z248 : Cubes := z234.append 192 z235
theorem z248Ok : Cover pMiddleFour .small 264 z248 :=
  z234Ok.append z235Ok
def z249 : Cubes := z236.append 10 z237
theorem z249Ok : Cover pMiddleFour .small 150 z249 :=
  z236Ok.append z237Ok
def z250 : Cubes := z238.append 1 z239
theorem z250Ok : Cover pMiddleFour .small 15 z250 :=
  z238Ok.append z239Ok
def z251 : Cubes := z240.append 12 z241
theorem z251Ok : Cover pMiddleFour .small 14 z251 :=
  z240Ok.append z241Ok
def z252 : Cubes := z242.append 185 z243
theorem z252Ok : Cover pMiddleFour .small 284 z252 :=
  z242Ok.append z243Ok
def z253 : Cubes := z244.append 123 z245
theorem z253Ok : Cover pMiddleFour .small 184 z253 :=
  z244Ok.append z245Ok
def z254 : Cubes := z247.append 318 z248
theorem z254Ok : Cover pMiddleFour .small 582 z254 :=
  z247Ok.append z248Ok
def z255 : Cubes := z249.append 150 z250
theorem z255Ok : Cover pMiddleFour .small 165 z255 :=
  z249Ok.append z250Ok
def z256 : Cubes := z251.append 14 z252
theorem z256Ok : Cover pMiddleFour .small 298 z256 :=
  z251Ok.append z252Ok
def z257 : Cubes := z253.append 184 z246
theorem z257Ok : Cover pMiddleFour .small 231 z257 :=
  z253Ok.append z246Ok
def z258 : Cubes := z254.append 582 z255
theorem z258Ok : Cover pMiddleFour .small 747 z258 :=
  z254Ok.append z255Ok
def z259 : Cubes := z256.append 298 z257
theorem z259Ok : Cover pMiddleFour .small 529 z259 :=
  z256Ok.append z257Ok
def z260 : Cubes := z258.append 747 z259
theorem z260Ok : Cover pMiddleFour .small 1276 z260 :=
  z258Ok.append z259Ok
def z261 : Cubes := (q10xInput.drop 72)
theorem z261Ok : Cover pMiddleFour .small 120 z261 :=
  (q10xDone.slice (a:=72) (m:=120) (by decide +kernel)).cover
def z262 : Cubes := q11xInput
theorem z262Ok : Cover pMiddleFour .small 192 z262 :=
  q11xDone.cover
def z263 : Cubes := q12xInput
theorem z263Ok : Cover pMiddleFour .small 192 z263 :=
  q12xDone.cover
def z264 : Cubes := q13xInput
theorem z264Ok : Cover pMiddleFour .small 192 z264 :=
  q13xDone.cover
def z265 : Cubes := (q14xInput.drop 0)
theorem z265Ok : Cover pMiddleFour .small 144 z265 :=
  (q14xDone.slice (a:=0) (m:=144) (by decide +kernel)).cover
def z266 : Cubes := (q33xInput.drop 18)
theorem z266Ok : Cover pMiddleFour .small 146 z266 :=
  (q33xDone.slice (a:=18) (m:=146) (by decide +kernel)).cover
def z267 : Cubes := (q58xInput.drop 1)
theorem z267Ok : Cover pMiddleFour .small 191 z267 :=
  (q58xDone.slice (a:=1) (m:=191) (by decide +kernel)).cover
def z268 : Cubes := (q59xInput.drop 0)
theorem z268Ok : Cover pMiddleFour .small 18 z268 :=
  (q59xDone.slice (a:=0) (m:=18) (by decide +kernel)).cover
def z269 : Cubes := (q66xInput.drop 184)
theorem z269Ok : Cover pMiddleFour .small 8 z269 :=
  (q66xDone.slice (a:=184) (m:=8) (by decide +kernel)).cover
def z270 : Cubes := (q67xInput.drop 0)
theorem z270Ok : Cover pMiddleFour .small 7 z270 :=
  (q67xDone.slice (a:=0) (m:=7) (by decide +kernel)).cover
def z271 : Cubes := (q70xInput.drop 97)
theorem z271Ok : Cover pMiddleFour .small 10 z271 :=
  (q70xDone.slice (a:=97) (m:=10) (by decide +kernel)).cover
def z272 : Cubes := (q78xInput.drop 192)
theorem z272Ok : Cover pMiddleFour .small 212 z272 :=
  (q78xDone.slice (offset:=192) (m:=212) (by decide +kernel)).apply (z260Ok.routeTo (v:=(q78xLeft.drop 192)) (code:=0x04fb04f802f1048d048c02e802e603b104c702e102e002dd023c024b023b0248023a023604bf022502220221021e021c047c02150210020d04be020402b60478047601f3047402b304730471039202b001e201e101df046f01dd01dc046c01d8046b01d501d3046a01c801c501c301ba01b401b201b001ae01a701a2019f019901930466018e046504ed0186017e017a04640388046201710460045d045c045a0157015501530151014b0453029f029e04eb04510450044e044c044b013e013b04ea012f044904470122044404420441043e043d010e010a036900ff043500fc00f8043200ef00e9043104bd034b028404bc00d90420041f00cc041c041a04190415041304110410033a00a800a700a600a5040b009f040a009c0408027a040604e2032f0096027503ff009403fd027403fb03fa008800870081007f032b03ee04ab03e604dd03e50269006e0267006604a404a304dc049f0056005403d8005203d7026203d204d903d000430499003e003c003603c703c604d4030204d1002a00280255049203bb002103ba04cd03b8001c001a025403b502fd000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z260Ok.routeTo (v:=(q78xRight.drop 192)) (code:=0x02f602d602f202f002d502ef02e702d904f7048104f502de024d024c024a0249047e0237022d022602470246021f021d021702160211020e020c0205022301fb047701f401f2039301f1047201ed021301e3047b01e001de046e020f01da01d901d701d601d401d001c901c601c401bb01b501b301b101af046901a30467019a01940192018f018d01890187017f017b01780173046301720168045e015f045b0158015601540152014c014703820381014504520144044f044d0143013f013c0139013001290125012304e9044304e801140113010f010b0108010004e6043400f9043300f0010100e704e5034c00dc04e4034600d800d300cd041d041b00be04160414041200b200ac00c8041800bd00bc00ba00a000b9009d0409040e040700aa009800970400009503fe0093009203fc0091008903f800820080032c007a00760074007300710070006f0068006704a50315005b00590057005503d90053004d004a0049004804d800440040003f003d003704d50035002e03c1002c002b0029002703bd03bc002204ce002003b9001d001b03b703b6000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z273 : Cubes := (q88xInput.drop 123)
theorem z273Ok : Cover pMiddleFour .small 255 z273 :=
  (q88xDone.slice (offset:=123) (m:=255) (by decide +kernel)).apply (z260Ok.routeTo (v:=(q88xLeft.drop 123)) (code:=0x024e04cc04ca02e204c802df04f004ee04c003a5047f03a403a3023e023d03a202390238039e022b039d022a02290227039b0224021a0219020b020a020802060202039801fe01fd01fc039601f901f701f50475039401f001ee039101eb01e901e701e5047001db01ce01cc01ca01c701c201c001be01bc01b801b6039001ac01aa01a801a501a401a00468019d019b019701950190038e038c018401820180017c0179038901760174016f016d016b0169046101660164016201610386015c015b015a015902a3014f014d014a014904540380037f037e0141037d037c037b037a0137013503790133012d03770375012404450120011e011c011a011801170372010c036c036a0368010403640363035e00fd00fa00f700f500f300f1035b00ec00ea00e5042f042a04270425042300d600d400d100cf00cb00c900c600c300c10341034004bb00b700b500b400b300b100b004b600af00ae00ad033b00a300a200a103390338009a033004b3008f008d008a00850083032903f303f204b10324007c04ae026d03220321007804de0077031f03e803e704a7006d006b0069031b031a0062005f031903e303e2005c03df04a003dd049e03130050004e0312031003d3049c030e004104d7049a030c030a049700380033003203070306030404950303030104d000240493001e02520012001002fe02fc02fa02f902f7) (by decide +kernel) (by decide +kernel)) (z260Ok.routeTo (v:=(q88xRight.drop 123)) (code:=0x024f04f604cb02e304c903ac04f104ef04c10242024002c402c3023f02c202c102c002bf02bd022c02bc039c047d022802bb02ba021b02b9047a039902090207020302b8047902b7039702b501fa01f801f602b4039502b201ef02b101ec01ea01e801e602af046d01cf01cd01cb02ae02ad01c101bf01bd01b901b702ac01ad01ab01a901a6038f01a102ab019e019c019801960191018c018a018501830181017d038a02aa017701750170016e016c016a02a9016701650163045f02a7015d0457045602a502a40150014e02a1045502a00146029d029c01420140013d013a029b01380136029a0134012e012a0126044602990121011f011d011b011903730115010d0295036b0293010501020291035f00fe00fb035d00f600f400f2028e00ed00eb00e600e2042b0287034d042400d700d500d200d0034400ca028000c400c200c000bf00bb00b800b604e304b904b8040f04b704b5040d040c033c00a4027c027b009e04050277033104010090008e008b00860084032a03f4032704b203f003ef04af026e03ed04ad04df03ec04ac032003e9031c04a80268006c006a0065006400630060005e0317031604a203e004a103de03da00580051004f004b0311030f049d0046004203ce03cd025d030b03c90496003402580030002f030503c304d2002503bf049403be001f02530013001102ff0251000e03b202f8) (by decide +kernel) (by decide +kernel))
def z274 : Cubes := (q96xInput.drop 287)
theorem z274Ok : Cover pMiddleFour .small 129 z274 :=
  (q96xDone.slice (offset:=287) (m:=129) (by decide +kernel)).apply (z260Ok.routeTo (v:=(q96xLeft.drop 287)) (code:=0x04fa04f90489048704850483024502430234039f022e01ff01d1018b018803870160045804ec01480131044a012b0128044803740440011601120111036f0110036d0109043a0438010703660106010303620360043600ee035a035900e8035700e400e303540353042e042c00e0035200df0428035000de034e00dd00db034900da0347042100ce0343041e00c5033f04ba033e033d00ab03370335009b0403033403320099032e008c032d03f603f5032803f1007e007d007b03230079007504aa031e031d007200610318005d005a031403db04da004c03d4004703cf0045030d03cc03cb003a003903c804d60308003103c4002d03c2002600230018001402fb) (by decide +kernel) (by decide +kernel)) (z260Ok.routeTo (v:=(q96xRight.drop 287)) (code:=0x02f502f402c504880486048404820244023502be022f020001d2038d038b02a8038502a602a203830132012c03780376012702980297043f037103700296036e043c04e7043b0294036702920365043702900361028f035c028d028c0358028b03560355028a04300289042d00e10429035102880286034f02850426034a02830348028204220345028100c70342027f0417027e027d04b40279033604040278027603330402027303f903f7027202710270026f04e1032604b0026c04e003eb03ea026b026a04a904a6026603e104db02650264026303d603d503d10261049b0260025f025c03ca0498025b025a025903c5025704d3025603c004cf001903000250) (by decide +kernel) (by decide +kernel))
def z275 : Cubes := (q103xInput.drop 368)
theorem z275Ok : Cover pMiddleFour .small 42 z275 :=
  (q103xDone.slice (offset:=368) (m:=42) (by decide +kernel)).apply (z260Ok.routeTo (v:=(q103xLeft.drop 368)) (code:=0x048f048e02f3048b048a02ea02e902e404c604c504c404f404f304c304c204f203af03ae03ad03ab03aa03a903a803a703a60480023302200218039a0214021201e403840439032503dc03090491049003b403b3) (by decide +kernel) (by decide +kernel)) (z260Ok.routeTo (v:=(q103xRight.drop 368)) (code:=0x02da02d802d702dc02db02d402d302e503b002ee02ed02d202d102ec02eb02d002cf02cd02cc02cb02ca02c902c802c702c602ce0241023203a103a0023102300201015e045900a903e4025e003b001700160015) (by decide +kernel) (by decide +kernel))
def z276 : Cubes := z261.append 120 z262
theorem z276Ok : Cover pMiddleFour .small 312 z276 :=
  z261Ok.append z262Ok
def z277 : Cubes := z263.append 192 z264
theorem z277Ok : Cover pMiddleFour .small 384 z277 :=
  z263Ok.append z264Ok
def z278 : Cubes := z265.append 144 z266
theorem z278Ok : Cover pMiddleFour .small 290 z278 :=
  z265Ok.append z266Ok
def z279 : Cubes := z267.append 191 z268
theorem z279Ok : Cover pMiddleFour .small 209 z279 :=
  z267Ok.append z268Ok
def z280 : Cubes := z269.append 8 z270
theorem z280Ok : Cover pMiddleFour .small 15 z280 :=
  z269Ok.append z270Ok
def z281 : Cubes := z271.append 10 z272
theorem z281Ok : Cover pMiddleFour .small 222 z281 :=
  z271Ok.append z272Ok
def z282 : Cubes := z273.append 255 z274
theorem z282Ok : Cover pMiddleFour .small 384 z282 :=
  z273Ok.append z274Ok
def z283 : Cubes := z276.append 312 z277
theorem z283Ok : Cover pMiddleFour .small 696 z283 :=
  z276Ok.append z277Ok
def z284 : Cubes := z278.append 290 z279
theorem z284Ok : Cover pMiddleFour .small 499 z284 :=
  z278Ok.append z279Ok
def z285 : Cubes := z280.append 15 z281
theorem z285Ok : Cover pMiddleFour .small 237 z285 :=
  z280Ok.append z281Ok
def z286 : Cubes := z282.append 384 z275
theorem z286Ok : Cover pMiddleFour .small 426 z286 :=
  z282Ok.append z275Ok
def z287 : Cubes := z283.append 696 z284
theorem z287Ok : Cover pMiddleFour .small 1195 z287 :=
  z283Ok.append z284Ok
def z288 : Cubes := z285.append 237 z286
theorem z288Ok : Cover pMiddleFour .small 663 z288 :=
  z285Ok.append z286Ok
def z289 : Cubes := z287.append 1195 z288
theorem z289Ok : Cover pMiddleFour .small 1858 z289 :=
  z287Ok.append z288Ok
def z290 : Cubes := (q14xInput.drop 144)
theorem z290Ok : Cover pMiddleFour .small 48 z290 :=
  (q14xDone.slice (a:=144) (m:=48) (by decide +kernel)).cover
def z291 : Cubes := q15xInput
theorem z291Ok : Cover pMiddleFour .small 192 z291 :=
  q15xDone.cover
def z292 : Cubes := q16xInput
theorem z292Ok : Cover pMiddleFour .small 192 z292 :=
  q16xDone.cover
def z293 : Cubes := q17xInput
theorem z293Ok : Cover pMiddleFour .small 192 z293 :=
  q17xDone.cover
def z294 : Cubes := q18xInput
theorem z294Ok : Cover pMiddleFour .small 192 z294 :=
  q18xDone.cover
def z295 : Cubes := (q19xInput.drop 0)
theorem z295Ok : Cover pMiddleFour .small 100 z295 :=
  (q19xDone.slice (a:=0) (m:=100) (by decide +kernel)).cover
def z296 : Cubes := (q33xInput.drop 164)
theorem z296Ok : Cover pMiddleFour .small 28 z296 :=
  (q33xDone.slice (a:=164) (m:=28) (by decide +kernel)).cover
def z297 : Cubes := q34xInput
theorem z297Ok : Cover pMiddleFour .small 192 z297 :=
  q34xDone.cover
def z298 : Cubes := q35xInput
theorem z298Ok : Cover pMiddleFour .small 192 z298 :=
  q35xDone.cover
def z299 : Cubes := (q36xInput.drop 0)
theorem z299Ok : Cover pMiddleFour .small 8 z299 :=
  (q36xDone.slice (a:=0) (m:=8) (by decide +kernel)).cover
def z300 : Cubes := (q59xInput.drop 18)
theorem z300Ok : Cover pMiddleFour .small 174 z300 :=
  (q59xDone.slice (a:=18) (m:=174) (by decide +kernel)).cover
def z301 : Cubes := (q60xInput.drop 0)
theorem z301Ok : Cover pMiddleFour .small 8 z301 :=
  (q60xDone.slice (a:=0) (m:=8) (by decide +kernel)).cover
def z302 : Cubes := (q67xInput.drop 7)
theorem z302Ok : Cover pMiddleFour .small 8 z302 :=
  (q67xDone.slice (a:=7) (m:=8) (by decide +kernel)).cover
def z303 : Cubes := (q70xInput.drop 107)
theorem z303Ok : Cover pMiddleFour .small 13 z303 :=
  (q70xDone.slice (a:=107) (m:=13) (by decide +kernel)).cover
def z304 : Cubes := (q72xInput.drop 0)
theorem z304Ok : Cover pMiddleFour .small 1 z304 :=
  (q72xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z305 : Cubes := (q76xInput.drop 0)
theorem z305Ok : Cover pMiddleFour .small 1 z305 :=
  (q76xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z306 : Cubes := (q78xInput.drop 404)
theorem z306Ok : Cover pMiddleFour .small 108 z306 :=
  (q78xDone.slice (offset:=404) (m:=108) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q78xLeft.drop 404)) (code:=0x00d700d400d206080605042300c306e3060006d505fd05fb00b0041c00ac00a800a505f605f4041905f105ef041405eb05e90413008d008c008b0089008704120410040f05e605e5040b06c905e205e000790077040905de05dd05db006e06c005d8071e040005d405d105d003fa06b705cb05ca005f005d005b03f9005803f803f705c005bf03f205bd03f000540052004d05b8004705b705b505b4003b00390037003105aa05a9069e069c002f002e002d002a03e203e1002500230021001c03df00180016001403dd059a03da04c70008000600030000) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q78xRight.drop 404)) (code:=0x00d800d500d306090606060400c4060306da05ff05fe05fc00b100ae00ad00a900a605f705f506d005f205f005ee05ec05ea00af00a400a30512008a008800860510050f05e705f305e306cc06c806c505050078050005df06c305dc04fb06c105d906bc05d506bb05d206b905ce06b805cc06b40060005e005c005a005904f104f005c106b105be06b005bb00550053004e05b9004806ac06ab06aa003c003a0038003205ab069f05a805a50030003604d8002b05a30027002600240022001d04cf06990017001504cc000e04c8000a0009000700040001) (by decide +kernel) (by decide +kernel))
def z307 : Cubes := (q79xInput.drop 0)
theorem z307Ok : Cover pMiddleFour .small 221 z307 :=
  (q79xDone.slice (offset:=0) (m:=221) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q79xLeft.drop 0)) (code:=0x07170716073e073d0695069204b20690068f04ac0342034103ca034003c5033c03c303c103c003be03bd033203ba033003b703b5032f03b203b003ae03ac032e03a903a8032c03a5032a03a3032903a00327039c032603970391038f0324038d038a038803860321031d0492031903170313049106880310030e030c030b0309037c037a030703760304036f0301036b036903670361035f035c048e02f702f502f102ef02eb02e902e702e102df02db02d5068302cc02ca02b802b40350034e034c034a0348047f02b102af02a802a202a0029e029c029a02970295067b0291028f028d028602830281027f027d02760272026f026902670261025f025d025b0256024f02450243023f022c046d022802260224066e066702140213020f0465020a0208020602040202046401ff01fb01f801f701f201e601e501e301e001dc01d701d501d301d101ce045b01cb01c601c201bd01bb0454056204530561065b045001a30186018106420640063e063b0639016e063504420164016201600633015b01540152014f014c014a014101390441012c011f062407020108043400fd061a061806fd061600f00610042e042d00e300e100dd00db00d9) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q79xRight.drop 0)) (code:=0x04c204c104aa04a90741074004b305940593072803ce03cd03cb03c703c6033d03cc03c203c903bf03c803bc03bb03b903b803b603b403b303b103af03ad03ab03aa03c403a703a6032b03a403a203a10328039d039b0398039203900325038e038b038903870322031e031c031a03180314031206890311030f030d0385030a037d037b0379037703050370036d036c036a036803620360035d02fd02f802f602f202f002ec02ea02e802e202e002dc02d602d202cd02cb02b902b50351034f034d034b034902b302b202b002a902a302a1029f029d029b02980296067c02920290028e0287028402820280027e027702730270026a026802620260025e025c02570250024602440240022d057902b702270225066f06680215027a0210020c020b02090207020502030201020001fc01f9027101f30264026301e401e101dd01d801d601d401d201cf01cd01cc01c701c301be01bc065f01ae01ad01ac065c055e055d0187018206430641063f063c063a016f063601660165016301610547015c015501530150014d014b0142013a0134012d0120062506210109061c00fe061b0619061706fc00f106f000e600e500e400e200de00dc00da) (by decide +kernel) (by decide +kernel))
def z308 : Cubes := (q88xInput.drop 378)
theorem z308Ok : Cover pMiddleFour .small 134 z308 :=
  (q88xDone.slice (offset:=378) (m:=134) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q88xLeft.drop 378)) (code:=0x014701450143013f013c01370135013301320130012e043e054001290127043c012401220439011e011c011805380537011301110536010e010c010b010501030101053300fc06f700f600f500f400f300ee00ec06ee00ea00e000df00d6052700ce0525042600c9052400c606e406e100c206df041e00c000bf00b700b500b400b200aa051b05f900a1009f009c009a0098009405160084050d050b06ca06c6007c04fd0071006f006b0069040303fe06ba03fc06b504f205c806b305c203f404ee06ad005004eb04ea004b004904e600440040003e05b206a6003d04df06a303e806a1003404de04dc03e504db069d04d904d6069a071b04d3001e0011059f059e059d04cb000d04c904c6) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q88xRight.drop 378)) (code:=0x0148014601440140013d01380136070505430131012f043f0541012a0128043d01250123043a062a011d011901150627011401120110010f010d070101060104010200ff0532061506f606f5071f06f400ef00ed06ef06ed042c042b060d00d0042800cc042700ca00c800c706e506e2060206e0041f06de060100b800b606d400b300ab00a705fa00a200a0009d009b0099009506cd00850082008006cb06c705e1007300720070006c006a040403ff05d303fd06b604f305c905c405c303f504ef06ae005105ba004f004c004a03ef04e50041003f04e205b004e104e006a403e906a20035003304dd03e605a705a604da002905a104d5002004d1001203de0010000f059c04ca000c0598) (by decide +kernel) (by decide +kernel))
def z309 : Cubes := (q89xInput.drop 0)
theorem z309Ok : Cover pMiddleFour .small 199 z309 :=
  (q89xDone.slice (offset:=0) (m:=199) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q89xLeft.drop 0)) (code:=0x03d60595069607150714071307120711034707390737073507330731072f072d04b104b004af04ae072b072903450343033e033b033a033903370336033503330331032d039e03990395038c04960320031f031b0315038303800378037403720371036e035e02fc02fb02f902f302ee058602ed02e602e302dd02d902d702d302d002ce048302c802c602c402c202c102bf048002bd02bc02ba0359035703560354035202ad047d02ac02aa02a602a4047a058102940293028b057e02880285027b0274026d026b0265057d02590258025502530251024e024c024b024902470241023e023c02380234046e022f022e022a022302220576066a021c021a02180217021607210211020d01fd056f01f601f401f001ee01e901e701e201de01da045d01d001c801c4056601c001bf01b9070b01b601b501b4045701b201b10455056301aa01a901a801a7056001a501a1019f019d019c01990193055a0191018f018e018c0558018901840448018006480551055007080171016b016901680167015f015d0159015701560545014e) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q89xRight.drop 0)) (code:=0x03d7073f03d503d403d303d203d103d003cf058f07380736073407320730072e04be04bd04bc04bb072c072a03460344033f04a104a0049f0338049d049c0334049a0499039f039a03960323049704950493068a0316038403810306037503730303030202fe048d048c02fa02f406860685070f0727048a02de02da02d8048702d102cf048402c9067f02c502c3058402c0048102be067d02bb035a035805820355035302ae047e047c02ab02a702a5047b072605800479028c057f02890476027c0275026e026c02660722025a057c057b025402520475024d0474024a024802420678023d02390235046f02300673022b046c046a0220066b021d021b06660665046605700212020e01fe01fa046201f501f101ef01ea01e8056a01df01db045e056801c901c5056701c1056501ba01b801b704590662045801b30661045601af01ab065e065d045201a6045101a201a0019e055c019a01940192044d01900652044a018a064e01850449070a0649017c017a0444017205480443063707060634015e015a0158054601510544) (by decide +kernel) (by decide +kernel))
def z310 : Cubes := (q96xInput.drop 416)
theorem z310Ok : Cover pMiddleFour .small 96 z310 :=
  (q96xDone.slice (offset:=416) (m:=96) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q96xLeft.drop 416)) (code:=0x06e706e600c106dc00be052106d906d700bd00bc00bb00ba00b906d3009e06d100970519009606cf06ce05170515009300920090008f008e0511008305e40081007f007d05090508007b007a05030502007606c40075007404fc006d06c204f9006806bf006706bd05d6006605cf0065006400630062006105c506b20057005606af071d04e8004600450043004205b306a805b105af05ae06a5071c05ac06a0002c069b05a4002804d4001f001b001a00190698059b071a0719000b00050002) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q96xRight.drop 416)) (code:=0x04210420052206dd06db041d052006d806d6051f051e051d051c041b06d205f8051a041a05180418041704160415051405ed009105e805130411050e040e050c050a007e040d040c050705060504040a0501040804ff04fe040704fa0406040505da040205d706be040104f803fb04f705cd04f604f504f403f603f304ed04ec03f105bc04e904e705b604e404e303ee06a906a703ed03ec03eb03ea05ad03e704d703e403e305a203e004d205a004d004ce04cd03dc069703db071804c504c4) (by decide +kernel) (by decide +kernel))
def z311 : Cubes := (q97xInput.drop 0)
theorem z311Ok : Cover pMiddleFour .small 150 z311 :=
  (q97xDone.slice (offset:=0) (m:=150) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q97xLeft.drop 0)) (code:=0x03d80597059604ad0710068d0393068c068b0687058b0382037e0365036403630589035b05870684070d0585068206810680067e05830725028a0723067a0679023b023a02370675070c023202310229057805770221066d021f021e0573057202190669056e066401ec01eb056c056b01d90569056401b001a4055f0658019b01980197055b0196019506510559018d018b0557018805550183064b0553017f017e017d017b017906440178017701760175063d0174017307070170016c013e013b0720062f012b0542053f0126053d053c0121053a011b011a062801160626062307030535010a010705340100061d06fe00fb00fa00f900f806fb06fa06f800f70614052c00f206f306f100eb060f00e900e800e7052800d100cf060b00cd00cb060706eb06e900c506e8) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q97xRight.drop 0)) (code:=0x03d904c304c004ba049e049b0394049804940490048f0308037f03660300058a02ff0588048b0489048802d40486048502c7048202b6047807240477047304720677057a0676047104700233067406720671046b067004690575066c05740468057104670463046101ed056d0460045f0663045c045a0660065a0659044f065706560655044e06540653044c044b0650064f064d0556064c05540447064a070905520647064606450446054f054e054d054c0445054b054a06380549016d06320631063004400704062e062d053e062c043b053b062b06290539043801170437043606220620070006ff061f061e0435043305310530052f052e0432043106f9052d04300613052b061206f20611042f060e052a0529042a060c05260429060a06ec0425042406ea05230422) (by decide +kernel) (by decide +kernel))
def z312 : Cubes := (q103xInput.drop 410)
theorem z312Ok : Cover pMiddleFour .small 21 z312 :=
  (q103xDone.slice (offset:=410) (m:=21) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q103xLeft.drop 410)) (code:=0x0694073a04b8069304b7058e04b6058d04b504b40691058c068e04ab02990279027801ca014905c60599) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q103xRight.drop 410)) (code:=0x059004bf073c04a8073b04a7059204a6059104b904a504a404a304a202e502e4070e0236016a05c70013) (by decide +kernel) (by decide +kernel))
def z313 : Cubes := z290.append 48 z291
theorem z313Ok : Cover pMiddleFour .small 240 z313 :=
  z290Ok.append z291Ok
def z314 : Cubes := z292.append 192 z293
theorem z314Ok : Cover pMiddleFour .small 384 z314 :=
  z292Ok.append z293Ok
def z315 : Cubes := z294.append 192 z295
theorem z315Ok : Cover pMiddleFour .small 292 z315 :=
  z294Ok.append z295Ok
def z316 : Cubes := z296.append 28 z297
theorem z316Ok : Cover pMiddleFour .small 220 z316 :=
  z296Ok.append z297Ok
def z317 : Cubes := z298.append 192 z299
theorem z317Ok : Cover pMiddleFour .small 200 z317 :=
  z298Ok.append z299Ok
def z318 : Cubes := z300.append 174 z301
theorem z318Ok : Cover pMiddleFour .small 182 z318 :=
  z300Ok.append z301Ok
def z319 : Cubes := z302.append 8 z303
theorem z319Ok : Cover pMiddleFour .small 21 z319 :=
  z302Ok.append z303Ok
def z320 : Cubes := z304.append 1 z305
theorem z320Ok : Cover pMiddleFour .small 2 z320 :=
  z304Ok.append z305Ok
def z321 : Cubes := z306.append 108 z307
theorem z321Ok : Cover pMiddleFour .small 329 z321 :=
  z306Ok.append z307Ok
def z322 : Cubes := z308.append 134 z309
theorem z322Ok : Cover pMiddleFour .small 333 z322 :=
  z308Ok.append z309Ok
def z323 : Cubes := z310.append 96 z311
theorem z323Ok : Cover pMiddleFour .small 246 z323 :=
  z310Ok.append z311Ok
def z324 : Cubes := z313.append 240 z314
theorem z324Ok : Cover pMiddleFour .small 624 z324 :=
  z313Ok.append z314Ok
def z325 : Cubes := z315.append 292 z316
theorem z325Ok : Cover pMiddleFour .small 512 z325 :=
  z315Ok.append z316Ok
def z326 : Cubes := z317.append 200 z318
theorem z326Ok : Cover pMiddleFour .small 382 z326 :=
  z317Ok.append z318Ok
def z327 : Cubes := z319.append 21 z320
theorem z327Ok : Cover pMiddleFour .small 23 z327 :=
  z319Ok.append z320Ok
def z328 : Cubes := z321.append 329 z322
theorem z328Ok : Cover pMiddleFour .small 662 z328 :=
  z321Ok.append z322Ok
def z329 : Cubes := z323.append 246 z312
theorem z329Ok : Cover pMiddleFour .small 267 z329 :=
  z323Ok.append z312Ok
def z330 : Cubes := z324.append 624 z325
theorem z330Ok : Cover pMiddleFour .small 1136 z330 :=
  z324Ok.append z325Ok
def z331 : Cubes := z326.append 382 z327
theorem z331Ok : Cover pMiddleFour .small 405 z331 :=
  z326Ok.append z327Ok
def z332 : Cubes := z328.append 662 z329
theorem z332Ok : Cover pMiddleFour .small 929 z332 :=
  z328Ok.append z329Ok
def z333 : Cubes := z330.append 1136 z331
theorem z333Ok : Cover pMiddleFour .small 1541 z333 :=
  z330Ok.append z331Ok
def z334 : Cubes := z333.append 1541 z332
theorem z334Ok : Cover pMiddleFour .small 2470 z334 :=
  z333Ok.append z332Ok
def z335 : Cubes := (q19xInput.drop 100)
theorem z335Ok : Cover pMiddleFour .small 92 z335 :=
  (q19xDone.slice (a:=100) (m:=92) (by decide +kernel)).cover
def z336 : Cubes := q20xInput
theorem z336Ok : Cover pMiddleFour .small 192 z336 :=
  q20xDone.cover
def z337 : Cubes := q21xInput
theorem z337Ok : Cover pMiddleFour .small 192 z337 :=
  q21xDone.cover
def z338 : Cubes := q22xInput
theorem z338Ok : Cover pMiddleFour .small 192 z338 :=
  q22xDone.cover
def z339 : Cubes := q23xInput
theorem z339Ok : Cover pMiddleFour .small 192 z339 :=
  q23xDone.cover
def z340 : Cubes := (q24xInput.drop 0)
theorem z340Ok : Cover pMiddleFour .small 27 z340 :=
  (q24xDone.slice (a:=0) (m:=27) (by decide +kernel)).cover
def z341 : Cubes := (q36xInput.drop 8)
theorem z341Ok : Cover pMiddleFour .small 184 z341 :=
  (q36xDone.slice (a:=8) (m:=184) (by decide +kernel)).cover
def z342 : Cubes := q37xInput
theorem z342Ok : Cover pMiddleFour .small 192 z342 :=
  q37xDone.cover
def z343 : Cubes := q38xInput
theorem z343Ok : Cover pMiddleFour .small 192 z343 :=
  q38xDone.cover
def z344 : Cubes := (q39xInput.drop 0)
theorem z344Ok : Cover pMiddleFour .small 85 z344 :=
  (q39xDone.slice (a:=0) (m:=85) (by decide +kernel)).cover
def z345 : Cubes := (q60xInput.drop 8)
theorem z345Ok : Cover pMiddleFour .small 184 z345 :=
  (q60xDone.slice (a:=8) (m:=184) (by decide +kernel)).cover
def z346 : Cubes := (q61xInput.drop 0)
theorem z346Ok : Cover pMiddleFour .small 3 z346 :=
  (q61xDone.slice (a:=0) (m:=3) (by decide +kernel)).cover
def z347 : Cubes := (q67xInput.drop 15)
theorem z347Ok : Cover pMiddleFour .small 16 z347 :=
  (q67xDone.slice (a:=15) (m:=16) (by decide +kernel)).cover
def z348 : Cubes := (q70xInput.drop 120)
theorem z348Ok : Cover pMiddleFour .small 18 z348 :=
  (q70xDone.slice (a:=120) (m:=18) (by decide +kernel)).cover
def z349 : Cubes := (q72xInput.drop 1)
theorem z349Ok : Cover pMiddleFour .small 3 z349 :=
  (q72xDone.slice (a:=1) (m:=3) (by decide +kernel)).cover
def z350 : Cubes := (q73xInput.drop 0)
theorem z350Ok : Cover pMiddleFour .small 2 z350 :=
  (q73xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z351 : Cubes := (q75xInput.drop 2)
theorem z351Ok : Cover pMiddleFour .small 1 z351 :=
  (q75xDone.slice (a:=2) (m:=1) (by decide +kernel)).cover
def z352 : Cubes := (q76xInput.drop 1)
theorem z352Ok : Cover pMiddleFour .small 2 z352 :=
  (q76xDone.slice (a:=1) (m:=2) (by decide +kernel)).cover
def z353 : Cubes := (q79xInput.drop 221)
theorem z353Ok : Cover pMiddleFour .small 291 z353 :=
  (q79xDone.slice (offset:=221) (m:=291) (by decide +kernel)).apply (z334Ok.routeTo (v:=(q79xLeft.drop 221)) (code:=0x03e802f003e502ef03e2072a03df02ec07270724072103d8072003d5071b03d002e402e2098802dd02db05db02d902d605d902c702c502c102bf02bb02b902b402b203cb03c702a502a3070b02a00869070703c0029f070503ba070302930290028e027c027a097e0864026b026902670265025f025c0258024b06fa0243024203ac024103a905cb085f06f80240085e05c9085c0238023605c806f2022b0221021f0858097808530851084f0215020e03a006ec01fa039805c50847084401e901e206e506e301dd01d505c001cf083a01c701c301c201c001be01ac05ba082d09720190018f018d018c0969017d081c081a0179017801770176017201700816016b06bc016401620157081306b30810095906b006ae01530809099406a60807014b014305a707fe07fc07f6095207f107f007ea01270124069707e0093407df059707db011601140112010f010d010b0593010507d80101059100fc07d400f6099300f107d300e007cb07c507c207ba07b907b707b507b307b2091807ae07ac07aa057a067700c500c300c200c000be067500bc07a707a60577067300ad00ab079e08fb079b07970795009705680664078e078d078b08e608e4008800840082055f007f055e007e007a0078055d0651078808dc08d7007005540780077e08c7063e063a005e00590054054d0051004f004d08be07750772004a00480046062a0043003e076d076907680767003008ae08ab002e002c0029061b00250020001e001c08a8075908a600130012075508a10752089e09910538000a000800060004000206040000) (by decide +kernel) (by decide +kernel)) (z334Ok.routeTo (v:=(q79xRight.drop 221)) (code:=0x03e903e703e603e403e303e103e00729072803db098a03d903d703d603d203d102e502e302df02de02dc087202da02d702d202c802c602c202c002bc02ba02b502b303cc03c803c602a4070c086a070803c203c1070603bc03bb03b702940291028f027d027b0276026e026c026a026802660260025d0259024c024803af03ae03ad03ab03aa087308700715097c06f702c9071102390237085b070e022c0222022009790857021a085208500216098003a1039d039a03990867084801eb01ea01e306e606e401de01d6083f01d001c901c801c4099601c101bf01ad082f082e082c03a803a7018e03950822017e081d081b017a039401c601c501730171016d016c016506bb0163015806b40812081106b206b1015401b2014f06a70808014d014c0144080007ff07fd07f707f307f2013a013401280125069806950935011f07dd07dc0117011501130110010e010c06900106068d0102068b00fd00f800f700f300f200ee00e100dd07c607c307bb091f07b8091c07b4091a067e07af07ad07ab07a807d9068900c4068800c100bf00eb00bd067400b607ca07c900ae00ac079f066a079c07980796009807930096078f08ec078c08e7065b0089008500b5008100800657008d007b065506530652078a07870658064708d10781077f08c808c608c4005f005a0083005300520050004e0992077608b9004b0049004700450044003f076e076a08b208b1003108af0762002f002d002a075c00260619001f001d08a908a707580019061108a408a30753089f089d0607000b000900070005000300010603) (by decide +kernel) (by decide +kernel))
def z354 : Cubes := (q80xInput.drop 0)
theorem z354Ok : Cover pMiddleFour .small 175 z354 :=
  (q80xDone.slice (offset:=0) (m:=175) (by decide +kernel)).apply (z334Ok.routeTo (v:=(q80xLeft.drop 0)) (code:=0x0536053405320530052e052c0392052a0528052605220520051e051a051805160514038b03890388050b050a0508050705050503050104ff04fd04fb04fa04f604f404f204f004ee09a309a1099f099d099c074705f505f405f305f205f105f00999074404ec04ea04e804e6038304e304e104df0381037f037e04dc04da04d8037d037b04d304d104cf04ca04c804c604c004be04bc04ba04b804b604b4037504b004ad04ab037304a8036f04a204a0049e049c036b036903660486048404820364047a04780471046f046d046a035f035e04620461045c035c0458044b044a0449044504430441043f0353035204320430034c0426034a04200348041a04190417073f0413034405e505e30340033f05e2033c0337087d03330331033005e1032d098b032b032a0325073a0738073703230321031e031d0400031b031a073003f403140311030f030c0308030603040302030002fd02fb02f402f203ed) (by decide +kernel) (by decide +kernel)) (z334Ok.routeTo (v:=(q80xRight.drop 0)) (code:=0x0537053505330531052f052d0393052b0529052705230521051f089a0519051705150391038a038e051d051c0509051b050605040502050004fe04fc051304f704f504f304f104ef09a409a209a0099e088f088d099b099a098d088507460745074b074a04ed04eb04e904e704e504e404e204e00382038004de04dd04db04d904d704d504d404d204d004cb04c904c704c104bf04bd04bb04b904b704b504b204b104ae04ac04aa04a904a404a304a1049f049d036c036a048d0487048504830480047b047904720470046e046b0884049704630492045d0481047c044c0474047304460444044204400354088304330431046c042704250421041f041b04670418041504140882034308800341087f033e033d0338033503340332087c032f032e032c087b073d073b04080739040703240322031f040204010735073103fd03f5031503120310030d0309030703050303030102fe02fc03f303ef03ee) (by decide +kernel) (by decide +kernel))
def z355 : Cubes := (q89xInput.drop 199)
theorem z355Ok : Cover pMiddleFour .small 313 z355 :=
  (q89xDone.slice (offset:=199) (m:=313) (by decide +kernel)).apply (z334Ok.routeTo (v:=(q89xLeft.drop 199)) (code:=0x02250223021d021b08550854021802170214021203a6020f084d084c03a4020b084b020803a3084903a206ee0205039f039e02020200039c01fd039b039601f901f806e901f601f406e801f101f006e701e006e201db084201d806e006dd01d201ce01cd06db0973083b06d906d706d601bc01ba01b8083806d301b701b601b001ae06d001aa01a801a606cf083401a0019f0830019d019b019906ca09700195096e01930191018b0189096c01860184018301820180017f017c017b081906c1017406bf016906be06bd016606b901610160015e015c015b06b5080f080e080c0152080a06ac06ab06aa06a906a8080506a401410802013c013b01390950013507ed07eb013201300946012e0941012a0126093e01200938011e011d011c011a011806920691010a010707d700ff00fe00fb068a00f400ef00ec00ea00e8058d07d1068700e5093000e3068600de07cd07cc00db00da00d8092500d6091d00d209170916067a00ce00cd00cb00ca0912091000c900c8090a090700c6067600ba00b800b700b3067100b100b00670066e00a8090300a6057400a400a208fe08fc08f9056b08f800a0079908f608f408f2009e08f0009d08ee009a06630792009400910090008f08ea065e008c065c008b008a08df0086007c007608da007508d8064b07840073007108d508cf006c08cd08cb08c908c5077b063b077a006a08c206380069006808bf0066006400620060005d0635005b0632005608bd062e004c08bb08ba0771004108b805450628003b0626003908b60624003708b406220033003207630760061f061d061c002300210617061506140613001808a50016060e0015060c08a00750074f000e000d000c0605) (by decide +kernel) (by decide +kernel)) (z334Ok.routeTo (v:=(q89xRight.drop 199)) (code:=0x02260224021e021c085609770219084e06f1021302110210020d097603a5020c020a0209084a06f006ef02070206020406ed0203020101ff01fe01fc039706ea05c401f705c301f501f301f2084601ec01e101df01dc05c205c106e106de083e05bd05bc01cb01ca05bb06da06d8099501bd01bb01b906d4083706d2083601b101af06d101ab01a901a701a501a301a106cd083106cc019c019a01980828096f08270194019205b9018a0188018706c606c506c4096309620961096005af017506c0016e016a05ad0168016706ba06b806b706b6015d05ac0159095a015606af080b05a906ad09570150014e05a806a501460142080305a505a1095107ef013607ee07ec013301310947069b09420940093f07e2093a09390933069409320595011905940111068f010801040100068c059000f900f500f000ed058f00e9058e07d200e7093107cf00e400e200df07ce068500dc0684068307bf0924091e0680067d067c067b00cf091500cc091409130911090d0679090b09080906057900bb00b9057800b4067200b2057600af066f00a907a400a7057500a507a0056f08fd08fa056c079a00a1056908f708f508f308f1066708ef0666009b056706620095009205650660065f08e908e808e508e308e108e00087007d08db078608d905580785064a007408d6064908d00553064208cc077d063d077c063c054e08c30639077908c108c0063700670065006300610636005c0634063300570774077308bc062c054806290042076f0546003d003c003a08b70625076c08b5062300350621062005400761002b061e075e061a002208aa053c001b001a0612075708a2060f060d0754053a060b00100608089c0606089b) (by decide +kernel) (by decide +kernel))
def z356 : Cubes := (q90xInput.drop 0)
theorem z356Ok : Cover pMiddleFour .small 205 z356 :=
  (q90xDone.slice (offset:=0) (m:=205) (by decide +kernel)).apply (z334Ok.routeTo (v:=(q90xLeft.drop 0)) (code:=0x0524038f074d098e0602038d038c038704f805ef0386038404d604cd04cc04c404c20378037704b304af04a604a50370049a04980496049504930490048f048e048c048a0488047e047d047704750468036103600464045f045e045b045a04590455045404520451044f044d04480447043d043c0743043a04390437074104350434042b0429042804230422041d041c0416074003420881033a03390336040e040d040b073c04090326040504030320073603ff073203fa03f803f703f6072d03160313030e030a02ff02f902f702f503f103f003eb03ea072c072b03dd03dc0878072307220876071e087503d403d302e802e6071a02e002d802d407180717071602ce02cc02cb02ca02c302bd02b702b602b102af070f03ce03cd02ab02a9098603c9070a086c03c403c3070903be03bd03b903b8098103b5029c070203b3070103b203b0029a0299029702950292028d028b0289028702850283027f05d10278027702740273027206fe026f026d0263026106fc025a02560254025005cc06fb0246023e023c023a085d02340232022f06f3022d02290227) (by decide +kernel) (by decide +kernel)) (z334Ok.routeTo (v:=(q90xRight.drop 0)) (code:=0x05250390098f074c0899050d050c05ea04f905f805e90385037c04ce037a04c504c3037905e80376037404a703720371049b0499036e036d04940491036803670365048b0489047f036303620476046905e705e604650460035d035b035a035904560358045303570450044e03560355043e03510350043b07420438034f0436034e042c042a034b04240349041e034703460345073e05e4033b087e098c040f0329040c0328040a032704060404087a031c07340733031803f90317072f072e05e005df05de030b087902fa02f802f603f202f303ec02f102ee02ed03de0726072502eb087702ea071f02e9071d071c05dd02e702e10874071902d505da02d102d002cf02cd05d8071402c402be02b80712071002b002ae03cf02ad02ac02aa02a8070d086d02a203c5086b02a103bf029e07040983098203b6029d029b03b40868097f03b1070005d402980296086605d3028c028a028802860284028005d2027906ff027505d005cf0271027006fd02640262025e025b0257025505ce05cd02490247023f023d023b06f602350233085a0859022e022a0228) (by decide +kernel) (by decide +kernel))
def z357 : Cubes := (q97xInput.drop 150)
theorem z357Ok : Cover pMiddleFour .small 244 z357 :=
  (q97xDone.slice (offset:=150) (m:=244) (by decide +kernel)).apply (z334Ok.routeTo (v:=(q97xLeft.drop 150)) (code:=0x099005110898050e089608940892074909a5074808910890088e088c088908870886099805ee042f042d03fe098902d307130987086f0985086e09840281027e02520251024f024d024a02450244097d0231023006f4097a06eb01ee01ed01e701e601e401da01d901d706df01d401d301d1097401cc06d501b501b301a401a2019e06cb019706c90196096d096b096a018506c806c7082109680967096606c301810964081e095f06c20818016f015f015a095e095c095b01550151014a0148014701450140013f095507fa06a1069f013e013d069e07f509540953069d069c0137094f094d094c094b094a0949094807e8012f012d012c0944069a012b012901230122093b012109360696011b06930109068e010300fa00e6092f092e092d092c07c700d9092a092909280927092600d70923092200d500d4092106820920068100d300d10919067f00d007b0090e090c00c7090907a900aa09040902090100a307a2090008ff066c066b079d0669009f009c009900930791008e08ed08eb065d078908e206590079007708de0650064f064e08dd064c00720648006f08d20646006e006d078208ce064308ca0640006b0058005506310630062f062d062b00400627003808b30036003408b0076408ac0028002700240618075a0616001706100011060a000f) (by decide +kernel) (by decide +kernel)) (z334Ok.routeTo (v:=(q97xRight.drop 150)) (code:=0x05ec05120510050f089708950893060005ff05fe05fd05fc05fb05fa088a088805f905f705f6034d042e031905dc087105d705d602a702a603ca05d502820865025308630862024e086106f9086005ca06f5097b05c705c601fb01ef084501e8084301e509970841084005bf097506dc083d05be083c0839083501b406ce08330832082b082a0971082905b8082608250824082305b705b605b505b4082005b3081f096505b205b105b005ae08170815081405ab095d05aa080d095808060149080406a30956080107fb05a606a206a007f907f805a405a307f405a205a0059f0138059e094e059d059c059b059a07e9059907e707e6094507e5094307e407e307e1093d093c06990937059807de059607da059207d607d507d0058c058b07c8058a0589092b07c40588058707c1058607c0058507be07bd07bc058405830582058107b6091b0580057f07b1057e090f057d0678057c057b07a50905057307a3066d057207a105710570056e056d056a0668066507940661056607900564056305620561065a056006560654055c055b055a0559064d05570783055608d408d30555064506440552055105500641054f063f07780777054c054b054a0549054707700544076b054307660765054208ad0541075f075d075b053f053e053d0756053b075105390609) (by decide +kernel) (by decide +kernel))
def z358 : Cubes := (q103xInput.drop 431)
theorem z358Ok : Cover pMiddleFour .small 7 z358 :=
  (q103xDone.slice (offset:=431) (m:=7) (by decide +kernel)).apply (z334Ok.routeTo (v:=(q103xLeft.drop 431)) (code:=0x0601088b045703fc03fb03da074e) (by decide +kernel) (by decide +kernel)) (z334Ok.routeTo (v:=(q103xRight.drop 431)) (code:=0x05ed05eb04660412041104100014) (by decide +kernel) (by decide +kernel))
def z359 : Cubes := z335.append 92 z336
theorem z359Ok : Cover pMiddleFour .small 284 z359 :=
  z335Ok.append z336Ok
def z360 : Cubes := z337.append 192 z338
theorem z360Ok : Cover pMiddleFour .small 384 z360 :=
  z337Ok.append z338Ok
def z361 : Cubes := z339.append 192 z340
theorem z361Ok : Cover pMiddleFour .small 219 z361 :=
  z339Ok.append z340Ok
def z362 : Cubes := z341.append 184 z342
theorem z362Ok : Cover pMiddleFour .small 376 z362 :=
  z341Ok.append z342Ok
def z363 : Cubes := z343.append 192 z344
theorem z363Ok : Cover pMiddleFour .small 277 z363 :=
  z343Ok.append z344Ok
def z364 : Cubes := z345.append 184 z346
theorem z364Ok : Cover pMiddleFour .small 187 z364 :=
  z345Ok.append z346Ok
def z365 : Cubes := z347.append 16 z348
theorem z365Ok : Cover pMiddleFour .small 34 z365 :=
  z347Ok.append z348Ok
def z366 : Cubes := z349.append 3 z350
theorem z366Ok : Cover pMiddleFour .small 5 z366 :=
  z349Ok.append z350Ok
def z367 : Cubes := z351.append 1 z352
theorem z367Ok : Cover pMiddleFour .small 3 z367 :=
  z351Ok.append z352Ok
def z368 : Cubes := z353.append 291 z354
theorem z368Ok : Cover pMiddleFour .small 466 z368 :=
  z353Ok.append z354Ok
def z369 : Cubes := z355.append 313 z356
theorem z369Ok : Cover pMiddleFour .small 518 z369 :=
  z355Ok.append z356Ok
def z370 : Cubes := z357.append 244 z358
theorem z370Ok : Cover pMiddleFour .small 251 z370 :=
  z357Ok.append z358Ok
def z371 : Cubes := z359.append 284 z360
theorem z371Ok : Cover pMiddleFour .small 668 z371 :=
  z359Ok.append z360Ok
def z372 : Cubes := z361.append 219 z362
theorem z372Ok : Cover pMiddleFour .small 595 z372 :=
  z361Ok.append z362Ok
def z373 : Cubes := z363.append 277 z364
theorem z373Ok : Cover pMiddleFour .small 464 z373 :=
  z363Ok.append z364Ok
def z374 : Cubes := z365.append 34 z366
theorem z374Ok : Cover pMiddleFour .small 39 z374 :=
  z365Ok.append z366Ok
def z375 : Cubes := z367.append 3 z368
theorem z375Ok : Cover pMiddleFour .small 469 z375 :=
  z367Ok.append z368Ok
def z376 : Cubes := z369.append 518 z370
theorem z376Ok : Cover pMiddleFour .small 769 z376 :=
  z369Ok.append z370Ok
def z377 : Cubes := z371.append 668 z372
theorem z377Ok : Cover pMiddleFour .small 1263 z377 :=
  z371Ok.append z372Ok
def z378 : Cubes := z373.append 464 z374
theorem z378Ok : Cover pMiddleFour .small 503 z378 :=
  z373Ok.append z374Ok
def z379 : Cubes := z375.append 469 z376
theorem z379Ok : Cover pMiddleFour .small 1238 z379 :=
  z375Ok.append z376Ok
def z380 : Cubes := z377.append 1263 z378
theorem z380Ok : Cover pMiddleFour .small 1766 z380 :=
  z377Ok.append z378Ok
def z381 : Cubes := z380.append 1766 z379
theorem z381Ok : Cover pMiddleFour .small 3004 z381 :=
  z380Ok.append z379Ok
def z382 : Cubes := (q24xInput.drop 27)
theorem z382Ok : Cover pMiddleFour .small 165 z382 :=
  (q24xDone.slice (a:=27) (m:=165) (by decide +kernel)).cover
def z383 : Cubes := q25xInput
theorem z383Ok : Cover pMiddleFour .small 192 z383 :=
  q25xDone.cover
def z384 : Cubes := q26xInput
theorem z384Ok : Cover pMiddleFour .small 192 z384 :=
  q26xDone.cover
def z385 : Cubes := q27xInput
theorem z385Ok : Cover pMiddleFour .small 192 z385 :=
  q27xDone.cover
def z386 : Cubes := (q28xInput.drop 0)
theorem z386Ok : Cover pMiddleFour .small 25 z386 :=
  (q28xDone.slice (a:=0) (m:=25) (by decide +kernel)).cover
def z387 : Cubes := (q39xInput.drop 85)
theorem z387Ok : Cover pMiddleFour .small 107 z387 :=
  (q39xDone.slice (a:=85) (m:=107) (by decide +kernel)).cover
def z388 : Cubes := q40xInput
theorem z388Ok : Cover pMiddleFour .small 192 z388 :=
  q40xDone.cover
def z389 : Cubes := q41xInput
theorem z389Ok : Cover pMiddleFour .small 192 z389 :=
  q41xDone.cover
def z390 : Cubes := q42xInput
theorem z390Ok : Cover pMiddleFour .small 192 z390 :=
  q42xDone.cover
def z391 : Cubes := (q43xInput.drop 0)
theorem z391Ok : Cover pMiddleFour .small 139 z391 :=
  (q43xDone.slice (a:=0) (m:=139) (by decide +kernel)).cover
def z392 : Cubes := (q61xInput.drop 3)
theorem z392Ok : Cover pMiddleFour .small 155 z392 :=
  (q61xDone.slice (a:=3) (m:=155) (by decide +kernel)).cover
def z393 : Cubes := (q67xInput.drop 31)
theorem z393Ok : Cover pMiddleFour .small 64 z393 :=
  (q67xDone.slice (a:=31) (m:=64) (by decide +kernel)).cover
def z394 : Cubes := (q70xInput.drop 138)
theorem z394Ok : Cover pMiddleFour .small 19 z394 :=
  (q70xDone.slice (a:=138) (m:=19) (by decide +kernel)).cover
def z395 : Cubes := (q72xInput.drop 4)
theorem z395Ok : Cover pMiddleFour .small 12 z395 :=
  (q72xDone.slice (a:=4) (m:=12) (by decide +kernel)).cover
def z396 : Cubes := (q73xInput.drop 2)
theorem z396Ok : Cover pMiddleFour .small 6 z396 :=
  (q73xDone.slice (a:=2) (m:=6) (by decide +kernel)).cover
def z397 : Cubes := (q80xInput.drop 175)
theorem z397Ok : Cover pMiddleFour .small 337 z397 :=
  (q80xDone.slice (offset:=175) (m:=337) (by decide +kernel)).apply (z381Ok.routeTo (v:=(q80xLeft.drop 175)) (code:=0x01c3069101bc01ba0a3901b50a3701b401b30a3301b201b00b990b9803a701af0a2d0a2b01ac03a10a280a270a250a2401a901a50a1c0a1a068d019b07d901970a0e018b068b0a0c0a090183017d0178017401730172039301700391038c09fc016d07c107c009f90b8909f607bd016509f0067d09ee09ec015e09ea09e9015c015b09e709e609e5015909e209e009df09dd09dc09db0388038501580156015509d709d609d40678067609d109d009cf09cd0b87015209cc01510b840b83014e067209c70b8007a70b7c07a509bf09bd07a309b709b60b780b77014309ac09ab09a9013d013c013b09a709a60b7109a309a209a1037f013501340132013106660b6f0b6b099b099a06640b670b650b630128037701240992078b0990098e01190b5d098a098809870b590984097f010f077b0b540b4f0b4b064e0b490b47064c0b4409740b410972064b0b3f09700b3c096e00fe0b350771077009680b2f0967096600f70b2e00f500f30b2d0648076900ee00ed0b2c095c095b075a00d900d800d5064009540950094b00d00b260b240b1f0b1d09480946063b0b1509440750074f063a0941093f093d074c093a093900be00bc00bb074700b4074400b200b0093400aa00a6093209310930092f0632092c09280b0609260b010b0006310afe092009190afa009d062e09120af7090f090e00990af30af1090a00970095072e0093072d0091072a008d008b008406260aeb072209060905062509020ae808ff0ae5061e071d08f508f308f208f008ee0078071908e9006b07160067006300610713005c061206110052005008db004808da08d80ad208d4003c003b003a060f0ace07040acc0acb003408ce06ff0ac908cd08cb0030002c00250022001c06e808be001a06ef08bb06e7060406ea000d000a0008000600040002000006c406c206e4) (by decide +kernel) (by decide +kernel)) (z381Ok.routeTo (v:=(q80xRight.drop 175)) (code:=0x01c401c201bd01bb01b901b607eb0a360a350a340a320a300b9a07ea03a80b970a2e0a2c0a2a03a20a29039e0a26039c01aa01a60a1d0a1b0a18019c01990198018d018c0a0d018a07d70184017e0179017503980397039401710392038d09fd0b9b07ec01b709fa0b8a0a3101b1016609f1016409ef09ed0a230a220a21015d09e80a200a1f039b09e409e309e10a1e09de07b30389039a038609da015709d909d803840a1209d3015401530a100a0f09ce019601950b8601940b850150014f0a0201810b91018009c4014c09c009be014809b8014609b50145014401410176013e016f038e016e09a80b730b7209a401380137038b0136037e0133037b09a0099f0b6c099c012f0b690b680b660b640129037801250b5e011f0991098f0788098b011609890b5c0b5a0b5809800110010d0b550b500b4c09780b4a0b48097701060b430b4209730b4009710b3e0b3d010200ff096c00fd00fa09690b30076c00f900f8096500f600f4076a0964096307680767096000e3075e00dd00da095800d6095609550951094c00d10b270b250b200b1e00ce00cb0b170b1600c707510b120b1109420940093e074d00c400c300bf00bd075c095900d4095700b300b100ac00ab00a70933094a094900cf092e0b080929092700a20b0c074b0925092300c100c00917073609130af809110910009b009a090d0af2090b00980096009409090092072c008f008e008c00850aee07230aea0907008309040903090109000ae608fd08fc008108f4008008f1007c007908ec0072006c07170068006400620060005d005b005800530051004a0049004708d90046003f003d004f07050ad1070807070acd0041004008cf0aca06fe003306fb0031002d00260023001d0bb508c306e308bc001906eb00130012000e000b0009000700050003000106c506c306bf) (by decide +kernel) (by decide +kernel))
def z398 : Cubes := (q81xInput.drop 0)
theorem z398Ok : Cover pMiddleFour .small 327 z398 :=
  (q81xDone.slice (offset:=0) (m:=327) (by decide +kernel)).apply (z381Ok.routeTo (v:=(q81xLeft.drop 0)) (code:=0x05fe05fc05fa05f805ef05e505e305e105d905d705d305d105c805c2036e05b005ae05aa05a4036a059b05990593058f03670365058c035e035c035a03570355035303510582034d034a03460344034005750573056f05690567056505600555054f033b0bb003380336033403330331032f032d032b032a0327053f032503230539031f031d031b0319052d052b0317052a0529052805220521051d05190baf03120bae0ab8050a05070504050004f8088f088e0ab706c806c70ba3030c04df02ff02fc04d904d704d502fb0ab208750ab10ab004c204c004be04bc04b104af04a4049b04970492048b048504830480047e06aa02ea02e50aaa02e30aa7047404720aa202df046e02de0a9e046c045d02dc02da04570453045102d8044f0446044204350430042e02d5042b04290426042302d402d302d202d102cd02cb02c902c702c502c302bd02bb02b902b802b602b402b30a96041e0a9402b00a9302af0a910bb90a8f0a8d0a8c02ae0a8b0a890417041302a602a00a87029e02990a840a820a800a7f0a7e0297029502940292040d040b02900408040203ff03fd03fc03fa028b02890287028503f8028403f50a7d03f408400a7b03f103ef083e028103ea03e80a7903e6083c03e303df03dd03db027d027a0a7502710a72025e025c025a024c082a02430240023a023802360a700a6e0a6d02350a6b0a6a082202320820022d02280a660bb80bb702250a630a61081a02220220021b0219021708190a5f0818021302110210020e020c020a020808130203020101ff01fd01fc01ee080f01eb0a5901e701e603d003ce01e40a5703cb01e201e101e001de01dc01da03c603c4080c0a55080b03c003bd08070a530a520a5001d30a4d03b303ad0a4b0a4901d201d10a470a440a3d01c5) (by decide +kernel) (by decide +kernel)) (z381Ok.routeTo (v:=(q81xRight.drop 0)) (code:=0x05ff05fd05fb05f905f005f705e405f605da05d805d405d205c905c3036f05b105af05ab05a505a3059c059a0594059003680366058d035f035d035b03580356035403520583034e034b034703450341057605740570056a05680566056105560550054c058e033903370335034903480330032e033f033e032805400564032405630320031e031c031a052e052c033c055f055e055d0523055c051e051a055b0313055a0bb3054e0508054d050104f90bba0ba406e6088a08890bbb030d04e004de02fd04da04d804d60ab40ab304d104cd04cc04c304c104bf04bd04b204b004a5049c04980493048c048604840481047f02ee0aad0aac0aab0aa90aa8047504730aa30aa1046f0aa00a9f046d045e045b045904580454045202d904500447044304360431042f042d042c042a042704240aae02eb02e902e802ce02cc02ca02c802c602c402be02bc02e10aa602b702b50aa50aa404710a95085a0a9d0a920a9c04630a900a8e041b0a9b0a9a0a8a045c041402a702a10a88029f0a860a850a830a81040f040e02980296044e029304340433040a04090432040003fe042803fb028c028a0288028603f903f703f60a99042204210a7c03f203f003ee028203eb03e90a7a03e703e5042003e003de03dc027e027b0a7602720260025f025d025b024d024702440241023b023902370a710a6f03da0a6c03d903d802340233022f022e0a680a6703d703d60a650a640a6203d5022302210a60021a0218021602150214081702120a5e020f020d020b0209020502040202020001fe03d401ef01ed01ec01e803d303d203d103cf01e50a5803cc01e303ca03c901df01dd01db03c703c503c30a5603c203c103be03bc0a5403b80a510a4f0a4e03b403ae0a4c0a4a0a480b9e01d007f501c701c6) (by decide +kernel) (by decide +kernel))
def z399 : Cubes := (q90xInput.drop 205)
theorem z399Ok : Cover pMiddleFour .small 307 z399 :=
  (q90xDone.slice (offset:=205) (m:=307) (by decide +kernel)).apply (z381Ok.routeTo (v:=(q90xLeft.drop 205)) (code:=0x04e304e1030004dd087c087904d404d204ce087304ca04c804c6087204c40aaf02ed02ec02e7086b086a047c047b086702e0085f04700468085c0465046404610a9802cf0a9702c102bf084e041c084c0418041202aa02a402a2029c029a041104100ba003ed03e403e203e10838027c027802760274026f026d026b02690832083002630261082d0256025402520250024e024a0248082b024608280827023e023c0825082308210229081d081c081b0224021e021c0a5d01fa01f801f401f20810080a080903ba03b9080503b703b603b103a9069507fb07fa01ca0a4307f30a3e07f207f10a3a07ed03a603a507e407e1039d01a701a307db019f01920190018e07d507d307d20a050a040b940b8f09fe07c309f409f20162038a015f07b4038307b009cb0b820b7d0b7b014a0147066c079f0b7909b909b309b109af0b760b6e0b6d0b6a07940b60012c012a012601230121078f078d011e011c011a0117065d0115078507820114011301120b53097a0b510b4d0b4507740b390b370b330b31076d076b00f100ef00eb00ea0765076400e60762095d00e200db00d70b28094e094d063e0b2207550b1907530752074e093b0b0d0b0b0b09074500b700b500af074200a80635073c0b070b040b020924073a0afd07380afc091c0afb0af90af6073207310730072b09080727008800860aec061f071f0ae20ade0add0adc08f7071a007d007a00750718006f006a006906180ad807110ad708e20614005e0059070d0055005408e0070a08de07090ad3070307020036060d08d00700003206fc060a06fa08ca002e0ac50028002706f706f50ac306f2001b06e5001600150014001006c0) (by decide +kernel) (by decide +kernel)) (z381Ok.routeTo (v:=(q90xRight.drop 205)) (code:=0x087e04e20301087d02fe02fa08780876087402f904cb04c904c702f804c502ef06a906a806a702e6047d0869086802e4086006a6085e046904670466085b046206a502d006a402c202c002b1084d02ad0849084602ab02a502a3029d029b084308420ba10283083b0280083a083908360279027702750270026e026c026a069d02650264026202580257025502530251024f024b0249069a069902450242023f023d082608240231022a022702260b9f0697021f021d081601fb01f901f501f301f001d901d803bb01d7080601d6080203b203aa069601cf01ce01cb07f406920a3f01c101c007ef07ee07e907e807e501ab07de01a801a401a101a001930191018f07d607d4018507d107d00a0309ff07c5068409f509f307b501610160015a0b8807b107ab09c90b7e014b09c307a2066d07a009bb09ba09b4079e09b009ae099e099d06650b620b61012d012b0127066201220790078e078a011d011b0118065e078707860783078107800983097b077a0b520b4e0b4607750b3a0b380b340b32076e064900f200f000ec0646076600e800e700e40760064200dc07590952094f0758063f07560b210b1a07540b140b10093c0b0e09380b0a00b900b800b6074300ae00a90636073d092b0b050b03073b0aff0922091f091e091d07370914062d07330af50af400900728008a008900870aed06200ae40ae308fb08fa071c08f808f6007e007b00760071007008e70ada06190ad9071208e606170615070e005a00570056070c070b004b061008dd08dc08d200390037060e0701003508cc06fd060b0ac70609002f08c60ac408c5002406f606f308c108bd06e2001706ed06ec001106c1) (by decide +kernel) (by decide +kernel))
def z400 : Cubes := (q91xInput.drop 0)
theorem z400Ok : Cover pMiddleFour .small 46 z400 :=
  (q91xDone.slice (offset:=0) (m:=46) (by decide +kernel)).apply (z381Ok.routeTo (v:=(q91xLeft.drop 0)) (code:=0x05e905e705df037405ce08b4059f0598059608b205950ac0036303600579056d0562033a08a808a7052605240314051b089d051605140bac0ba60ba506ca06c906c60ab60ab503090307030604ee088704e604e5088208810302087f) (by decide +kernel) (by decide +kernel)) (z381Ok.routeTo (v:=(q91xRight.drop 0)) (code:=0x05ea05e805e00375037206be05a008b3059706bd08b1036903640abf057a056e033d08a906b006af05270ab90315051c0518051705150bad06d506d406d006cf0ba206ae030a06ad030806ac030504ec08840883030304e4088006ab) (by decide +kernel) (by decide +kernel))
def z401 : Cubes := (q97xInput.drop 394)
theorem z401Ok : Cover pMiddleFour .small 118 z401 :=
  (q97xDone.slice (offset:=394) (m:=118) (by decide +kernel)).apply (z381Ok.routeTo (v:=(q97xLeft.drop 394)) (code:=0x010c010b010a07790778077707760109010801070105010401030101010000fc00fb076f096200e9076300e50b2b07610b2a075f00e100e000df00de00d300d20b2300cd00cc0b1b00ca00c900c800c600c5093700c20749074800ba093500ad00a5073f073e00a400a3073900a100a0009f009e07340916009c090c07290af007260aef0725072407210ae90ae7072000820ae10ae0071e0adf08f9007f007700740073006e006d0066006508e408e307100ad5005f004e004d004c004500440ad000430042003e00380ac806f906f8002b002a002908c4002108c20020001f001e0ac106f00018000f000c) (by decide +kernel) (by decide +kernel)) (z381Ok.routeTo (v:=(q97xRight.drop 394)) (code:=0x0b56097c097906510650064f064d07730976097507720b3b096f0b36096d096b096a064a064709610645095f06440643095e06410b29095a075d075b09530757063d0b1c0947063c0b180b1309450b0f0943074a093606390638074606370741074006340633092d092a06300921091b091a09180735062f0915072f062c062b062a062906280627062406230622062108fe061d061c061b061a071b08ef08ed08eb08ea0adb08e80715071408e50ad606160613070f08e10ad408df08d708d6070608d50acf08d308d1060c0ac6060808c908c808c7060706f4060608c008bf06f10ac2060506ee06e106e9) (by decide +kernel) (by decide +kernel))
def z402 : Cubes := (q98xInput.drop 0)
theorem z402Ok : Cover pMiddleFour .small 357 z402 :=
  (q98xDone.slice (offset:=0) (m:=357) (by decide +kernel)).apply (z381Ok.routeTo (v:=(q98xLeft.drop 0)) (code:=0x0602060005f305f105ed05eb05de05dd05db05d505cf08b905cc05ca05c605c405c108b805bf05be05bc08b605ba05b905b705b605b405b205ac05a805a605a1059d05910bb40361058b08b00589058805860584058108ae057f057d057c057b05770571056b08ad0559055708ab055305510bb20bb10aba08a6054b08a4054a08a305470545054405430541053d053c053a08a105370535053308a005310530052f0525051f051305120510089b050e050d050b05090505050204ff04fd089804fb04fa04f604f404f2089608950894089308920891089006ce06cd06cc06cb088d088c088b04f004ef088804ea04e904e8088504dc04db087704cf04bb04b9087104b704b504b304ae04ac04ab04aa04a804a604a304a1049f049d0499049504940490086f048e048d0489086d04870482047a08640479086208610476046a085d0460045f045a0455044d044b044a0448044404400857043d043c043a085504370425085308520851041f041d041a04190416041502ac02a80844040c0407040604050403040103f303ec0a780a770837083502730833026802670266082f0259082c08290230081f081e0207020601f701f601f101ea01e903cd03c803bf080408030bb6080003b003af03ac03ab0a460a4507f801cc07f60b9d01c901c80a3c01bf01be0b9c01b80a2f07e707e603a403a303a0039f01a207dc019e019d0a140b960b95019a07d801890188018701860a0601820b92017f017c017b017a01770399039603950390038f07c807c707c60b8d07c4016c07c20b8c0b8b07bf016b016a01690168016707ba07b9016307b707b609eb0387038207af09d207ae07ac07aa07a907a80b8109c607a60b7f014d0b7a09c1014907a109bc01420b750140013f079d079c079b013a013903810380037d037c0130012e079509960793037a037909950994099301200789098d098c0b5b0784098609850b5709810111097e097d077e077d010e) (by decide +kernel) (by decide +kernel)) (z381Ok.routeTo (v:=(q98xRight.drop 0)) (code:=0x06030601037605f205ee05ec037308ba05dc05d605d0037105cd05cb05c705c5037005c0036d08b705bd05bb08b5036c05b8036b05b505b305ad05a905a705a2059e059206b903620359058a0350034f0587058508af034c0580057e0343034205780572056c06b808ac0558055408aa055206b206b10abb033208a5032c0329054905480546032608a20542053e0322053b032105380536053405320318089f089e031605200311089c0511050f0310089a050c089905060503030f04fe030e04fc089704f704f504f306e006df06de06dd06dc06db06da06d906d806d706d606d306d206d104f1030b04ed04eb0886030404e7087b087a04d304d002f704ba02f604b804b604b402f504ad02f402f304a904a702f204a204a0049e049a04960870049102f1048f086e048a02f00488086c08660865086302e204780477046b02dd0859085802db045602d7044c02d6044904450441043f043e0856043b04390438085406a302ba02b20850084f084b084a08480847084502a906a20291028f0841028e0404028d083f083d027f06a106a0069f0834069e08310a740a73069c082e069b06980a69022c022b08150814081208110a5c0a5b0a5a080e080d080801d501d403b5080107ff07fe07fd07fc01cd069407f907f706930a420a410a4006900a3b07f0068f0a38068e01ae01ad07e307e207e007df07dd0a190a170a160a150a130a1107da068c0a0b0a0a0a080a07068a0b930a0107cf0b900a0007ce0b8e07cd07cc07cb07ca07c90689068806870686068509fb068306820681068009f809f707be07bc07bb067f067e07b8067c067b067a07b209d506790677067507ad0674067309ca09c806710670066f09c509c2066e07a4066b066a09b209ad0b7409aa0669066806670b7009a5079a0799079807970796099909980997066307920791066106600b5f078c065f065c065b065a06590658065709820656077f0655065406530652077c) (by decide +kernel) (by decide +kernel))
def z403 : Cubes := (q103xInput.drop 438)
theorem z403Ok : Cover pMiddleFour .small 10 z403 :=
  (q103xDone.slice (offset:=438) (m:=10) (by decide +kernel)).apply (z381Ok.routeTo (v:=(q103xLeft.drop 438)) (code:=0x05e605e20abe0abd0abc0bab0baa0ba90ba80ba7) (by decide +kernel) (by decide +kernel)) (z381Ok.routeTo (v:=(q103xRight.drop 438)) (code:=0x05f505f406bc06bb06ba06b706b606b506b406b3) (by decide +kernel) (by decide +kernel))
def z404 : Cubes := z382.append 165 z383
theorem z404Ok : Cover pMiddleFour .small 357 z404 :=
  z382Ok.append z383Ok
def z405 : Cubes := z384.append 192 z385
theorem z405Ok : Cover pMiddleFour .small 384 z405 :=
  z384Ok.append z385Ok
def z406 : Cubes := z386.append 25 z387
theorem z406Ok : Cover pMiddleFour .small 132 z406 :=
  z386Ok.append z387Ok
def z407 : Cubes := z388.append 192 z389
theorem z407Ok : Cover pMiddleFour .small 384 z407 :=
  z388Ok.append z389Ok
def z408 : Cubes := z390.append 192 z391
theorem z408Ok : Cover pMiddleFour .small 331 z408 :=
  z390Ok.append z391Ok
def z409 : Cubes := z392.append 155 z393
theorem z409Ok : Cover pMiddleFour .small 219 z409 :=
  z392Ok.append z393Ok
def z410 : Cubes := z394.append 19 z395
theorem z410Ok : Cover pMiddleFour .small 31 z410 :=
  z394Ok.append z395Ok
def z411 : Cubes := z396.append 6 z397
theorem z411Ok : Cover pMiddleFour .small 343 z411 :=
  z396Ok.append z397Ok
def z412 : Cubes := z398.append 327 z399
theorem z412Ok : Cover pMiddleFour .small 634 z412 :=
  z398Ok.append z399Ok
def z413 : Cubes := z400.append 46 z401
theorem z413Ok : Cover pMiddleFour .small 164 z413 :=
  z400Ok.append z401Ok
def z414 : Cubes := z402.append 357 z403
theorem z414Ok : Cover pMiddleFour .small 367 z414 :=
  z402Ok.append z403Ok
def z415 : Cubes := z404.append 357 z405
theorem z415Ok : Cover pMiddleFour .small 741 z415 :=
  z404Ok.append z405Ok
def z416 : Cubes := z406.append 132 z407
theorem z416Ok : Cover pMiddleFour .small 516 z416 :=
  z406Ok.append z407Ok
def z417 : Cubes := z408.append 331 z409
theorem z417Ok : Cover pMiddleFour .small 550 z417 :=
  z408Ok.append z409Ok
def z418 : Cubes := z410.append 31 z411
theorem z418Ok : Cover pMiddleFour .small 374 z418 :=
  z410Ok.append z411Ok
def z419 : Cubes := z412.append 634 z413
theorem z419Ok : Cover pMiddleFour .small 798 z419 :=
  z412Ok.append z413Ok
def z420 : Cubes := z415.append 741 z416
theorem z420Ok : Cover pMiddleFour .small 1257 z420 :=
  z415Ok.append z416Ok
def z421 : Cubes := z417.append 550 z418
theorem z421Ok : Cover pMiddleFour .small 924 z421 :=
  z417Ok.append z418Ok
def z422 : Cubes := z419.append 798 z414
theorem z422Ok : Cover pMiddleFour .small 1165 z422 :=
  z419Ok.append z414Ok
def z423 : Cubes := z420.append 1257 z421
theorem z423Ok : Cover pMiddleFour .small 2181 z423 :=
  z420Ok.append z421Ok
def z424 : Cubes := z423.append 2181 z422
theorem z424Ok : Cover pMiddleFour .small 3346 z424 :=
  z423Ok.append z422Ok
def z425 : Cubes := (q28xInput.drop 25)
theorem z425Ok : Cover pMiddleFour .small 167 z425 :=
  (q28xDone.slice (a:=25) (m:=167) (by decide +kernel)).cover
def z426 : Cubes := q29xInput
theorem z426Ok : Cover pMiddleFour .small 192 z426 :=
  q29xDone.cover
def z427 : Cubes := (q30xInput.drop 0)
theorem z427Ok : Cover pMiddleFour .small 39 z427 :=
  (q30xDone.slice (a:=0) (m:=39) (by decide +kernel)).cover
def z428 : Cubes := (q43xInput.drop 139)
theorem z428Ok : Cover pMiddleFour .small 53 z428 :=
  (q43xDone.slice (a:=139) (m:=53) (by decide +kernel)).cover
def z429 : Cubes := q44xInput
theorem z429Ok : Cover pMiddleFour .small 192 z429 :=
  q44xDone.cover
def z430 : Cubes := q45xInput
theorem z430Ok : Cover pMiddleFour .small 192 z430 :=
  q45xDone.cover
def z431 : Cubes := (q46xInput.drop 0)
theorem z431Ok : Cover pMiddleFour .small 186 z431 :=
  (q46xDone.slice (a:=0) (m:=186) (by decide +kernel)).cover
def z432 : Cubes := (q61xInput.drop 158)
theorem z432Ok : Cover pMiddleFour .small 34 z432 :=
  (q61xDone.slice (a:=158) (m:=34) (by decide +kernel)).cover
def z433 : Cubes := (q62xInput.drop 0)
theorem z433Ok : Cover pMiddleFour .small 105 z433 :=
  (q62xDone.slice (a:=0) (m:=105) (by decide +kernel)).cover
def z434 : Cubes := (q67xInput.drop 95)
theorem z434Ok : Cover pMiddleFour .small 83 z434 :=
  (q67xDone.slice (a:=95) (m:=83) (by decide +kernel)).cover
def z435 : Cubes := (q70xInput.drop 157)
theorem z435Ok : Cover pMiddleFour .small 11 z435 :=
  (q70xDone.slice (a:=157) (m:=11) (by decide +kernel)).cover
def z436 : Cubes := (q72xInput.drop 16)
theorem z436Ok : Cover pMiddleFour .small 22 z436 :=
  (q72xDone.slice (a:=16) (m:=22) (by decide +kernel)).cover
def z437 : Cubes := (q73xInput.drop 8)
theorem z437Ok : Cover pMiddleFour .small 7 z437 :=
  (q73xDone.slice (a:=8) (m:=7) (by decide +kernel)).cover
def z438 : Cubes := (q81xInput.drop 327)
theorem z438Ok : Cover pMiddleFour .small 185 z438 :=
  (q81xDone.slice (offset:=327) (m:=185) (by decide +kernel)).apply (z424Ok.routeTo (v:=(q81xLeft.drop 327)) (code:=0x0bca0a630a620bc90a600bc80bc600f200f1030f00ef0bc1030b030900e700e403070304067a0a5d0bba00df030200db06730bb50bb40a530a500a4e0baf06700bab0a480ba90ba60ba10a460a4500cf0b990b960a400b9400c80b920a3e00c400bc00b400b300b10a3a0a370a350a340a3306620b8700a900a40a2f0a2d0a2a0b800a270b7c0b7a0a24009a00980095009300920703065f009100900a20008c008b065900870086007f06580a1a06560a190b6e0a1700750a160b6c06540a110b6a0a10006d006b06530a0f06520a0c07890065065100610701005d005b00580a07077e0b5d0a020b580b560a000b5509fd09fc076c09fa0b5109f80b4f004809f6004106fe06fc06fa06f809f20b4b09ec09ea0b4509e809e60b43073307320030002d063d0752063c09e40b3e09e209e009df002806f306f2072c06f106f006ec002307490b39072a0729001b0013063a000f072707250b2f09d000060005000006e406e206df06d906d706d306d106cf) (by decide +kernel) (by decide +kernel)) (z424Ok.routeTo (v:=(q81xRight.drop 327)) (code:=0x0a650a640a770bf70a610a5f0bc708130812031a00f00bc2030c030a00e800e5030803050be20a5e0bbb0a57030303000a560a550a540bb30a510a4f0bb00bae0bac0a490baa0ba70ba20a470ba000d00b9a0b970a410b9500c90b930a3f00c500bd00b502fe00b20a3b0b8f0a360b8d0b8a0a320b8800aa00a50b840a2e0a2b0b810a280b7d0b7b0a25009b0099009600940705070400b000ae00ad0a2100a607c4008a008807a60080007e0b6f0b7f0a290b7e0a18009f0a230b780a130a120b6b0b69006e006c0b670b660a0e0a0d0b6507ab006400620702005e005c00590b630a060b5e0b5a0b590b570a0109ff09fe0b5409fb0b530b5209f90b50004909f7070006ff06fd06fb06f909f30b4c09ed0b470b4609e909e70b4406f706f60034002e07550b4209e50b410b4009e309e1002b002907310730072d06f506f406ed002409da0b3a001c06ea0022001409d30728000e09d10009000800070724073706e506e306e006da06d806d406d206d0) (by decide +kernel) (by decide +kernel))
def z439 : Cubes := (q82xInput.drop 0)
theorem z439Ok : Cover pMiddleFour .small 400 z439 :=
  (q82xDone.slice (offset:=0) (m:=400) (by decide +kernel)).apply (z424Ok.routeTo (v:=(q82xLeft.drop 0)) (code:=0x0630062a06280d0609ca09c906200b2b0d11061502fa060e060c060906070605060305ff02f702f605f802f302f102ee05f305f005e605e405e205e005d205ce05ca05c605c305c005be05bc05ba05b405b205b005ae05ac05aa05a205a0059c059a0598059405920590058e058c058a05860580057e057c057a05780576057405720570056e056c056a05680566056405620560055e055c055a0558055605540550054e054c054a0546054405420540053e053c053a0538053605320530052e052c052a05270523051f051b05190517051505130511050f050d06c409b202ea050802e502e302e2050602de0b1c04ee04ea04e604da04d804d404d004cd04cb04c604c204be04ba04b804b604b404b204b004ae04a704a504a204a0049e049c04960491048f0d0d04890488048404820480047f047e047c047b0479047704750ccc02dc02d702d502cd0470046e02ca02c202c106b502be0466045604520451044f044c0448044504410440043f043d043b043a04380437043504330431042d042b0429042504230421041f041d041b041904180417041504130411097b02bc04090c9e0c9d0c9c0b100b0f0b0e0b0d070c0b0c06b303fd03fb06b1096d02b502b302ad02ab02a902a706af029e029b028d028803f5028203e903e703e303e103df03dd03db03d703d303cf03cd03cb03c903c603c403c203b403b00706026902670265025d02590257024f024703ad023d03a5039a0398039602180216092b0adb020e020b0209020501ff01f701f503850ad20ad101e201de01dc01d501d301d101c70379037301c201c001bc01b6036f03670c4006a00ac501af0ac20ac00c3a0abc0aba0ab80ab60ab40aae03540c340191018d018a08b50c300aa10c2e0a9f0a9e01770c2b0171016c01690163089c03430341033e03390a9a0161088e032e0a920c1e0c1a0c18015d015b0a8c0a8a014b08760a890c0a0a810c080c0601440a7e0c010a7c0bff0bfe0a79013b0bf90134012e012d0324012c01290128031b068501260a7601250bec0be90be60a730be3012201200bdd0a71011c011901130a6d0bdb03110bd9010e010b0a6c0bd40bd30bd20a6a01070a680bcd0103) (by decide +kernel) (by decide +kernel)) (z424Ok.routeTo (v:=(q82xRight.drop 0)) (code:=0x0633062b06290d0709cb062706210b2c061a061f02fb060f060d060a060806060604060002f80b2805f902f402f202ef05f405f105e705e505e305e105d305cf05cb05c705c405c105bf05bd05bb05b505b305b105af05ad05ab05a305a1059d059b0599059505930591058f058d058b05870581057f057d057b05790577057505730571056f056d056b05690567056505630561055f055d055b0559055705550551054f054d054b0547054505430541053f053d053b0539053705330531052f052d052b09b405240520051c051a05180516051405120510050e09b302eb050909b102e602e409af05070cd404f704ef04eb04e704db04d904d504d104ce04cc04c704c304bf04bb04b904b704b504b304b104af04a804a604a304a1049f049d04970492049006c0051e051d048504830481050c050b047d050a047a04780476099902e902e102d602ce04f8046f02cb02c309890984046b046704cf045304ca045004ad044904ac044204ab04aa043e043c04a9043904a4043604340432042e042c042a0426042404220420041e041c041a049b049a041604140412097c097a048e0d0a0d090d08071f071e071d071c096e071b099a03fe03fc099802da02b602b402ae02ac02aa02a802a3029f029c028e03f903f6028303ea03e803e403e203e003de03dc03d803d403d003ce03cc03ca03c703c503c303b503b1070b026a02680266025e025a02580aec024803ae023e03a6039b0399039702190217092c020f0241020c024002060239023801f603860ad301e7022401df01dd022301d4021c01c8037a039401c301c101bd01b7037003900c4101b20ac601b00ac30ac10c3b0abd0abb0ab90ab70ab50aaf03550aab0192018e018b08b60c310aa20c2f0aa00c2d01780c2c0172016d016a089d0c2903440342033f033a0a9b0a980333032f0a930c1f0a900c190884015c0a8d0a8b0879032d0c120c0b0a820c090c0701450a7f0c020a7d0c000a7b0a7a013c0bfa0135012f032603250323085c0bf6031c0bf00bee0a8e015a0c130bea0be70a740be4014d014c0a720a880147011a01140a6e031303120c050140010c0a780bfd0a6b0bfc0bcf01390a690bce0104) (by decide +kernel) (by decide +kernel))
def z440 : Cubes := (q91xInput.drop 46)
theorem z440Ok : Cover pMiddleFour .small 424 z440 :=
  (q91xDone.slice (offset:=46) (m:=424) (by decide +kernel)).apply (z424Ok.routeTo (v:=(q91xLeft.drop 46)) (code:=0x062e062c06250623062209c70cff061309c209c10610060b060105fd0cfb05fb09bf0cf805fa0cf60cf50cf30cf105f205ec05ea05d505d405d00b2405b805b605a805530552054805280b2002e709a209a10504050309a00502050102df04e404e204e004de04dc0cd204990cd0049804940493048a048602d809920cc909910cc10cc0098b0cbd04720471098a02c802c00cbb098304680b160427040d040804040ca10d0b0c9f0c9a0c98070e070d097103ff02b702a50c9302a202a102a0029d0c8e028f028c0afc028603f803f709660af80c8b03f4096403f203f103d203d10c8403c103c00c7f095b0c7d0c7b03b703b6095403b20aef0952026b0aed02630261025f025b024d09500c6e0c6c0c6a03ab0c680c670c650c64022e039c0938093603950393021b0ade02150210092802080c5409210c5309200c5101fa01f80c4f0c4d01ef0c4a06a10905037108fa01b8036603640363035d035c035b03590358035708e20ac401ae069808dc01a30c3501a2019e019c0c320aa60aa50aa40184018108ad0176034f034e016808a0034a0165089e03400897033d08950c260334015f0c220c2008880a940a9108850c170c1508820153087708750c1008720a870c0e0c0c03280a840a83014601410c0306870861013a0133013103270bf40bf208550854085308500be5084c084b0bde0845084401110837082f082d082c082a0bd70826010d0bd50823067b0bd00106081d081c0bcb010000fd00f3030e0bc40810080e00e90bbf0bbd08040800067407fd0bb90bb800e10bb607fa00dc0bb200da00d807f607f5067107f107f0066d07ef0ba400d207ec066b0b9e07ea07e90b9c066907e60a4300ce07e207df07dd00cc07d600c300be00ba00b800b60a3c07cb0a390a380b8e0b8b00ac07c807c707c207bd0b8207bb00a107b70a260b79008e008d0b7500850081007d0a1c07a20b7107a0079d079a0074079707950b6d00720b68078f078a0066005a0056077f0b610a05077b07780b5b0a0300500646004a0046004500440043064209f40b4a0b490040003f003e003d07610760075f00370035075d003300310758002f063e07530750074e074c002a0027072f06ee09dd0b3c0b3b0021001f06eb07470b3600150b32074606e9072206e8073b07390738073506e606e106db06d5) (by decide +kernel) (by decide +kernel)) (z424Ok.routeTo (v:=(q91xRight.drop 46)) (code:=0x062f062d0626062409c8061c0d0009c306120cfe061109c0060205fe0cfc0cfa02f50cf909be0cf709bd0cf40cf206ca0cea05eb05d609b605d105c805b905b705a909b50ce60549052902e806c309a30cd605050b1d0cd5099f099e06c104e504e304e104df04dd0cd3099c0cd10ccf0495099b06bc048702d9099302d002cf098d098c0cbf0cbe04730cbc02c906b609880987046c046902bd04280976097504050ca20d0c0ca00c9b0c9907170716071506b202b802a602a40b0a0b090b080b070291029006ac028706ab0968096702840af902810af7096503f30c8a095f095e0c85095d095c0c800c7e026e0c7c095609550c6f0953026c06aa0aee06a9026402620260025c024e02440ae70c6d0c6b023f0945023a0c660943022f093a0939093709350934093206a606a50211020a09270207092202000c52091f01fb01f90c500c4e01f001ed06a201d2037201bf01b908ee036508ed035e0aca0ac908e40ac808e301b10c3e0c3c06990c3806960ab20ab1019f019d0c3306950187018601850182017908ac0350016e08a10167089f016601640899089808960c280c270c2501600c230c210889068f0c1b088608830c160c1401540878014a0c11014901480c0f0c0d0329086c086b086708650a8006880862085f085d013201300bf50bf30bed06820beb0be8084f0be106800bdf01170116011201100830082e0bd8082b0829082708250bd60824067c0bd1081f081e0bcc0a660817081600f400ee0bc50bc3080f080b0bc00bbe08050677067507fe0a5b0a5a00e20bb700de00dd07f907f800d907f70bb1067207f20bad066e0a4b0ba507ed0ba3066c0b9f0b9d0a4407e8066a07e707e507e407e307e007de07db0b9107d407d100bb00b900b7066807cc0b90066406630b8c07c90b890b8507c307be0a2c07bc07ba07b807b30a22008f065b07a907a507a407a3007c007b0a1b0b700657079b079907980a150a140793079107900a0b0786078000570b640b62077d077c064b0b5c0a040771064707690b4e0b4d07660765064309f509f109f00b4809ef076307620641003a003900380036075e075c0b3f06400757063f07540751074f074d09de0b3d072b06ef063b09dc09db0b380b37001e001909d500160b330011000b0723073d073c073a0001073606e7072e06dc06d6) (by decide +kernel) (by decide +kernel))
def z441 : Cubes := (q98xInput.drop 357)
theorem z441Ok : Cover pMiddleFour .small 155 z441 :=
  (q98xDone.slice (offset:=357) (m:=155) (by decide +kernel)).apply (z424Ok.routeTo (v:=(q98xLeft.drop 357)) (code:=0x083508330bda08320831010f010a010901080105081a0102010100fe00fc00fa00f900f700f5031000ed00ec00ea030d08080807030608030bbc080200e307ff0a5800e0030100d700d600d500d40a4c00d30ba800d10b9b0b9800cd00cb00ca00c700c607d500c200c100bf02ff07cf07ce07cd00af00ab07c600a800a700a30b8300a200a0009e07b507b407b1009d07ae009c00970b770b7607aa0b7407a80089008400830082007a0079007800770076079600730071006f006a078c00690068006700630783005f0782078100540a090a080b600b5f0053005207760051077407730772076f004f004e004c076b004b076800470042003c003b075a0032002c00260025002009d7001d001a09d4001700120b310745001009d2000d000c0742000a09cf09ce0740073e00040003000206de06dd) (by decide +kernel) (by decide +kernel)) (z424Ok.routeTo (v:=(q98xRight.drop 357)) (code:=0x08360834067f067e067d08280822082108200a67081b0819081800ff081500fb081400f800f60811080d080c00eb080a080900e6080606790a5c0678080106760a5907fc07fb0a5207f407f30a4d066f0a4a07ee07eb0a4207e107dc07da07d907d807d70a3d07d307d200c007d006670666066507ca0b860a3107c50a3007c107c007bf07b907b60661066007b207b007af07ad07ac065e065d065c065a0a1f07a70a1e0a1d0b7307a10b72079f079e079c0655079407920070078e078d078b0788078707850784006006500a0a0055064f064e064d064c077a077907770775064a064906480770076e076d004d0645076a06440767076409ee09eb075b07590756074b074a09d909d8074809d60b3500180b340639063807440b300726074306370741063606350634073f09cd0b2e0b2d09cc0734) (by decide +kernel) (by decide +kernel))
def z442 : Cubes := (q99xInput.drop 0)
theorem z442Ok : Cover pMiddleFour .small 494 z442 :=
  (q99xDone.slice (offset:=0) (m:=494) (by decide +kernel)).apply (z424Ok.routeTo (v:=(q99xLeft.drop 0)) (code:=0x06310d050d040d030d0206180d10061706160b290d010cfd0cf00cef0cee05f709bc05f605f50b2705ee09ba05e809b90ce805df05de05dc05da05d905d705cc0b250b230b2205a60b2105a4059e059605880584058205340ce5052505210ce409b00ce30ce209ab0ce10cdf09a90cdd0cdb02e00cda0cd90b1e0cd704ff04fd04fb04f904f5099d04f204f004ec04e804d604d204c804c404c004bc0d0f0d0e0cce0ccd0b1b0b1a0b1902d402d202d10ccb0cca0cc8098f0cc604740cc3098e02c602c40cba0cb80986046d09810b180b17046404630461045f045e045d045b045904570454044d044a044604430b1504300b13042f0cb30cb20cb10caf0410040f0977040e040c040a0caa0ca90ca70974040704060403040109730970096f02b10b0b02af0b060c920c9103fa02970c8f029402920b030b010b000aff028a0afe096c0afb0afa0c8d096903f0096303ee03ed03eb03e50af40af303d90af003d603d5027e0c890c880c86027a0278027602740c830c8202700c8103bf03be095903bd095803bc03ba0c7409570c720c7003b8070a0709070807070255095102520250024b024902450aea0ae8094f094e03af094c03ac0ae60ae5094a09490948094603aa0ae103a803a703a403a30236023402320230022c022a0228022609410940093f093d0c620c61021f0c6003a203a1093b03a00c5b039f0c590c57039d03920391038e093102140213092e0adc02120c550929020d020409250202020101fd0ad9091d091c0ad8038c0919091709150ad70ad6038b038a038803870c4c0c4b01ee01ec01ea090f01e80ad0090c01e4090b0acf038409090383038101e001da01d801d701d601d001ce09030902090109000c480c470c460380037f08fe037e037d037b037803760375037401be01bb01ba08f608f4036d036b036908f203680c4308ef0acc0c420361036008e8035f08e6035a0c3f08e108e00c3d01ad0abf0c390abe08dd01ab01a901a80c3701a501a40c3608d901a10ab0019b019a019908d408d308d10aad08cf035601960195019408ca0aaa08c908c80aa808c7035308c408c20189018808bf08bd018308ba08b808b70aa30180017f017e08b0017d017c017a0175017401730352035108a808a6034d0c2a08a2034b03490347034603450a9c033b03380a9903370a970335088f0c2403320331088b0330088a0c1d0c1c015e0a8f015901580156015501520150087d087b087a0873032c0870032b0a85032a086a0869086801430142013f013e013d013801370136012a03220320031f031e031d085703190bf10bef0a7501240851012301210be0011f011d0a7008480846084308410840083e0318083b0317031603150314) (by decide +kernel) (by decide +kernel)) (z424Ok.routeTo (v:=(q99xRight.drop 0)) (code:=0x063206ce02fd061b02fc09c609c509c40b2a06cd02f906cc02f002ed02ec0ced0cec09bb0ceb06cb05ef05ed05e90ce909b80b260ce705dd05db09b705d805cd05c906c905c205a706c805a5059f0597058905850583053506c50526052206c20b1f09ae09ad09ac09aa0ce00cde09a80cdc09a709a609a50cd809a4050004fe04fc04fa04f604f404f304f104ed04e904d704d304c904c504c104bd048c072106bb06ba06b906b806b7099702d3099609950994099002cc0cc70cc50cc40cc202c702c502bf0cb90cb709850982046a06b40465098004620460097f0cb5045c045a04580455044e044b04470444097e097d0b140b120cb4097902bb0cb00cae09780cad0cac0cab040b02ba02b90ca80ca60ca50ca40ca3040207180714071302b206b002b0029a02990b050c9002980296029502930b040b0206ae06ad028b02890afd096b0285096a0c8c0af60af503ef096203ec03e603da02800af20af109610960027f027d027c0c87027b027902770275027302720271026f0c7a095a0c790c780c770c7603bb0c750c73026d0c7103b9071207110710070f0256025402530251024c024a02460aeb0ae9024302420c69094d094b06a806a7023c023b0ae409470ae30ae203a90ae00adf09440237023502330231022d022b0229022709420c630225093e022202210220021e0c5f093c0c5e0c5d0c5c0c5a021d0c58039e0c560933038f021a0930092f0add06a4092d06a3092a0ada092602030924092301fe01fc091e01f4091b091a01f30918091601f209140913091203890ad501f10ad40911091001eb01e9090e01e6090d01e501e3090a0ace0acd0908038201e101db01d909070906090401cf01cd0c4901cc01cb01ca01c901c60c4508ff0c4408fd01c5037c08fc037701c408fb08f908f808f701b508f5036e036c036a08f308f101b408f001b308ec08eb08ea08e908e70acb08e5069f0ac7069e069d08df069c069b069a08de01ac01aa08db01a701a608da06970ab308d801a008d708d608d50198019708d208d00aac08ce08cd08cc08cb01930190018f0aa9018c0aa708c608c508c308c108c0069408be08bc08bb08b90693069208b408b308b208b108af08ae017b08ab08aa08a90170016f016b08a708a508a408a3034c089b03480162089a0a9d033c08940893089208910336089006910a96088d088c0a950690068e068d0887068c088108800157087f087e0151014f087c014e087408710a86086f086e086d068b068a06890c0408660864086308600bfb085e0bf8012b085b03210127085a08590858085606860684068308520681084e084d084a0849011e011b011808470a6f08420115083f083d083c083a08390bdc0838) (by decide +kernel) (by decide +kernel))
def z443 : Cubes := (q103xInput.drop 448)
theorem z443Ok : Cover pMiddleFour .small 15 z443 :=
  (q103xDone.slice (offset:=448) (m:=15) (by decide +kernel)).apply (z424Ok.routeTo (v:=(q103xLeft.drop 448)) (code:=0x0619061405c5048d072002db0cb60b1109720c970c960c9503c803b30362) (by decide +kernel) (by decide +kernel)) (z424Ok.routeTo (v:=(q103xRight.drop 448)) (code:=0x061e061d05fc06c706c602dd048b06bf071a071906be06bd0c940400038d) (by decide +kernel) (by decide +kernel))
def z444 : Cubes := z425.append 167 z426
theorem z444Ok : Cover pMiddleFour .small 359 z444 :=
  z425Ok.append z426Ok
def z445 : Cubes := z427.append 39 z428
theorem z445Ok : Cover pMiddleFour .small 92 z445 :=
  z427Ok.append z428Ok
def z446 : Cubes := z429.append 192 z430
theorem z446Ok : Cover pMiddleFour .small 384 z446 :=
  z429Ok.append z430Ok
def z447 : Cubes := z431.append 186 z432
theorem z447Ok : Cover pMiddleFour .small 220 z447 :=
  z431Ok.append z432Ok
def z448 : Cubes := z433.append 105 z434
theorem z448Ok : Cover pMiddleFour .small 188 z448 :=
  z433Ok.append z434Ok
def z449 : Cubes := z435.append 11 z436
theorem z449Ok : Cover pMiddleFour .small 33 z449 :=
  z435Ok.append z436Ok
def z450 : Cubes := z437.append 7 z438
theorem z450Ok : Cover pMiddleFour .small 192 z450 :=
  z437Ok.append z438Ok
def z451 : Cubes := z439.append 400 z440
theorem z451Ok : Cover pMiddleFour .small 824 z451 :=
  z439Ok.append z440Ok
def z452 : Cubes := z441.append 155 z442
theorem z452Ok : Cover pMiddleFour .small 649 z452 :=
  z441Ok.append z442Ok
def z453 : Cubes := z444.append 359 z445
theorem z453Ok : Cover pMiddleFour .small 451 z453 :=
  z444Ok.append z445Ok
def z454 : Cubes := z446.append 384 z447
theorem z454Ok : Cover pMiddleFour .small 604 z454 :=
  z446Ok.append z447Ok
def z455 : Cubes := z448.append 188 z449
theorem z455Ok : Cover pMiddleFour .small 221 z455 :=
  z448Ok.append z449Ok
def z456 : Cubes := z450.append 192 z451
theorem z456Ok : Cover pMiddleFour .small 1016 z456 :=
  z450Ok.append z451Ok
def z457 : Cubes := z452.append 649 z443
theorem z457Ok : Cover pMiddleFour .small 664 z457 :=
  z452Ok.append z443Ok
def z458 : Cubes := z453.append 451 z454
theorem z458Ok : Cover pMiddleFour .small 1055 z458 :=
  z453Ok.append z454Ok
def z459 : Cubes := z455.append 221 z456
theorem z459Ok : Cover pMiddleFour .small 1237 z459 :=
  z455Ok.append z456Ok
def z460 : Cubes := z458.append 1055 z459
theorem z460Ok : Cover pMiddleFour .small 2292 z460 :=
  z458Ok.append z459Ok
def z461 : Cubes := z460.append 2292 z457
theorem z461Ok : Cover pMiddleFour .small 2956 z461 :=
  z460Ok.append z457Ok
def z462 : Cubes := (q30xInput.drop 39)
theorem z462Ok : Cover pMiddleFour .small 153 z462 :=
  (q30xDone.slice (a:=39) (m:=153) (by decide +kernel)).cover
def z463 : Cubes := (q31xInput.drop 0)
theorem z463Ok : Cover pMiddleFour .small 32 z463 :=
  (q31xDone.slice (a:=0) (m:=32) (by decide +kernel)).cover
def z464 : Cubes := (q46xInput.drop 186)
theorem z464Ok : Cover pMiddleFour .small 6 z464 :=
  (q46xDone.slice (a:=186) (m:=6) (by decide +kernel)).cover
def z465 : Cubes := q47xInput
theorem z465Ok : Cover pMiddleFour .small 192 z465 :=
  q47xDone.cover
def z466 : Cubes := q48xInput
theorem z466Ok : Cover pMiddleFour .small 192 z466 :=
  q48xDone.cover
def z467 : Cubes := (q49xInput.drop 0)
theorem z467Ok : Cover pMiddleFour .small 8 z467 :=
  (q49xDone.slice (a:=0) (m:=8) (by decide +kernel)).cover
def z468 : Cubes := (q62xInput.drop 105)
theorem z468Ok : Cover pMiddleFour .small 87 z468 :=
  (q62xDone.slice (a:=105) (m:=87) (by decide +kernel)).cover
def z469 : Cubes := (q63xInput.drop 0)
theorem z469Ok : Cover pMiddleFour .small 4 z469 :=
  (q63xDone.slice (a:=0) (m:=4) (by decide +kernel)).cover
def z470 : Cubes := (q67xInput.drop 178)
theorem z470Ok : Cover pMiddleFour .small 14 z470 :=
  (q67xDone.slice (a:=178) (m:=14) (by decide +kernel)).cover
def z471 : Cubes := (q68xInput.drop 0)
theorem z471Ok : Cover pMiddleFour .small 50 z471 :=
  (q68xDone.slice (a:=0) (m:=50) (by decide +kernel)).cover
def z472 : Cubes := (q70xInput.drop 168)
theorem z472Ok : Cover pMiddleFour .small 22 z472 :=
  (q70xDone.slice (a:=168) (m:=22) (by decide +kernel)).cover
def z473 : Cubes := (q72xInput.drop 38)
theorem z473Ok : Cover pMiddleFour .small 16 z473 :=
  (q72xDone.slice (a:=38) (m:=16) (by decide +kernel)).cover
def z474 : Cubes := (q73xInput.drop 15)
theorem z474Ok : Cover pMiddleFour .small 3 z474 :=
  (q73xDone.slice (a:=15) (m:=3) (by decide +kernel)).cover
def z475 : Cubes := (q75xInput.drop 3)
theorem z475Ok : Cover pMiddleFour .small 1 z475 :=
  (q75xDone.slice (a:=3) (m:=1) (by decide +kernel)).cover
def z476 : Cubes := (q82xInput.drop 400)
theorem z476Ok : Cover pMiddleFour .small 112 z476 :=
  (q82xDone.slice (offset:=400) (m:=112) (by decide +kernel)).apply (z461Ok.routeTo (v:=(q82xLeft.drop 400)) (code:=0x00a8058b00a700a600a00191058504300584057f07a707a609440088008205710428042707a0056d0423056a079a041e07930792006b006304c704c204be078c00570056005400520050004e04140413078a0925041104100041077f077d003e003d053a053904bd050204bb07790777077504f604b504b304b1003a003600340771003004f5052d052c04ac0408001e040504f2040404ed0500076304a504a3075f090b075d001304a1049f049d000e000d075b090707580400090100070512051108fb000004e704e608f6049604fc04950493050404920490048c048a0488) (by decide +kernel) (by decide +kernel)) (z461Ok.routeTo (v:=(q82xRight.drop 400)) (code:=0x05ad097505ac05ab00a10192058607ae0954009207a8057c05750089008304ce056f056e07a1079f056c056b079b0564055f07a2006c006404c804c304cb00740058054c005500530051004f05590558079009260923054a005d0780077e003f005c04c104c004bf05380537077a0778077604f7050104b404b2003b0037003507720031002704af04ae04ad00230029076404f400180520051f04aa04ab04a40760075e090a04eb04fd04a0049e000f05150908075a090500090902000804e9001108fc050d050c075507540497074e0508074c050505030491048d048b0489) (by decide +kernel) (by decide +kernel))
def z477 : Cubes := (q83xInput.drop 0)
theorem z477Ok : Cover pMiddleFour .small 399 z477 :=
  (q83xDone.slice (offset:=0) (m:=399) (by decide +kernel)).apply (z461Ok.routeTo (v:=(q83xLeft.drop 0)) (code:=0x08f2018d08f103f108ef03ef03ed03e903dd018a08ee0b780b8b0b760b7403d303d10b8a03cc03cb03c803c503c303c103bc03ba03b903b703b503b203ad03aa03a803a703a503a403a203a1039d0391038d038b03890381037f037d037b0379037403720370036e036d036b036908e60360035e035d0359035503530739073808e508e408e308e208e1073708df08dd07340b6e0b6c0b6a0350034e034c08db08da0b640b6208d808d703460b8908d4072207210720071f07150714032f032d070e070d0324031e031a08d106fa08d00311030b06f706f602fa02f602f402f202ec02ea02e002de02dc08cf02d702d502cb02c902c702c5018302c308cd0b4d0b410b3f08cb08ca08c808c601810b390b3708c408c208c006d002b702b502b202b008ba02a602a402a2029a0b2e0b2d02990b2c02960290028a02880b86017f08b706a80b2708b208b008ae06a50b14069f0b120b100b0e0b0c027702750179026d026c026a026308a402580256024b08a004da04d804d7089a06700246066f0245024301760171016f08980897089508910ae0016c016b08900add0adc0adb0168088e0ad90ad80ad7088d0242088c066106600889088708850ad50ad30acd0acc023702330231022e022c022802260224022202200879021a02160215064e08760874064b087006470212046c0160015e015a086e086d0aa4086b0aa20aa10a9f06430a9d0a9b08670a95020c020a0204020201ff01f801f601f401f2085e01560152014f085a06370857085508530a620a6108510a5f0a5d063301ed01ea01e801e408470b7d01db01d301d10462061e0a1d061c0a19083d0a170a1606170a12045a08370a0b0a0a0a090a0806120a00083309f109f001ce0122012001cc011d011c01180829011701c00827060009d9082409d701bb0822011401b709d005f9080d05ee010c010801ae00ff05e100fc00fb01aa01a705d90801099f00fa01a3019f098a07f507f307f107f007ef07ee05c200ec00e700e300dc00db00da019a07dc0971097007d700ce00cd00cc00c700c300c2019600c105a305a207d207d107d000c0043e096707cb059407c507c407c007be00b8058f00ac07b6) (by decide +kernel) (by decide +kernel)) (z461Ok.routeTo (v:=(q83xRight.drop 0)) (code:=0x08f303f403f303f208f003f003ee03ea03de018b0b7a0b7903d90b770b7503eb03d203ce03cd03e803e703e603c403c203e503bb03e403b803b603b303e303e203a903e103a603e003a303df039e0392038e038c038a03820380037e037c037a037503730371036f03dc036c036a03680361035f03db035a0356035407410b7208ed08ec08eb08ea08e9074008e008de0b700b6f0b6d0b6b0351034f034d08e8073e0b650b6308d9072d0347072a08d50398039703960395039403930330032e038803870325031f031b08d206fb03170312030c0367036602fb02f702f502f302ed02eb02e102df0b5002db02d802d602cc02ca02c802c606dc02c408ce01820b420b4008cc06d708c908c708c50b3a0b3806d208c308c106d102b802b602b302b108bb02a702a502a3029b0b8804e508b9029802970291028b028906aa0b28017e06a90b4308b308b108af06a60b8508a80b130b110b0f0b0d02b40276017a026e02ab026b0264067b02590257024c08a10675089b06720b2b06b406b306ae06ad024401800172017008ab08aa089608920ae1016d066308a7068d0b050b040169088f0ada0b030b02068c0273068b068a088b088a088808860ad60ad40ace0658023802340232022f022d02290227022502230250087a024d0217024a021408770875064c0162064802130161086f015f015b0aa70aa60aa5086c0aa306440aa0086a0a9e0a9c0a960210020d020b02050203020001f901f701f501f3085f016301530159063808590858085608540a6308520a6001f00a5e01ef01ee01eb01e901e5084801dd01dc01f101d201380a5c0a5b061d0a1a084f0a580a5706180a13083b08380a530a520a510a500a01083608340831060f01e10123012101cd011e01c9082b082a082801c1084601d80826082505ff01bc09d3082101b801d005fa080e05ef010d010901af0805080405e009ad01ab01a809a405d805d105d001b201a0098b05c707f407f2098905c605c405c300ed00e800e400dd097c07e4019b07fc05cf099c07d800cf00f607f700c807d305a40197019505be05bd098505bc00eb00ea07e705ba098400ba07e207e107c107bf00d600b600d000ab) (by decide +kernel) (by decide +kernel))
def z478 : Cubes := (q91xInput.drop 470)
theorem z478Ok : Cover pMiddleFour .small 42 z478 :=
  (q91xDone.slice (offset:=470) (m:=42) (by decide +kernel)).apply (z461Ok.routeTo (v:=(q91xLeft.drop 470)) (code:=0x002e052e002a002804b0052b0020090e0529052805250523001b090c001904f004ee001604a90761051804fe0012049b0499000c075905140904000508ff0003049804e8050f08f70752050b050908f40506048e) (by decide +kernel) (by decide +kernel)) (z461Ok.routeTo (v:=(q91xRight.drop 470)) (code:=0x002f0910002b090f002500220407052a076a076905260524001c090d001a04f104ef001700150403051904ea0909049c049a0906000b000a0757000609000004000208fe08fd08f807530751050a08f50507048f) (by decide +kernel) (by decide +kernel))
def z479 : Cubes := q92xInput
theorem z479Ok : Cover pMiddleFour .small 512 z479 :=
  q92xDone.apply (z461Ok.routeTo (v:=q92xLeft) (code:=0x02bf02bd06cb06ca06c906c806c606c402bc02bb02ba02b906be06bc02ae02ac029e029c04e306b706b5028c02860284028306ab0b250b230b220b210b1f0b1d06a406a20b190b1706a10b160b15069e069d027e027c069a06990698069706950693027b027a02790278068e02710689068706850270026f0681067f0268026602650261067d067c0b000afe0afc0afa0af8025c0af60af40af20af006790aef0b820b80067404d90aed01780899066b066a0669066806670666066506640ae80ae60ae40ae206620240023e023d065e065d065b023c0ad00acf0657023b023a0239023602350230022b022a0ac90ac70ac50ac30ac10abf0abd0abb0ab9021f0ab60ab4021e021c0ab10aaf04d408730872087106490aad0aab015c0aa90aa80a9a0a9902110642020e0a930a910a8f0a8d0a8b0a890a870a850a830a810a7f0a7d02090a7a01fd01fb01fa046a0468063d0a72085c014e0a70085b0a6e0a6c0636014b0a690a680a660a640a59014901480a540a4e01ec0a4c062e0a4a0a480a460a440a420a400a3f0a3d0a3b0a390a370a3506270a320a300a2e01e00a2b0a2901df0a270a250a2301d701d501d408430a20045c0a18061901370a0e0a0c0a0606140a030a0209fe09fd09fb09f9061009f709f609f409ee09ed09eb09e9060c060a09e709e609e409e309e109df01c6060309dc09da01c401c301be01bd05fe09d505fd09d405fc09cf081f01b501b401b309ca044c05f605f5081905f3011309c5081709c209c009bf05f205f105f009be09bd081001b109b901b009b709b405ea09b2080809b105e705e509af09ae0104010101ad01ac09ab09a909a8080201a901a501a405d705d509a005d205ce099b00f809990997099501a20992098f00f707f6098d098c00f0044605c1098707eb0986098205b805b600e6097f097e00e100df00de05b207e3019c00d805b0097900d700d300d1097707dd0199019805aa04430972096f07da05a700ca096e00c505a007ce059d096907cd059c043b07ca0437096507c80964059507c204350593096207ba09610590095f00b200b0095d095c00af00ad095900a90958019300a400a207b4009d009b0099018f018e058904d304d20957009707b1058307ab09530951042d094f094e0090008f042b094c057a094b094909470946008c008b008a008600840574057304d104d004cc057009410425093e0568007b093b0567056609390798093707970936041f0562056100730935041a0934055b006e05550930006d0553092d00690067006600650061005f055004c904c504c4054e054d0928005907890924078709210549091f004c091e0547091c0544091a0919004a054009170916053d00480047004600430042004004fa04bc04f804b904b8077b0534040c0038053307700531052f) (by decide +kernel) (by decide +kernel)) (z461Ok.routeTo (v:=q92xRight) (code:=0x02c002be0b320b310b300b2f06c706c506c306c206c106c006bf06bd02af02ad029f029d0b87029508b8028d0287028506ac02820b260b2408b406a70b200b1e017d06a30b1a0b18047608a906a00b0b0b0a027f027d0b090b080b070b0606960694069206910690068f0274027208a606880686068406830682068002690267067e02620260025f0b010aff0afd0afb0af9025d0af70af50af30af1067a06780b830b8104e004df0aee04740177066c017501740173016e0470089408930ae90ae70ae50ae3016a0241023f0ad2065f0ad1065c065a065901670acb06560655065406530b7f0652065106500aca0ac80ac60ac40ac20ac00abe0abc0aba0ab80ab70ab50ab3064f0ab20ab0064d064a0166016501640aae0aac015d0aaa0645086908680a980a97020f0a940a920a900a8e0a8c0a8a0a880a860a840a820a800a7e0a7c0a7b01fe01fc0a79046b0469063e015401500464063a06390a6f0a6d014d014c063506340a670a650632014a06310a550a4f0a4d0630062f0a4b0a490a470a450a430a41062a0a3e0a3c0a3a0a380a3601400a330a310a2f0a2d0a2c0a2a06220a280a260a240a2201d60a2106210620045d061a0a140a110a0f06150a070a050a04061309ff061109fc09fa083509f8045509f509ef060e09ec09ea060d060b09e8060809e5060609e209e009de060409dd09db01c5060201bf09d8011609d60115082309d1082009ce01b609cd05fb09cb044d081b081a05f4081809c709c609c409c309c101120111081608150814081109bc09bb09ba080f09b809b5080a09b3080905e905e805e609b005e3010505e205df05de09ac09aa080309a705db01a609a609a309a107fd05d300f905cd05cc099a0998099609940993099005cb00f5098e044800f1044707ed098807ec05c0098305b905b70981098005b500e200e0097d097b05b1019d00d907e0097a097800d400d207de097605af05ae09740444097307db044007d900cb07d600c605a1059f059e096a043f043d043c043a0438059905980597059607c30436096307bc07bb05920591096000b300b1058d07b8058c095b095a00aa07b5019400a500a3009f009e009c009a019007b3058a009804db07b20588058707ad058205810952042e057e057d0091094d042c057b07a40579094a09480577008d094505760087008500810080007f007e04cd042a09420426093f0569079e093c00760422093a07990938042105650420056307960560041c041b055e055c093204180554092f078e092e055200680551092c00620060005e04ca04c6054f005b04150929005a054b04120788092207860920004d0785091d05460545091b0542091805410782053f053e00490781053c00440914091304fb003c04f904ba0536077c0535040d00390774003205320530) (by decide +kernel) (by decide +kernel))
def z480 : Cubes := (q93xInput.drop 0)
theorem z480Ok : Cover pMiddleFour .small 104 z480 :=
  (q93xDone.slice (offset:=0) (m:=104) (by decide +kernel)).apply (z461Ok.routeTo (v:=(q93xLeft.drop 0)) (code:=0x03f703ec03da03cf03c60b73073f073b03b403b003ae03ab039f039b038f0385038303640362035b0357018807360735073301840731072f0b600b5e072b08d60b5b034403420340033e033d033b033a07270725071b0b5507180716033707130b520332070f032c032b03290709070707050703070106ff0327032603220320031503130309030703050303030102ff06f406f206f00b5102fe06ec02fc02f902f802f002ee02e802e602e402e202dd02d906e806e70b4c06d80b4a0b480b460b440b3d0b3b06d50b360b3506cf06ce) (by decide +kernel) (by decide +kernel)) (z461Ok.routeTo (v:=(q93xRight.drop 0)) (code:=0x074a0745018c03d003c7018903c0073c048403b103af03ac03a0039c03900386038403650363035c0358048201870186035201850b6607300b610b5f0b5d0348047e034503430341033f0729033c0b5a07280726071c071a0719071703380b540b5307120710070c070b032a070a07080706070407020700032806fe0323032103160314030a0308030603040302030006f506f306f106ef06ee06ed02fd06eb06ea02f102ef02e902e702e502e3047d02da0b4f0b4e06da06d90b4b0b490b470b450b3e0b3c06d606d406d30b340b33) (by decide +kernel) (by decide +kernel))
def z481 : Cubes := (q99xInput.drop 494)
theorem z481Ok : Cover pMiddleFour .small 18 z481 :=
  (q99xDone.slice (offset:=494) (m:=18) (by decide +kernel)).apply (z461Ok.routeTo (v:=(q99xLeft.drop 494)) (code:=0x052104ec04a804a70762051b0014075c001004a2051309030756000108fa08f9074f0494) (by decide +kernel) (by decide +kernel)) (z461Ok.routeTo (v:=(q99xRight.drop 494)) (code:=0x0765051e051d051c04ff04a6051a040205170516040103ff0510050e03fe03fd0750074d) (by decide +kernel) (by decide +kernel))
def z482 : Cubes := (q100xInput.drop 0)
theorem z482Ok : Cover pMiddleFour .small 290 z482 :=
  (q100xDone.slice (offset:=0) (m:=290) (by decide +kernel)).apply (z461Ok.routeTo (v:=(q100xLeft.drop 0)) (code:=0x03fb0b7c03fa03f803f5074807460b7b074303d703d503d403c903bf03bd0b7108e70399037803760b6907320b680b67034a03490b5c07230b590b57071d0b56033503330331031d031c03190318030f030d06e906e606e506e406e306e206e106e006df06de06dd06db02c202c108be08bc02a902a802a102a006b806b606b206b106b006af0b2a0b2908b508ad0b1c0b1b02810280025e025a025402520251024e0b8408a2089f089e0676089c06730671066e066d0aec0aea0adf0ade088308810221087e087c021d0219021804d604d50646086608650208064106400207020602010a780a770a760a750a73063c0a71063b0a6a0a5a0a5601470146084d01430142062901e701e6013f0a34013e084a013c013a062301e201de01d90844084108400a1f0a1e061f083f0a1c061b0a1506160a10083a08390a0d013509f309f20133083001310130012e012c012a012801cf0125012401cb01ca01c801c7011a011901c201b909d209cc081e081d09c905f805f7081205ed05ec0110010f010e010b010a01060102010000fd05dc09a505da05d609a205d4099e099d07f801a105c9019e00f300f200ef00ee07e805bb00e900e505b300d505a905a8096d07d5096c07d4096b0968059b096600bf00bd00bc00bb00b900b700b500b400ae0956095507b007af009600950094009307a9008e057804cf09430940007c007a00780077007500720794055d00710070006f05560931006a092b092a092705480543004b0045091504b6091200330773002d002c00260024076c00210527001f0766001d) (by decide +kernel) (by decide +kernel)) (z461Ok.routeTo (v:=(q100xRight.drop 0)) (code:=0x03fc0487074b03f903f6074907470486074403d803d6074203ca073d03be04850483039a073a0377048108dc034b0480072e072c047f072408d30b58071e033903360334071106fd06fc06f906f80310030e047c02d402d302d202d102d002cf02ce02cd047b047a047906cd06cc08bf08bd02aa06bb06ba06b904e4029402930292028f028e0478047708b6017c08ac017b069c069b08a5025b0255025308a3024f0249024804e204e10677089d04de04750473047204710aeb046f046e088408820880087f087d087b0b7e087804dd04dc046d01580157086408630862063f086108600467085d015504660a740465015104630a6b0850084e062d062c01450144062b01410628084c0626084b0625013d0624013b013901e3084901da0845084204610460045f045e045b083e0a1b083c04590458045704560136083204540453013401320609082f012f012d012b0129012701260607082e011f082d011b0605082c060101ba045204510450044f081c044e09c8081309b6044b080c05eb080b05e4080701070103080600fe05dd044a0449080007ff07fe07fb07fa07f9099105ca05c800f405c505bf07ea07e9044507e607e505b407df0442044100c905a605a500c407cf07cc043907c9059a00be07c707c607bd07b9058e095e07b7043404330432043107ac07aa05800950042f07a507a3057204290424007d093d0079079d079c0795041d04190791055a09330557078f078d04170416078b0784040f0783053b040e04b7040b0911040a076f076e076d04f30409076b0406076807670522) (by decide +kernel) (by decide +kernel))
def z483 : Cubes := (q103xInput.drop 463)
theorem z483Ok : Cover pMiddleFour .small 1 z483 :=
  (q103xDone.slice (offset:=463) (m:=1) (by decide +kernel)).apply (z461Ok.routeTo (v:=(q103xLeft.drop 463)) (code:=0x021b) (by decide +kernel) (by decide +kernel)) (z461Ok.routeTo (v:=(q103xRight.drop 463)) (code:=0x0247) (by decide +kernel) (by decide +kernel))
def z484 : Cubes := z462.append 153 z463
theorem z484Ok : Cover pMiddleFour .small 185 z484 :=
  z462Ok.append z463Ok
def z485 : Cubes := z464.append 6 z465
theorem z485Ok : Cover pMiddleFour .small 198 z485 :=
  z464Ok.append z465Ok
def z486 : Cubes := z466.append 192 z467
theorem z486Ok : Cover pMiddleFour .small 200 z486 :=
  z466Ok.append z467Ok
def z487 : Cubes := z468.append 87 z469
theorem z487Ok : Cover pMiddleFour .small 91 z487 :=
  z468Ok.append z469Ok
def z488 : Cubes := z470.append 14 z471
theorem z488Ok : Cover pMiddleFour .small 64 z488 :=
  z470Ok.append z471Ok
def z489 : Cubes := z472.append 22 z473
theorem z489Ok : Cover pMiddleFour .small 38 z489 :=
  z472Ok.append z473Ok
def z490 : Cubes := z474.append 3 z475
theorem z490Ok : Cover pMiddleFour .small 4 z490 :=
  z474Ok.append z475Ok
def z491 : Cubes := z476.append 112 z477
theorem z491Ok : Cover pMiddleFour .small 511 z491 :=
  z476Ok.append z477Ok
def z492 : Cubes := z478.append 42 z479
theorem z492Ok : Cover pMiddleFour .small 554 z492 :=
  z478Ok.append z479Ok
def z493 : Cubes := z480.append 104 z481
theorem z493Ok : Cover pMiddleFour .small 122 z493 :=
  z480Ok.append z481Ok
def z494 : Cubes := z482.append 290 z483
theorem z494Ok : Cover pMiddleFour .small 291 z494 :=
  z482Ok.append z483Ok
def z495 : Cubes := z484.append 185 z485
theorem z495Ok : Cover pMiddleFour .small 383 z495 :=
  z484Ok.append z485Ok
def z496 : Cubes := z486.append 200 z487
theorem z496Ok : Cover pMiddleFour .small 291 z496 :=
  z486Ok.append z487Ok
def z497 : Cubes := z488.append 64 z489
theorem z497Ok : Cover pMiddleFour .small 102 z497 :=
  z488Ok.append z489Ok
def z498 : Cubes := z490.append 4 z491
theorem z498Ok : Cover pMiddleFour .small 515 z498 :=
  z490Ok.append z491Ok
def z499 : Cubes := z492.append 554 z493
theorem z499Ok : Cover pMiddleFour .small 676 z499 :=
  z492Ok.append z493Ok
def z500 : Cubes := z495.append 383 z496
theorem z500Ok : Cover pMiddleFour .small 674 z500 :=
  z495Ok.append z496Ok
def z501 : Cubes := z497.append 102 z498
theorem z501Ok : Cover pMiddleFour .small 617 z501 :=
  z497Ok.append z498Ok
def z502 : Cubes := z499.append 676 z494
theorem z502Ok : Cover pMiddleFour .small 967 z502 :=
  z499Ok.append z494Ok
def z503 : Cubes := z500.append 674 z501
theorem z503Ok : Cover pMiddleFour .small 1291 z503 :=
  z500Ok.append z501Ok
def z504 : Cubes := z503.append 1291 z502
theorem z504Ok : Cover pMiddleFour .small 2258 z504 :=
  z503Ok.append z502Ok
def z505 : Cubes := (q31xInput.drop 32)
theorem z505Ok : Cover pMiddleFour .small 95 z505 :=
  (q31xDone.slice (a:=32) (m:=95) (by decide +kernel)).cover
def z506 : Cubes := (q49xInput.drop 8)
theorem z506Ok : Cover pMiddleFour .small 184 z506 :=
  (q49xDone.slice (a:=8) (m:=184) (by decide +kernel)).cover
def z507 : Cubes := (q50xInput.drop 0)
theorem z507Ok : Cover pMiddleFour .small 135 z507 :=
  (q50xDone.slice (a:=0) (m:=135) (by decide +kernel)).cover
def z508 : Cubes := (q63xInput.drop 4)
theorem z508Ok : Cover pMiddleFour .small 71 z508 :=
  (q63xDone.slice (a:=4) (m:=71) (by decide +kernel)).cover
def z509 : Cubes := (q68xInput.drop 50)
theorem z509Ok : Cover pMiddleFour .small 45 z509 :=
  (q68xDone.slice (a:=50) (m:=45) (by decide +kernel)).cover
def z510 : Cubes := (q70xInput.drop 190)
theorem z510Ok : Cover pMiddleFour .small 2 z510 :=
  (q70xDone.slice (a:=190) (m:=2) (by decide +kernel)).cover
def z511 : Cubes := (q71xInput.drop 0)
theorem z511Ok : Cover pMiddleFour .small 15 z511 :=
  (q71xDone.slice (a:=0) (m:=15) (by decide +kernel)).cover
def z512 : Cubes := (q72xInput.drop 54)
theorem z512Ok : Cover pMiddleFour .small 4 z512 :=
  (q72xDone.slice (a:=54) (m:=4) (by decide +kernel)).cover
def z513 : Cubes := (q83xInput.drop 399)
theorem z513Ok : Cover pMiddleFour .small 113 z513 :=
  (q83xDone.slice (offset:=399) (m:=113) (by decide +kernel)).apply (z504Ok.routeTo (v:=(q83xLeft.drop 399)) (code:=0x05870585058402e3025703690057057f057d07cf0053057307cd0571056d036100490046004203060561035f055e02d3003c003a055c055b055a0035025302520557055605550554055307c0054e054c054a0548002d07be05440543002a034d054203030301053f053d00230021002002c502c402c002be03430300030902b9001e0250053507b80533053205310013001107b5001002b307b4000e07b2052907b007af052807ae000b02fc07ad02ad02fa07a7024c024b0321051b051907a3024a02490248031e031d05170516051507a20514024707a0050f079e0315031202a3) (by decide +kernel) (by decide +kernel)) (z504Ok.routeTo (v:=(q83xRight.drop 399)) (code:=0x0588058602e502e407d4058207d3058007d107d000540574057207cc004f004d030700470043056305620560055f02d4003d003b0365057a005200510558056c056b056a05690568004e054f07bf004b054b0549004a0545002c003f003e034e0026030405410540053e0024002202c702c602cd02c102bf03440342030a02ba001f001b0536053407b70016001500140012053002b802b40537000f052b052a07b10334000d07b6000c0524052302ae02fb051f0521032b032a0005051a05180329000002f8051e0004000307a6000207a502ac0513031a0510051d02a9050c02a4) (by decide +kernel) (by decide +kernel))
def z514 : Cubes := (q84xInput.drop 0)
theorem z514Ok : Cover pMiddleFour .small 503 z514 :=
  (q84xDone.slice (offset:=0) (m:=503) (by decide +kernel)).apply (z504Ok.routeTo (v:=(q84xLeft.drop 0)) (code:=0x0245024100b8023f023a0238023402320230022e022a0228022602220504021f05030217021502130211020f020b0209020702050203020101ff01fd01fb01f901f701f5050201f201f001ee01ec01ea01e802a0050108c908c608c4079804f401dd079104ea04e804e604e401d304e204e104e001cd01cb01c904db01c401c201c001be01b904d804d704d504d404d201b201b004cf01a701a4029d078508bc00b504be08bb04bc08b90782078108b8077f077e01a1077c0779077807770775077308b308b10771076f076e076c076b076a04ab076907680767076507630761075f019e04a7019908ad08ac08aa019404a208a8075a0191018f018e018c018a075907580757075507530751074f049e0188074c049c01850183074a049a07480746017f017d017b017a049404930742017801760173048d0740073e073c073a07370735089a07330731072f072d072b0727047a016b016908980896047608940167016304750160015c02940293088c071a088b07170715088a070e070c0886070a070807060704070206f70458014f014d06ef06ed06ec0884045401450140087e087a06e1028f00b2013401330131028a02890875087406da06d906d606d506d406d20872043a06d006ce06cd06cc06cb06ca06c8087106c506c4042906c20427012f012e012c012a06c1042606bf0423012601240123012100ae06be06bd0870086f06bb06b9086d06b706b606b5011f06b3086c08d1011c086a0119011701150112011002dc02da06ac06a800ad06a506a306a1069e0865069c069a06980696069408640862086001080105069204000691068f03fe00ff00fd027f027e06870685068303f30681067f03ec0677067508520850067406720670066e084e066b084c00f80664084300f303e60841065d00ed00eb00e900e7083a03df0659065806570837083508340656065406530651064f064d064c064b03d1083206470646082f0645082e0643082c0641082a0829082808270825064003cb082400e303ca082100e0063f063e063d063c081f06390638081e00de03c500dc00db063500d800a806340633062e062c062b08190627062506230621061f061c00d1081506190617061600ce0615081303b700a1060e080e009d060c080c080b00cb060800c906060604060303af0601027105fd009c05fa080105f705f505f4026f05e707f605e4009400920091009005e105df039a05d605d505d407f205d105cf0396039505cd05cc00ba008505ca05c905c507ea07e905c007e605be05bd05bb07e505b905b7008105b505b405b207e1007b007a007800760074007305ae006f05ad05ac05aa05a805a6037605a505a305a205a10262026007dd00650062059905970595058e058c058b0589005a0058) (by decide +kernel) (by decide +kernel)) (z504Ok.routeTo (v:=(q84xRight.drop 0)) (code:=0x0246024302400242023b0239023502330231022f022b02290227022302210220021902180216021402120210020c020a0208020602040202020001fe01fc01fa01f801f601f401f301f101ef01ed01eb01e90509079a01e708c704f704f604f501de04ec04eb04e904e701d501d401d101d001cf01ce01cc01ca01c601c501c301c101bf01ba01b701b604d601b501b401b301b101a901a801a500b60786078301a204f3079604bd08ba08c3079508c2078008b70794077d077a079307920776077408b408b20772077004e3076d08af08ae04ac078d078c04df076607640762076001c7019b019a08be08bd08ab019501bb08a904a10192019001b8018d018b04d3078b078a075607540752075001ae01ad074d049d01ac0184078804ce0749074701a3017e017c0745074408a70743017901770174089c0741073f073d073b07380736089b073407320730072e072c0728047b016c016a089908970477089501680164016201610175089e089d088d04680719071807160714070f070d0887070b070907070705070306f804590150014e06f006ee088506eb014901460141087f087b06e200b406df013504490132087708760889088806db071306d70712071106d3087306d106fe06cf06fd06fc06fb06fa06c906c706c606f9045a06c3042801540153012d012b06f4045706c00424014b0125014a012200b306ea06e906e8088106bc06ba086e06b806e70880014406b406b2011e0143086b011a0118013f0113011102dd02e106ad06a9041506a606a406a2069f0866069d069b06990697069506930863086101090106085f01040103069003ff010000fe0414041306880686068408560682068000fc0678067608530851084f06730671066f066d066c084d00f90665066300f400f2065f065e03e500ec00ea00e808550839067e0838067d08540836067c067b067a067906520650064e066a084b084a0849064806690848084706680644082d0642082b0846084508440826066700f6066600f50823082200e106620661066008420820063a00f1063700df00dd00f000ef063600ee00d7065c0840062f062d00d3081a06280626062406220620061d00d2061b061a061800d000cf03b9081400a300a2060f080f03b5060d060b060a00cc060900ca0607060503b000c80602060005fe00a405fb05f905f805f6080005f005e805e605e50095009305e300c405e205e000c105d700bf00be0803080205d005ce05f305f205f100c507ee07f907ed07f805e907f705c107e705bf05dc05db05da05ba05b8008f05d905d805b305b1008d008c00c000770075008b0071007005d300bd05ab05a905a700bc00bb05a400b902e605a002d807de0066006307d805980596058f058d005f058a005b0059) (by decide +kernel) (by decide +kernel))
def z515 : Cubes := (q93xInput.drop 104)
theorem z515Ok : Cover pMiddleFour .small 259 z515 :=
  (q93xDone.slice (offset:=104) (m:=259) (by decide +kernel)).apply (z504Ok.routeTo (v:=(q93xLeft.drop 104)) (code:=0x024408cd023e023608ca021d021b020d04ff04fc01e501e30799079701e101df04f204f101d904ed04dc01bd078704cb04c104bf04b8077b08b504af04a90198049f08a508a308a1089f048b04890739048204730722047008920890088f071f046d015d015a071b046b0469071004620460045e06ff04510450044f044e013b013a01380136044800b0044604430440043d043b0436042c042a041a04180416086706a70411040d040b040904070405068e03fb085e085c085a03f9085803f8085703f103ef03ed065b027c083e083c083b03e103de03dc03d9083303d603d403d2083003cf00d600d5081c03bc00d4081808160629061e00a50811081003b20809080803ae0805080403ab00c707fe03a703a503a3009b05ef0097039c07f507f3026b0393008a008905cb008607ef039002e802e70269038c038a0388026707eb05c20084038205bc038007e2037d037a03780377006c006a006802d907df025e07da07d9025a07d6036d036c02d6036a03660056036407c807c60360004402d502d107c3030502d002ce035b003607c2035800340356003103540559035007c10550002f002b02cb034f0027034c034602c2053b034502fe034002bd02bb001c07bb033c033b0017033902b5033507b3052d052c0009032f000702b107ab07a902af0328032602ab03240322031f07a103190317031602a802a60313079d0310030d02a2) (by decide +kernel) (by decide +kernel)) (z504Ok.routeTo (v:=(q93xRight.drop 104)) (code:=0x08d008ce08cc023708cb021e021c020e050004fd01e601e404fa00b701e201e001dc01db08c001d804dd04da029e04cc04c204c004b904b504b304b004aa04a604a008a608a408a208a0048c048a0484048304740893047107210891046f088e046e015e015b01590291046a029004630461045f045b02f202f108790878013c06de01390137013000b1044706d800af043e043c0437042d042b0285041904170282041200ac040e040c040a040804060281068d03fa085d085b068b0859068a068903f203f003ee03e3027d083f083d065a03e2027a03dd027903d803d703d503d3083103d0081d03be03bd063003bb062a0817027500a700a608120614080a03b102730807080605ff03ac03aa07ff03a803a603a407fd07fc039f039d039b05d2026c039407f103920088008707f00391038f038e026a038d038b0389026805c3026407e803830263038107e30079037b0379006e006d006b0069006707e0025f07db059a025b0590005c07d502d7036b036707d2057507c907c700480045004102d207c40040035e02cf00380037035a035903570033003203550352035105520551054707bd02cc002900280302034702c3053c053a02ff0341033f02bc001d033d001807b9033a02fd0336024f052f052e024e000a0330000802b207ac07aa032c02f90327032500010323030b0512079f03180511030802a70314050d0311030e030c) (by decide +kernel) (by decide +kernel))
def z516 : Cubes := (q100xInput.drop 290)
theorem z516Ok : Cover pMiddleFour .small 222 z516 :=
  (q100xDone.slice (offset:=290) (m:=222) (by decide +kernel)).apply (z504Ok.routeTo (v:=(q100xLeft.drop 290)) (code:=0x04b404b104ad01a0019f019d019c04a4019701960193018901870186018201810180049604950491048f048e048704850480047e017201710170016f016e016d04780166016504720720071d071c046c04660464015801570156015501520151014c06f10455014801470142045206e606e5087d087c06e406e306e0044d044c044b044a06dd06dc04440441043f0438043404320430042e012901280127012006b1011d011b011601140869086802e002df06b006af02de06ae02db06ab06aa040f010d010c010b010a010701020101068c03f603f400fb00fa00f703e700e603e003da0655064900e500aa00a900e400e203c7063b03c303c100da00d90631081b03ba03b80612061000cd00a0009e03b303ad05fc00c603a203a105ec05ea009a00990098009600c300c2008e0399039705c707ec038703860385008300820080007f007e007d007c0072059f059e0375037307dc059b006403710370006100600591005e005d058303680055057c07ce057805760363056f056e0050004c0566056402e2055d003903530030002e002502ca02c902c807bc001a001907ba02b702b6052705260525052202b007a8000602aa0320031b02a5050b) (by decide +kernel) (by decide +kernel)) (z504Ok.routeTo (v:=(q100xRight.drop 290)) (code:=0x029a04b204ae08b004a8075e075d04a504a3075c075b074e049b074b04990498049702990298049204900297048804860481047f072a0729047d047c072607250479072407230296015f071e029502920467046507010700045d045c06f606f506f306f2045608830882045302f702f602f5013e013d02f402f302f0028e028d028c028b028802870445044202860439043504330431042f0425042204210420041f041e041d041c041b010f02ef010e02ee02ed02ec02eb02ea02e902840283041006a0040404030402040103fd03fc028003f703f503eb03ea03e903e803e4027b03db0278064a03ce00ab03cd03cc03c903c803c603c403c203c003bf06320277027602740613061103b6080d009f03b40272027003a9026e05ee05ed05eb07fb07fa03a0039e05de05dd07f4026d039805c805c60266026505c40384037f07e405b6037e05b005af037c0261025d025c0374059d059c03720259059407d705930592036f036e02580581057e0256057b057905770570036207cb07ca07c505670565035d0255035c0254054d0546034b034a034903480251033e0539053803380337033303320331032e032d024d0520051c07a4031c050e030f) (by decide +kernel) (by decide +kernel))
def z517 : Cubes := (q101xInput.drop 0)
theorem z517Ok : Cover pMiddleFour .small 31 z517 :=
  (q101xDone.slice (offset:=0) (m:=31) (by decide +kernel)).apply (z504Ok.routeTo (v:=(q101xLeft.drop 0)) (code:=0x08cf079c023c022c05070505021a04fe04fb04f808c101da04ee01d701d608bf01d201c801bc01af01ab01aa01a604c904c704c504c3078404ba04b608b6) (by decide +kernel) (by decide +kernel)) (z504Ok.routeTo (v:=(q101xRight.drop 0)) (code:=0x02a1050a023d022d05080506079b08c808c504f9029f04f004ef04e50790078f078e04de04d904d104d0078904cd04ca04c804c604c4029c04bb04b7029b) (by decide +kernel) (by decide +kernel))
def z518 : Cubes := (q103xInput.drop 464)
theorem z518Ok : Cover pMiddleFour .small 1 z518 :=
  (q103xDone.slice (offset:=464) (m:=1) (by decide +kernel)).apply (z504Ok.routeTo (v:=(q103xLeft.drop 464)) (code:=0x0224) (by decide +kernel) (by decide +kernel)) (z504Ok.routeTo (v:=(q103xRight.drop 464)) (code:=0x0225) (by decide +kernel) (by decide +kernel))
def z519 : Cubes := z505.append 95 z506
theorem z519Ok : Cover pMiddleFour .small 279 z519 :=
  z505Ok.append z506Ok
def z520 : Cubes := z507.append 135 z508
theorem z520Ok : Cover pMiddleFour .small 206 z520 :=
  z507Ok.append z508Ok
def z521 : Cubes := z509.append 45 z510
theorem z521Ok : Cover pMiddleFour .small 47 z521 :=
  z509Ok.append z510Ok
def z522 : Cubes := z511.append 15 z512
theorem z522Ok : Cover pMiddleFour .small 19 z522 :=
  z511Ok.append z512Ok
def z523 : Cubes := z513.append 113 z514
theorem z523Ok : Cover pMiddleFour .small 616 z523 :=
  z513Ok.append z514Ok
def z524 : Cubes := z515.append 259 z516
theorem z524Ok : Cover pMiddleFour .small 481 z524 :=
  z515Ok.append z516Ok
def z525 : Cubes := z517.append 31 z518
theorem z525Ok : Cover pMiddleFour .small 32 z525 :=
  z517Ok.append z518Ok
def z526 : Cubes := z519.append 279 z520
theorem z526Ok : Cover pMiddleFour .small 485 z526 :=
  z519Ok.append z520Ok
def z527 : Cubes := z521.append 47 z522
theorem z527Ok : Cover pMiddleFour .small 66 z527 :=
  z521Ok.append z522Ok
def z528 : Cubes := z523.append 616 z524
theorem z528Ok : Cover pMiddleFour .small 1097 z528 :=
  z523Ok.append z524Ok
def z529 : Cubes := z526.append 485 z527
theorem z529Ok : Cover pMiddleFour .small 551 z529 :=
  z526Ok.append z527Ok
def z530 : Cubes := z528.append 1097 z525
theorem z530Ok : Cover pMiddleFour .small 1129 z530 :=
  z528Ok.append z525Ok
def z531 : Cubes := z529.append 551 z530
theorem z531Ok : Cover pMiddleFour .small 1680 z531 :=
  z529Ok.append z530Ok
def z532 : Cubes := (q31xInput.drop 127)
theorem z532Ok : Cover pMiddleFour .small 49 z532 :=
  (q31xDone.slice (a:=127) (m:=49) (by decide +kernel)).cover
def z533 : Cubes := (q50xInput.drop 135)
theorem z533Ok : Cover pMiddleFour .small 57 z533 :=
  (q50xDone.slice (a:=135) (m:=57) (by decide +kernel)).cover
def z534 : Cubes := q51xInput
theorem z534Ok : Cover pMiddleFour .small 192 z534 :=
  q51xDone.cover
def z535 : Cubes := (q52xInput.drop 0)
theorem z535Ok : Cover pMiddleFour .small 8 z535 :=
  (q52xDone.slice (a:=0) (m:=8) (by decide +kernel)).cover
def z536 : Cubes := (q63xInput.drop 75)
theorem z536Ok : Cover pMiddleFour .small 46 z536 :=
  (q63xDone.slice (a:=75) (m:=46) (by decide +kernel)).cover
def z537 : Cubes := (q68xInput.drop 95)
theorem z537Ok : Cover pMiddleFour .small 33 z537 :=
  (q68xDone.slice (a:=95) (m:=33) (by decide +kernel)).cover
def z538 : Cubes := (q71xInput.drop 15)
theorem z538Ok : Cover pMiddleFour .small 8 z538 :=
  (q71xDone.slice (a:=15) (m:=8) (by decide +kernel)).cover
def z539 : Cubes := (q75xInput.drop 4)
theorem z539Ok : Cover pMiddleFour .small 2 z539 :=
  (q75xDone.slice (a:=4) (m:=2) (by decide +kernel)).cover
def z540 : Cubes := (q76xInput.drop 3)
theorem z540Ok : Cover pMiddleFour .small 1 z540 :=
  (q76xDone.slice (a:=3) (m:=1) (by decide +kernel)).cover
def z541 : Cubes := (q84xInput.drop 503)
theorem z541Ok : Cover pMiddleFour .small 9 z541 :=
  (q84xDone.slice (offset:=503) (m:=9) (by decide +kernel)).apply (z531Ok.routeTo (v:=(q84xLeft.drop 503)) (code:=0x04a104a001ea0001049b0236019e01e80593) (by decide +kernel) (by decide +kernel)) (z531Ok.routeTo (v:=(q84xRight.drop 503)) (code:=0x04a2059901eb00020597023f049501e90596) (by decide +kernel) (by decide +kernel))
def z542 : Cubes := (q85xInput.drop 0)
theorem z542Ok : Cover pMiddleFour .small 236 z542 :=
  (q85xDone.slice (offset:=0) (m:=236) (by decide +kernel)).apply (z531Ok.routeTo (v:=(q85xLeft.drop 0)) (code:=0x0591019a018f068d058f068c048a018a018904890487048601850180017f0178017401720170016e016d016a01680166016401620160015e058c0688014f0149013b013901320586058501e20582045e06800129012501220679011b01de057b0673067005760575066c066b06690572066601100665010c0106010406640662010200ff0661065f00fd00fa056f056d00f400f206540652065000ef00ec064d00e900e50568064b05630561056000e100de06440642064000da00d7063b00d100cf00c90551055003b900c3005d062d054a0623062100c100be00bc00b9005c00b800b6020f020e061001cf053f00a7005900a5060800a0009e009b05390538053505310095009101ca052d052b05290525033b05fd052000850082051e0080007e01c3051805150300051305eb05e900750073007001be050d01ba050505e005de05da0052006c01b504fd04fb04fa04f705d504f004ef05ce04eb05cb004900480046004400650043004002a4020c04e102a305c404df05bf04dd00380036003205b9002f05b505b204d5002a05ae021204cc01a901a8002604ca04c804c6002404c504c304c005a905a8001b022504bd01fa025d01f901f704b604b201f4001300110010025605a104af04ae000d04aa04a8059d059b) (by decide +kernel) (by decide +kernel)) (z531Ok.routeTo (v:=(q85xRight.drop 0)) (code:=0x048e019d01990590048b018c018b019801970188018701860196019301920179017501730171016f0191016b01690167016501630161015f047f058b0150014a013c013a013305870686015b068404790681012a01400123067a011c005e05840583057f057e067f067e067d066a057c06670128067c010d01260105067b06630121010006780660011a00fb0570056e03f400f306550653065100f000ed064e00ea00e600e2056505640562064a03da00df06450643064100db00d8063c00d200d000ca05520649054f00c4054e03d20557063f062200d600bf00d500ba039100ce00cd061306120611005b054000a8005a00a6060900a1009f009c054405430536053200960092005805340533052a033d033c052405fc009400830600008f008e05ef05190516007b051405ec05ea0076007400710510050e050b050605e105df05db006e006d050104fe04fc050a04f805d604f1050405cf05d905cc004a0051006b0045006a006404e404e3021504e205c805c504e005c005be00390037003304d7003005b605b305b1002b05af020705ad02910027027e04cb04c904c7002e002304d404c105b004bf001c04ce04cd020405a3025c01f804b704b3025800140012025704b105a204b005a0000e024b04a90244059c) (by decide +kernel) (by decide +kernel))
def z543 : Cubes := (q93xInput.drop 363)
theorem z543Ok : Cover pMiddleFour .small 149 z543 :=
  (q93xDone.slice (offset:=363) (m:=149) (by decide +kernel)).apply (z531Ok.routeTo (v:=(q93xLeft.drop 363)) (code:=0x05540553063003ba062e00c501d103b503b303b2054c062b03ae062a0629062803a0039e039c039a038f038d038b03890382061d00b700b500b000ae061906170615021102100377060c036a036900a900a301cb035f035b03560354034e06030097052c034001c405fe032505fb05f100860084051d051b05ee051702f902f7005605e601bc05e505e402e005e201b602d202d004f904f602c902c701af05d202c502c104ec02bf02bd02b100470061021601ad004105c6003f02a005c105bc020a04d905ba0290028e003105b704d605b4002c02260208020505ac027c027b002505aa04c20278026e001f001a05a605a401ff01fc01f504b40259000b059e01f2000901a200080249024704a5059a01ec0598023e049d023c059502380235049801e504910227048f) (by decide +kernel) (by decide +kernel)) (z531Ok.routeTo (v:=(q93xRight.drop 363)) (code:=0x063203bb063101d4062f03b701d203b603b4062c054d03b103af03ad03ac03ab03a1039f039d039b0390038e038c038a061e03810380037f00b100af061a06180616021c021b0541060d036b060b00aa00a401cc0360035c03570355034f0604034801c905ff01c5033e0326032405f2030e030d05f0051c030701c205ed02f80057050f01bd02e602e101b905e301b705d8050002ca01b104f505d401b005d302c604ee04ed02c002be05ca02b00062021701ae05c905c702a204de05c205bd02140293029204d8028f028d05b801aa028a028804cf00280206027f027d05ab027a04c4027901a7026f002004be05a705a50200025e01f604b50224000c059f01f3000a01a3024a04a702480242024101ed0000049f049e023d0239049a0223022c01e6022805920490) (by decide +kernel) (by decide +kernel))
def z544 : Cubes := (q94xInput.drop 0)
theorem z544Ok : Cover pMiddleFour .small 77 z544 :=
  (q94xDone.slice (offset:=0) (m:=77) (by decide +kernel)).apply (z531Ok.routeTo (v:=(q94xLeft.drop 0)) (code:=0x01940190068e018d018404840181017a016c015c0481015a015801560154046b014e014701450143014101380136013404650463044f0127011f011e0118011601120441043e043c043a0432042c04190418010f0414041200f800f600f5065d065b03f303f203f003ed03eb00e3064c00e0055e01d503d80648055c03d503d003ce063e03c403c200c706390637063503bd0633055603bc0555) (by decide +kernel) (by decide +kernel)) (z531Ok.routeTo (v:=(q94xRight.drop 0)) (code:=0x0195048d048c018e048501830182017b0482015d068f047a015901570155046c046a014801460144014204670137013501e304640450044c012001df01190117011301dd043f043d043b066f042d041a066804170415041300f900f703fb065e065c065a056c03f1065603ec00e401d8055f00dd01d603d903d7055d03d6055803cf00d403c503c300c803be0638063600c6063402210220021f) (by decide +kernel) (by decide +kernel))
def z545 : Cubes := (q101xInput.drop 31)
theorem z545Ok : Cover pMiddleFour .small 368 z545 :=
  (q101xDone.slice (offset:=31) (m:=368) (by decide +kernel)).apply (z531Ok.routeTo (v:=(q101xLeft.drop 31)) (code:=0x0488068b017e017c0176068a0480047d047b058a04770475047301520470046e0151014d014b013f013d0131068704620461045f0581058006830682045c045a045804560454012e012d0451012c012b044a0448044601240443011d011406770675067405780439043704360435043404330430042e0574042a042904270425042404220420041e0111041b010e010b0109010801070571040c040a04080406040401030101040003fe00fe00fc03fa03f903f703f5065903ef0569065703e903e703e500f100ee03e103e003de00eb00e800e70567056603d3064603d1055903cc03ca03c800dc00d903c100d300cc00cb03b803b00548062703aa062403a903a703a5054503a20398039600c200c000bd00bb062003860384038300b400b3037d00b20614037b037a020d03790378060f053d053b0374060e03720370036e036c00ad00ac036600ab036300a2009d05370607060606050359052f035803520350034c009a034a03490098034603440093009005280341052705260339052203370521033403320330032f032d032b0329032705fa05f80321031f05f7031c031a031805f60316008d008b0313008a03110089030f0087030b00810309007f007c030603040302030102fe02fc007a02fa02f502f402f205e702f002ee02ed02eb00790077007202e8050c02e402e205090507005502de05dc02db02d9050302d7006f005302d40069006702d105d702cf04ff02cc006604f302c802c305d10050004f004e02ba02b802b602b5004d004c004b04e802ae04e702ab006300600042005f02a7021802a5003e003d029e029c003c003a04dc0035003402960295020b021305bb028b002d04d3002902850283028102800209027602750273027100220021001e001d026904bb026704ba026402630018020300160015020101fe01fd01fb025b025a000f025402520250024f024d01f101f00007000600050004000301ef01ee049c023a0237023302320230022e04990496022b049401e70492) (by decide +kernel) (by decide +kernel)) (z531Ok.routeTo (v:=(q101xRight.drop 31)) (code:=0x058e01e40483017d0177058d0689047e047c015304780476047404720471046f046d0469014c0468013e04660589058806850460013001e1012f01e0045d045b04590457045504530452057d044e044d044b044904470445044404420115057a067604400579067204380577067101dc01db0431042f066e042b066d04280426057304230421041f041d041c04160411010a0410040f040e040d040b04090407040504030402040103ff03fd03fc01da01d903f803f6056b0658056a03ee03ea03e803e603e403e303e2064f03df03dd03dc03db022201d703d40647055b055a03cd03cb03c903c703c6063d03c0063a03bf01d3054b0549054706260625054603a803a603a403a3039903970395039403930392038803870385061f061c037e061b037c021e021d021a021901d005420376053e053c0375053a03730371036f036d060a03680367036503640362036101ce01cd035e035d035a0530052e03530351034d0602034b06010099034703450343034201c801c701c6033f033a052303380336033503330331051f032e032c032a0328032305f903220320031e031d031b0319031705f50315008c0314031205f4031005f30088030c051a030a0308007d01c10305030301c002ff02fd02fb01bf02f605e802f302f1051202ef051102ec02ea007802e901bb02e702e502e301b8050805dd02df02dd02dc02da02d8050202d6005402d502d3006801b401b301b202ce02cd02cb04f404f202c402c205d002bc05cd02bb02b902b704ea02b402b302b204e902af02ad02ac02aa04e604e502a902a802a601ac05c302a1029f029d029b003b029a02990298029704db04da029401ab028c02890287028604d20284028204d104d0027701a6027402720270026d026c026b026a04bc02680266026504b9001900170262026102020260025f04b801a501a404ad02550253025104ac024e04ab024c02460245024304a604a404a3024001a1023b01a0023405940231022f022d0497019f022a02290493) (by decide +kernel) (by decide +kernel))
def z546 : Cubes := (q103xInput.drop 465)
theorem z546Ok : Cover pMiddleFour .small 1 z546 :=
  (q103xDone.slice (offset:=465) (m:=1) (by decide +kernel)).apply (z531Ok.routeTo (v:=(q103xLeft.drop 465)) (code:=0x019b) (by decide +kernel) (by decide +kernel)) (z531Ok.routeTo (v:=(q103xRight.drop 465)) (code:=0x019c) (by decide +kernel) (by decide +kernel))
def z547 : Cubes := z532.append 49 z533
theorem z547Ok : Cover pMiddleFour .small 106 z547 :=
  z532Ok.append z533Ok
def z548 : Cubes := z534.append 192 z535
theorem z548Ok : Cover pMiddleFour .small 200 z548 :=
  z534Ok.append z535Ok
def z549 : Cubes := z536.append 46 z537
theorem z549Ok : Cover pMiddleFour .small 79 z549 :=
  z536Ok.append z537Ok
def z550 : Cubes := z538.append 8 z539
theorem z550Ok : Cover pMiddleFour .small 10 z550 :=
  z538Ok.append z539Ok
def z551 : Cubes := z540.append 1 z541
theorem z551Ok : Cover pMiddleFour .small 10 z551 :=
  z540Ok.append z541Ok
def z552 : Cubes := z542.append 236 z543
theorem z552Ok : Cover pMiddleFour .small 385 z552 :=
  z542Ok.append z543Ok
def z553 : Cubes := z544.append 77 z545
theorem z553Ok : Cover pMiddleFour .small 445 z553 :=
  z544Ok.append z545Ok
def z554 : Cubes := z547.append 106 z548
theorem z554Ok : Cover pMiddleFour .small 306 z554 :=
  z547Ok.append z548Ok
def z555 : Cubes := z549.append 79 z550
theorem z555Ok : Cover pMiddleFour .small 89 z555 :=
  z549Ok.append z550Ok
def z556 : Cubes := z551.append 10 z552
theorem z556Ok : Cover pMiddleFour .small 395 z556 :=
  z551Ok.append z552Ok
def z557 : Cubes := z553.append 445 z546
theorem z557Ok : Cover pMiddleFour .small 446 z557 :=
  z553Ok.append z546Ok
def z558 : Cubes := z554.append 306 z555
theorem z558Ok : Cover pMiddleFour .small 395 z558 :=
  z554Ok.append z555Ok
def z559 : Cubes := z556.append 395 z557
theorem z559Ok : Cover pMiddleFour .small 841 z559 :=
  z556Ok.append z557Ok
def z560 : Cubes := z558.append 395 z559
theorem z560Ok : Cover pMiddleFour .small 1236 z560 :=
  z558Ok.append z559Ok
def z561 : Cubes := (q31xInput.drop 176)
theorem z561Ok : Cover pMiddleFour .small 15 z561 :=
  (q31xDone.slice (a:=176) (m:=15) (by decide +kernel)).cover
def z562 : Cubes := (q52xInput.drop 8)
theorem z562Ok : Cover pMiddleFour .small 161 z562 :=
  (q52xDone.slice (a:=8) (m:=161) (by decide +kernel)).cover
def z563 : Cubes := (q63xInput.drop 121)
theorem z563Ok : Cover pMiddleFour .small 39 z563 :=
  (q63xDone.slice (a:=121) (m:=39) (by decide +kernel)).cover
def z564 : Cubes := (q68xInput.drop 128)
theorem z564Ok : Cover pMiddleFour .small 23 z564 :=
  (q68xDone.slice (a:=128) (m:=23) (by decide +kernel)).cover
def z565 : Cubes := (q71xInput.drop 23)
theorem z565Ok : Cover pMiddleFour .small 13 z565 :=
  (q71xDone.slice (a:=23) (m:=13) (by decide +kernel)).cover
def z566 : Cubes := (q75xInput.drop 6)
theorem z566Ok : Cover pMiddleFour .small 1 z566 :=
  (q75xDone.slice (a:=6) (m:=1) (by decide +kernel)).cover
def z567 : Cubes := (q85xInput.drop 236)
theorem z567Ok : Cover pMiddleFour .small 166 z567 :=
  (q85xDone.slice (offset:=236) (m:=166) (by decide +kernel)).apply (z560Ok.routeTo (v:=(q85xLeft.drop 236)) (code:=0x012b012901270120011e011c01170360035f035e035b0271026f026e010c035a026b026a0107010400f90266026500f500f2035504c900ed0350034e034904ba04b9025a04b704b504ad0348025700e800e600e1015c034500dd03430340033e033d049800d100cf00ca00c8046800b2015600b003290326032503240323032200a600a303190310009c009a030b04580308030703060304030200820080007e02f7007b00790180017f017e017d017b020c02ed006e00690429014d01ff006300620179005e005c005902e401f901f60050004e004c002e02da004a03f2004501e403dd014501e3003c02d003da002a0029003802c701d602c302c1002402bd00310140013e013d02b402b301be0019001600150398039701b702a9018102a802a3029f0170029a016b029800070003000200010192016201610000036f0287028602850366018e02830281) (by decide +kernel) (by decide +kernel)) (z560Ok.routeTo (v:=(q85xRight.drop 236)) (code:=0x012c012a012d0121011f011d01180361027e027401140113010e010d011b026c010a01090108011600fa00f800f700f600f30356035400ee0351034f035804cb04ca035704b804b60353035200f100f000e700e20256034600de03440250033f024e049900e000d000dc00c9018800b3047b00bf00be03310330032f032e032d00b400a40187032a009d009b030c030a0309021804570305030300830081007f031b00a2007a02f402f3043e043d017c043c0207006f006a042a02f2020a00720071017a005f005d005a01fb01fa04140051004f004d002f02db005b0047004603f003ef02d201ec004403ea02d7002d002c003f02c802c602c402c200250033003202bb01c803a002ba01c6001f001e001b001a03a202b503a10183018202af01ae02ab0171016d016c029901a0019f019e02940165016401630191028c0288028b03680367028a03630282) (by decide +kernel) (by decide +kernel))
def z568 : Cubes := (q94xInput.drop 77)
theorem z568Ok : Cover pMiddleFour .small 315 z568 :=
  (q94xDone.slice (offset:=77) (m:=315) (by decide +kernel)).apply (z560Ok.routeTo (v:=(q94xLeft.drop 77)) (code:=0x012e0128027f0125012301220119027c027a027804d202750115035c027204cf0111010b010000fc035904cc026304c704c504c3026204c004be00ec034b00eb00e9018b034a04bb025c025b04b304b204b004ae04ab04a904a700df04a60253015b00d90251034104a204a0049e049c024f04970496024c04930491048f048e048d048c048a048800d304860484048302410240023f023e023d023c023b00cd00cb00c700c600c400c200c0047a023904780237047604740472023502340233023200bc00ba046d0231046900b60467022b022900b101530327046504630461022602250224022300ae00ac03210222045a031a031803170313021e021d045900a0009e021a0151030e030d045504530451044f021702160215021402130212009700950093009102110447044504430441043f020d0439043702f1043404320430042e02060205006d0203006b014f02eb04270426042404220420041e0068041b01fd006001fc041701f704120410040e040d040b0409040704050403040103ff03fd03fb03f902de0057005601f201f103f3004b03f103ee03ec004303e903e803e603e403e203e001e6003d01e503de03db003b01e103d803d603d403d203d103ce0037003501dc03cb03ca03c801da03c701d802ca03c303c103c003bf01d203bc03ba03b703b502be03b2003403af03ae01ca017803ac03aa03a803a703a503a30176013b01bc039e039d039b0399017501b601b401b201360393039202a0038f000e000d000b01a8038d038b029d0389038703850173029c0382016f01a5016e037f01a10169019a037c037a0296037701660133019803750195037303710193028d036e0189018f036b03690160018c0284) (by decide +kernel) (by decide +kernel)) (z560Ok.routeTo (v:=(q94xRight.drop 77)) (code:=0x012f04d30280012601240362011a027d027b02790277027604d1035d027304d00112026d010100fd00f404cd026404c804c604c404c204c104bf0260034c025e00ea04bd015f04bc025d015e04b4025804b104af04ac04aa04a80255025404a500da03420252015a04a304a1049f049d049b024d033c0495049404920490024b024a0246048b04890244048704850242048204810480047f047e047d047c00ce00cc0336033500c500c300c10333023a03320238047704750473023604710470046f00bd00bb046e046c046a00b7032b022c022a02280154032804660464046202270460045f045e00af00ad00ab045d045b00a101860185031403120311021c021b009f00990152030f02190456045404520450044e044d044c044b044a04490098009600940092009004480446044404420440020e043a04380436043504330431042f042d042c0204042b006c015002ec042802ea042504230421041f041d041c041a0419014c041801f804130411040f01f5040c040a0408040604040402040003fe03fc03fa03f8005803f703f603f503f401f002d801ed03ed03eb01ea01e903e703e503e303e103df003e014702d303dc02d102cf01e003d703d503d301df03cf03cd003602ce03cc02cc03c901db01d902cb014303c403c201d401d303be03bd03bb03b803b603b403b303b103b002bc01cb01c903ad01c303a902b603a603a40184013c02ad01bb01b9039c039a01b8013901b501b3013701ad01ac03910390000f01aa000c01a9038e038c029e038a0388038601740384038301a701a601a4038001a2016a019b037d037b037903780167013402930376019603740372019403700190018a036d036c036a018d03650364) (by decide +kernel) (by decide +kernel))
def z569 : Cubes := (q101xInput.drop 399)
theorem z569Ok : Cover pMiddleFour .small 113 z569 :=
  (q101xDone.slice (offset:=399) (m:=113) (by decide +kernel)).apply (z560Ok.routeTo (v:=(q101xLeft.drop 399)) (code:=0x047900b900b800b5022e022d031f022100aa00a800a7031d031c0315030002fe021002fb008f008e008c008a008900880086008402f602f5043b02ef007700760075007302080201020002e802e6006700660064003002e3041502e102df0055005400530052004801ef02d901ee02d600420041004002d401e2002b003a003902cd03c603c501d701d5002801d100270026002300220021002001c702b903ab01c4001d001c017701bf02b001bd039f00180017001402a6001300120011001002a40396039401ab00090172038101a3019c000600050004016802920290028e0289) (by decide +kernel) (by decide +kernel)) (z560Ok.routeTo (v:=(q101xRight.drop 399)) (code:=0x0157046b0230022f032c01550320045c022000a9021f031e00a50316030102ff02fd02fc020f02fa008d008b02f902f800870085007d007c020b02f0007802ee0209007400700202014e02e902e702e501fe00650061014b041602e202e002dd01f402dc01f30049014a0149014801eb02d501e801e7014603d903d001de01dd014402c90142014102c503b902c001d002bf01cf01ce01cd01cc013f01c502b802b701c201c101c002b202b1013a02ae02ac01ba02aa02a702a501b101b001af013802a2039502a1000a0008029b0135019d037e01990297029501970291028f0132) (by decide +kernel) (by decide +kernel))
def z570 : Cubes := (q102xInput.drop 0)
theorem z570Ok : Cover pMiddleFour .small 24 z570 :=
  (q102xDone.slice (offset:=0) (m:=24) (by decide +kernel)).apply (z560Ok.routeTo (v:=(q102xLeft.drop 0)) (code:=0x013004ce02700105010202690268026700ef034d025900e500e304a4049a0249024800d800d7033700d500d400d20334) (by decide +kernel) (by decide +kernel)) (z560Ok.routeTo (v:=(q102xRight.drop 0)) (code:=0x01310110010f0106010300ff00fe00fb0261025f015d034700e400db0159033b033a02470339033800d6024502430158) (by decide +kernel) (by decide +kernel))
def z571 : Cubes := z561.append 15 z562
theorem z571Ok : Cover pMiddleFour .small 176 z571 :=
  z561Ok.append z562Ok
def z572 : Cubes := z563.append 39 z564
theorem z572Ok : Cover pMiddleFour .small 62 z572 :=
  z563Ok.append z564Ok
def z573 : Cubes := z565.append 13 z566
theorem z573Ok : Cover pMiddleFour .small 14 z573 :=
  z565Ok.append z566Ok
def z574 : Cubes := z567.append 166 z568
theorem z574Ok : Cover pMiddleFour .small 481 z574 :=
  z567Ok.append z568Ok
def z575 : Cubes := z569.append 113 z570
theorem z575Ok : Cover pMiddleFour .small 137 z575 :=
  z569Ok.append z570Ok
def z576 : Cubes := z571.append 176 z572
theorem z576Ok : Cover pMiddleFour .small 238 z576 :=
  z571Ok.append z572Ok
def z577 : Cubes := z573.append 14 z574
theorem z577Ok : Cover pMiddleFour .small 495 z577 :=
  z573Ok.append z574Ok
def z578 : Cubes := z576.append 238 z577
theorem z578Ok : Cover pMiddleFour .small 733 z578 :=
  z576Ok.append z577Ok
def z579 : Cubes := z578.append 733 z575
theorem z579Ok : Cover pMiddleFour .small 870 z579 :=
  z578Ok.append z575Ok
def z580 : Cubes := (q31xInput.drop 191)
theorem z580Ok : Cover pMiddleFour .small 1 z580 :=
  (q31xDone.slice (a:=191) (m:=1) (by decide +kernel)).cover
def z581 : Cubes := (q32xInput.drop 0)
theorem z581Ok : Cover pMiddleFour .small 1 z581 :=
  (q32xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z582 : Cubes := (q52xInput.drop 169)
theorem z582Ok : Cover pMiddleFour .small 23 z582 :=
  (q52xDone.slice (a:=169) (m:=23) (by decide +kernel)).cover
def z583 : Cubes := (q53xInput.drop 0)
theorem z583Ok : Cover pMiddleFour .small 56 z583 :=
  (q53xDone.slice (a:=0) (m:=56) (by decide +kernel)).cover
def z584 : Cubes := (q63xInput.drop 160)
theorem z584Ok : Cover pMiddleFour .small 24 z584 :=
  (q63xDone.slice (a:=160) (m:=24) (by decide +kernel)).cover
def z585 : Cubes := (q68xInput.drop 151)
theorem z585Ok : Cover pMiddleFour .small 17 z585 :=
  (q68xDone.slice (a:=151) (m:=17) (by decide +kernel)).cover
def z586 : Cubes := (q71xInput.drop 36)
theorem z586Ok : Cover pMiddleFour .small 9 z586 :=
  (q71xDone.slice (a:=36) (m:=9) (by decide +kernel)).cover
def z587 : Cubes := (q75xInput.drop 7)
theorem z587Ok : Cover pMiddleFour .small 1 z587 :=
  (q75xDone.slice (a:=7) (m:=1) (by decide +kernel)).cover
def z588 : Cubes := (q76xInput.drop 4)
theorem z588Ok : Cover pMiddleFour .small 1 z588 :=
  (q76xDone.slice (a:=4) (m:=1) (by decide +kernel)).cover
def z589 : Cubes := (q85xInput.drop 402)
theorem z589Ok : Cover pMiddleFour .small 110 z589 :=
  (q85xDone.slice (offset:=402) (m:=110) (by decide +kernel)).apply (z579Ok.routeTo (v:=(q85xLeft.drop 402)) (code:=0x0324002e0323002d022c022b00c5022a013f002800eb032203200225022302210220021e021c021a02180216002301350213001d00e6020503120204012f0203020203110201020001ff01fe01fd01fc0310030f030e01fb01fa01f90016001501f401f201f001ee01ec01ea030703050303030101e801e601e400f300f100be011e02f902f802f702f601d801d702f502f401d601d501d402f301d300e000bb01d101d002f002ee01cf02ea01cb01c902e901c501c301c102e801be00da00b700b600b50000010801b002e002df01af01ae01ad02de01ac01ab01aa) (by decide +kernel) (by decide +kernel)) (z579Ok.routeTo (v:=(q85xRight.drop 402)) (code:=0x032c0037032b0036023a0239002b02370236003200ed02280321022602240222031f021f021d021b02190217002402150214001e00e70318031702110210020f020e0316020d020c020b020a0209020803150314031302070206001c001b001a01f501f3030901ef01ed01eb030803060304030201e901e701e500f400f201e3030002ff01e002fe02fd01df01de02fc02fb01dd01dc01db02fa01da00e201d2011202f202f102ef02ed01cd01cc01ca01c801c601c401c201c001bf00db02e601b901b8000102e501b702e401b602e301b502e201b402e101b301b2) (by decide +kernel) (by decide +kernel))
def z590 : Cubes := (q86xInput.drop 0)
theorem z590Ok : Cover pMiddleFour .small 133 z590 :=
  (q86xDone.slice (offset:=0) (m:=133) (by decide +kernel)).apply (z579Ok.routeTo (v:=(q86xLeft.drop 0)) (code:=0x00ad00ac00a800a500a300a10098009102db02d902d802d7019e019d019c008e02d6019b008d008b008800870085008302d202cf02cd02cb018a02be02b902b802b602b502b402b302b20179035a03590178007102b002af02ad017502a902a702a5035702a202a0029e029c03550353035203500299034f006900670296029402920290028e028c028b034e02880063027402730272026f026e026d026c026b026a02690268005402660347026503460345026403440050004e03420341004c0263025f025d025c015d015c025a015b025502530251024f024d024b0046033e0246033c033a0244033803340040003e03330243003a023302320231032802300327022f022e022d0325) (by decide +kernel) (by decide +kernel)) (z579Ok.routeTo (v:=(q86xRight.drop 0)) (code:=0x00af00ae00a900a600a400a20099009e02dc01a1009d009c009b009a00970096009500940093008c009201a00086008402d302d002ce01930078035c02c702c602c502c402c302c202c10075035d01860074007302c002bf02bd02bc02aa02a802a602a402a302a1029f029d03560354029b0351029a0298006a00680297029502930291028f028d02ab028a02890287028502840283028202810280027f027e027d027c027b005f005e02790278034c034b02770276005a00590349016b005700560260025e015e025b0168016702570256025402520250024e024c0047033f0247033d033b0245033903350041003f01510332003b02410240023f023e023d0330023c023b032f032d) (by decide +kernel) (by decide +kernel))
def z591 : Cubes := (q94xInput.drop 392)
theorem z591Ok : Cover pMiddleFour .small 89 z591 :=
  (q94xDone.slice (offset:=392) (m:=89) (by decide +kernel)).apply (z579Ok.routeTo (v:=(q94xLeft.drop 392)) (code:=0x00aa00a7008f00890199036301940191018f007f035f018d018b0076018701840183018102b7035b017e017a0358017200d4006c006b00650064034d00580169034802710166004d026200ce0258015702480152003d003c014e014d014a0147003400c70143014100e9013b013a031d031b0137002103190130012d012b01f801f7030a0126001200f001e200e300bf011600df02eb01c701bd01bb00d8010c010b01b10109010301a8010101a501a401a2) (by decide +kernel) (by decide +kernel)) (z579Ok.routeTo (v:=(q94xRight.drop 392)) (code:=0x00ab03650090008a019a036401950192019003620360035e018c00770188018502ba018200d60180017f017b0174017300d5016f016e016d016c0286016a00d1027500d002700160004a00cf02590158004501530150014f003900fa014b0148003500c80234014200f5013c0227031e031c0138031a00c30131012e012c00c2030d030b012701220010012001e100c0011700ee02ec011002e701bc00d901ba000200b8010a010400fb01a701a600fe01a3) (by decide +kernel) (by decide +kernel))
def z592 : Cubes := (q102xInput.drop 24)
theorem z592Ok : Cover pMiddleFour .small 102 z592 :=
  (q102xDone.slice (offset:=24) (m:=102) (by decide +kernel)).apply (z579Ok.routeTo (v:=(q102xLeft.drop 24)) (code:=0x009f019f02d40198019602cc0080007e007d007b02ca02c9018902bb017c02b102ae006f006e0171017000610060005d005b016401620055005300510161015f034001590155004900480044004300420242014c01490331003802380033032a0145032901440031002f0140002a002900ec00ea022900270025000e00e801340020001f000d000c0019000b00e501f6030c0124000a0009000800e40011011f011d011c000600050004000300e1011400ef011101ce00de00dd00dc010600d701a90102010000ff00fd00fc) (by decide +kernel) (by decide +kernel)) (z579Ok.routeTo (v:=(q102xRight.drop 24)) (code:=0x00a002da02d502d1019700820081018e0361007c007a007902c80072017d01770176007002ac00d300d20062027a034a005c01650163026703430052004f004b0261015a0156024a024903370336015400f900f800cd00cc032e00cb0146023500ca00c900c603260030002c013e013d00f700f600c40139002601360022021201330132012a012901280018001700c101f101250123001400130007012100bd00bc01d9011b011a01190118000f0115011300ba00b9010f010e010d0107010502dd00b400b300b200b100b0) (by decide +kernel) (by decide +kernel))
def z593 : Cubes := (q103xInput.drop 466)
theorem z593Ok : Cover pMiddleFour .small 1 z593 :=
  (q103xDone.slice (offset:=466) (m:=1) (by decide +kernel)).apply (z579Ok.routeTo (v:=(q103xLeft.drop 466)) (code:=0x0066) (by decide +kernel) (by decide +kernel)) (z579Ok.routeTo (v:=(q103xRight.drop 466)) (code:=0x006d) (by decide +kernel) (by decide +kernel))
def z594 : Cubes := z580.append 1 z581
theorem z594Ok : Cover pMiddleFour .small 2 z594 :=
  z580Ok.append z581Ok
def z595 : Cubes := z582.append 23 z583
theorem z595Ok : Cover pMiddleFour .small 79 z595 :=
  z582Ok.append z583Ok
def z596 : Cubes := z584.append 24 z585
theorem z596Ok : Cover pMiddleFour .small 41 z596 :=
  z584Ok.append z585Ok
def z597 : Cubes := z586.append 9 z587
theorem z597Ok : Cover pMiddleFour .small 10 z597 :=
  z586Ok.append z587Ok
def z598 : Cubes := z588.append 1 z589
theorem z598Ok : Cover pMiddleFour .small 111 z598 :=
  z588Ok.append z589Ok
def z599 : Cubes := z590.append 133 z591
theorem z599Ok : Cover pMiddleFour .small 222 z599 :=
  z590Ok.append z591Ok
def z600 : Cubes := z592.append 102 z593
theorem z600Ok : Cover pMiddleFour .small 103 z600 :=
  z592Ok.append z593Ok
def z601 : Cubes := z594.append 2 z595
theorem z601Ok : Cover pMiddleFour .small 81 z601 :=
  z594Ok.append z595Ok
def z602 : Cubes := z596.append 41 z597
theorem z602Ok : Cover pMiddleFour .small 51 z602 :=
  z596Ok.append z597Ok
def z603 : Cubes := z598.append 111 z599
theorem z603Ok : Cover pMiddleFour .small 333 z603 :=
  z598Ok.append z599Ok
def z604 : Cubes := z601.append 81 z602
theorem z604Ok : Cover pMiddleFour .small 132 z604 :=
  z601Ok.append z602Ok
def z605 : Cubes := z603.append 333 z600
theorem z605Ok : Cover pMiddleFour .small 436 z605 :=
  z603Ok.append z600Ok
def z606 : Cubes := z604.append 132 z605
theorem z606Ok : Cover pMiddleFour .small 568 z606 :=
  z604Ok.append z605Ok
def z607 : Cubes := (q32xInput.drop 1)
theorem z607Ok : Cover pMiddleFour .small 1 z607 :=
  (q32xDone.slice (a:=1) (m:=1) (by decide +kernel)).cover
def z608 : Cubes := (q53xInput.drop 56)
theorem z608Ok : Cover pMiddleFour .small 39 z608 :=
  (q53xDone.slice (a:=56) (m:=39) (by decide +kernel)).cover
def z609 : Cubes := (q63xInput.drop 184)
theorem z609Ok : Cover pMiddleFour .small 8 z609 :=
  (q63xDone.slice (a:=184) (m:=8) (by decide +kernel)).cover
def z610 : Cubes := (q64xInput.drop 0)
theorem z610Ok : Cover pMiddleFour .small 9 z610 :=
  (q64xDone.slice (a:=0) (m:=9) (by decide +kernel)).cover
def z611 : Cubes := (q68xInput.drop 168)
theorem z611Ok : Cover pMiddleFour .small 5 z611 :=
  (q68xDone.slice (a:=168) (m:=5) (by decide +kernel)).cover
def z612 : Cubes := (q75xInput.drop 8)
theorem z612Ok : Cover pMiddleFour .small 1 z612 :=
  (q75xDone.slice (a:=8) (m:=1) (by decide +kernel)).cover
def z613 : Cubes := (q76xInput.drop 5)
theorem z613Ok : Cover pMiddleFour .small 1 z613 :=
  (q76xDone.slice (a:=5) (m:=1) (by decide +kernel)).cover
def z614 : Cubes := (q86xInput.drop 133)
theorem z614Ok : Cover pMiddleFour .small 64 z614 :=
  (q86xDone.slice (offset:=133) (m:=64) (by decide +kernel)).apply (z606Ok.routeTo (v:=(q86xLeft.drop 133)) (code:=0x004f004600450043003f003801ce0164003301cd015e01cb01c7022e022d01c601c5022a01bc002f0227022601b601b4002a013201b0021b021a021901ad002501130212010901a8021001a5001f001e01a4020602050203005c00ec001601ff00130011005b01980196000b00050075005901ef018f01dc0054018300510090) (by decide +kernel) (by decide +kernel)) (z606Ok.routeTo (v:=(q86xRight.drop 133)) (code:=0x0050004c004b0044004000390171003700360035016c02310230022f0031022c022b01c301c2003001c1015a01b701b5002b013301b30220021f021e01b20028012d021301240123021101a6002000240117020c020b020a01a10209001a02080019001801fc019901f7000c000600760195019001ee01860185018401810180) (by decide +kernel) (by decide +kernel))
def z615 : Cubes := (q94xInput.drop 481)
theorem z615Ok : Cover pMiddleFour .small 31 z615 :=
  (q94xDone.slice (offset:=481) (m:=31) (by decide +kernel)).apply (z606Ok.routeTo (v:=(q94xLeft.drop 481)) (code:=0x00b201e500b001e300ae00aa01e100a500a401de006d006b00a300a1009f01dd009c009a009801d9006a005200930091008f01d7000001d601d501d301d1) (by decide +kernel) (by decide +kernel)) (z606Ok.routeTo (v:=(q94xRight.drop 481)) (code:=0x01e701e600b101e400af00ab01e200a601e001df007a006c005500a200a0009e009d009b009901da00940053017f0092017e01d80083017d017c01d401d2) (by decide +kernel) (by decide +kernel))
def z616 : Cubes := (q95xInput.drop 0)
theorem z616Ok : Cover pMiddleFour .small 84 z616 :=
  (q95xDone.slice (offset:=0) (m:=84) (by decide +kernel)).apply (z606Ok.routeTo (v:=(q95xLeft.drop 0)) (code:=0x004a00490047017501740041003e003d003a017001660034003201600065008401bd01530150014e01460222013c002e002d002c01b1012e01ae012c0121011f0027011b0119002601ab0114011101aa021501070105020f0022010000fe002101a301a2001b020400f800f600f200f1000100e800e600e300e101fa000d01f50008007800d6019300d200c901f301f201f000030073007e00bb01eb00b901e900b50070018a00b3) (by decide +kernel) (by decide +kernel)) (z606Ok.routeTo (v:=(q95xRight.drop 0)) (code:=0x01770176004801d001cf0042017301720236006801670165016100670066022901be02280151014f01b80223013d013b013a02370061012f01af021d01220120011c0218011a0118006001150112005e0110010801060102010101a700ff00fd001d020d01a0019f00f900f700f302020015001000e700e400e201fb000e01f60009000400d700d400d300ca01f400c801f100c30081007f00bc01ec00ba01ea01e8007c018b0189) (by decide +kernel) (by decide +kernel))
def z617 : Cubes := (q102xInput.drop 126)
theorem z617Ok : Cover pMiddleFour .small 105 z617 :=
  (q102xDone.slice (offset:=126) (m:=105) (by decide +kernel)).apply (z606Ok.routeTo (v:=(q102xLeft.drop 126)) (code:=0x004d003b0235016d016a01680162023402330232015c01c8015b015901bf015601540152014c014a0064022401480147014401420140013e013901370136013401300221021c012901270125011d021702160116010f0214010c010a0103020e020700fc00fa00f400f0020100ed00ea0200001401fe01fd0079019b00e500df00dd01f901f800da000a00d80077019400d100cf00cd00cb00c600c400740072019100c200c100c000bf00bd00b7018d0071007d006f00ac00a80188006e009601db0069008d008b008900870085017a0178) (by decide +kernel) (by decide +kernel)) (z606Ok.routeTo (v:=(q102xRight.drop 126)) (code:=0x004e003c016f016e016b0169016301cc015f015d01ca01c901c401c001580157015501bb014d014b022501ba014901b9014501430141013f006301380062013501310029012b012a01280126011e002301ac005f01a9010e010d010b0104001c005d019e00fb00f5019d00ef00ee00eb001700e90012000f019c005a019a00e000de019700dc00db00d90007008200d5019200d000ce00cc00c700c500020080005800570056018e01ed00be00b800b600b4018c007b00ad00a900a70187009700950182008e008c008a00880086017b0179) (by decide +kernel) (by decide +kernel))
def z618 : Cubes := z607.append 1 z608
theorem z618Ok : Cover pMiddleFour .small 40 z618 :=
  z607Ok.append z608Ok
def z619 : Cubes := z609.append 8 z610
theorem z619Ok : Cover pMiddleFour .small 17 z619 :=
  z609Ok.append z610Ok
def z620 : Cubes := z611.append 5 z612
theorem z620Ok : Cover pMiddleFour .small 6 z620 :=
  z611Ok.append z612Ok
def z621 : Cubes := z613.append 1 z614
theorem z621Ok : Cover pMiddleFour .small 65 z621 :=
  z613Ok.append z614Ok
def z622 : Cubes := z615.append 31 z616
theorem z622Ok : Cover pMiddleFour .small 115 z622 :=
  z615Ok.append z616Ok
def z623 : Cubes := z618.append 40 z619
theorem z623Ok : Cover pMiddleFour .small 57 z623 :=
  z618Ok.append z619Ok
def z624 : Cubes := z620.append 6 z621
theorem z624Ok : Cover pMiddleFour .small 71 z624 :=
  z620Ok.append z621Ok
def z625 : Cubes := z622.append 115 z617
theorem z625Ok : Cover pMiddleFour .small 220 z625 :=
  z622Ok.append z617Ok
def z626 : Cubes := z623.append 57 z624
theorem z626Ok : Cover pMiddleFour .small 128 z626 :=
  z623Ok.append z624Ok
def z627 : Cubes := z626.append 128 z625
theorem z627Ok : Cover pMiddleFour .small 348 z627 :=
  z626Ok.append z625Ok
def z628 : Cubes := (q53xInput.drop 95)
theorem z628Ok : Cover pMiddleFour .small 18 z628 :=
  (q53xDone.slice (a:=95) (m:=18) (by decide +kernel)).cover
def z629 : Cubes := (q64xInput.drop 9)
theorem z629Ok : Cover pMiddleFour .small 11 z629 :=
  (q64xDone.slice (a:=9) (m:=11) (by decide +kernel)).cover
def z630 : Cubes := (q71xInput.drop 45)
theorem z630Ok : Cover pMiddleFour .small 3 z630 :=
  (q71xDone.slice (a:=45) (m:=3) (by decide +kernel)).cover
def z631 : Cubes := (q75xInput.drop 9)
theorem z631Ok : Cover pMiddleFour .small 1 z631 :=
  (q75xDone.slice (a:=9) (m:=1) (by decide +kernel)).cover
def z632 : Cubes := (q76xInput.drop 6)
theorem z632Ok : Cover pMiddleFour .small 1 z632 :=
  (q76xDone.slice (a:=6) (m:=1) (by decide +kernel)).cover
def z633 : Cubes := (q86xInput.drop 197)
theorem z633Ok : Cover pMiddleFour .small 49 z633 :=
  (q86xDone.slice (offset:=197) (m:=49) (by decide +kernel)).apply (z627Ok.routeTo (v:=(q86xLeft.drop 197)) (code:=0x015b002500240022002000ef00ee00e6015200740151015000730010014701430142013f013e013d013c013a000a013300cd00cb00ca005e00c700c6005a00c300590123002c004a004900b101150048000400a7010200a10029003e008200810080) (by decide +kernel) (by decide +kernel)) (z627Ok.routeTo (v:=(q86xRight.drop 197)) (code:=0x007f002700260023002100f200f1001701570079015600e800e700140013014c014b006b0149006a0148000c000b000900d700d600d50064006200d2006100cf006000c000bf00b4004e00b90120011f00050001000200a800a00084008300f400f3) (by decide +kernel) (by decide +kernel))
def z634 : Cubes := (q95xInput.drop 84)
theorem z634Ok : Cover pMiddleFour .small 82 z634 :=
  (q95xDone.slice (offset:=84) (m:=82) (by decide +kernel)).apply (z627Ok.routeTo (v:=(q95xLeft.drop 84)) (code:=0x001e001d001c001b007c007b001800e90158007700e501530071006f006e0015014d006d0011000e003f0032014400dd0140000d0065013801360063013200cc0130012e005c005b005700c200c100550129005400bb012600ba0122004d002d011d011b00b50119004b0000011700470114003d01120110010e003c00460109003a0108010601040039009f009d010000fe0092004400fb00880087008600f800f60085) (by decide +kernel) (by decide +kernel)) (z627Ok.routeTo (v:=(q95xRight.drop 84)) (code:=0x001f00f0007e007d003800ed007a0035015900780034015400720070014f0016014e00e2006c000f01460033014500de014100d900d801390137013500ce005f0131012f005d012d00580007012c0056012a012800bc0127005100500030002e00b8011c004c011a0118000600b3002b00b0000301130111010f010c010b010a003b0045010701050101002a009e009a00ff0028008f00fc00890041004000f900f700f5) (by decide +kernel) (by decide +kernel))
def z635 : Cubes := (q102xInput.drop 231)
theorem z635Ok : Cover pMiddleFour .small 43 z635 :=
  (q102xDone.slice (offset:=231) (m:=43) (by decide +kernel)).apply (z627Ok.routeTo (v:=(q102xLeft.drop 231)) (code:=0x00eb003700360019015500750012014a00df006900da0067013b00d300d0013400c800c4012b00bd012501240121011e00b6011600ae00ac00aa010d00a500a30103009b0098009600fd00930090008d008c008b00fa) (by decide +kernel) (by decide +kernel)) (z627Ok.routeTo (v:=(q102xRight.drop 231)) (code:=0x00ec015a00ea001a007600e400e300e100e000dc00db0068006600d400d1000800c900c5003100be00530052004f002f00b700b200af00ad00ab00a900a600a400a2009c00990097009500940091008e00430042008a) (by decide +kernel) (by decide +kernel))
def z636 : Cubes := z628.append 18 z629
theorem z636Ok : Cover pMiddleFour .small 29 z636 :=
  z628Ok.append z629Ok
def z637 : Cubes := z630.append 3 z631
theorem z637Ok : Cover pMiddleFour .small 4 z637 :=
  z630Ok.append z631Ok
def z638 : Cubes := z632.append 1 z633
theorem z638Ok : Cover pMiddleFour .small 50 z638 :=
  z632Ok.append z633Ok
def z639 : Cubes := z634.append 82 z635
theorem z639Ok : Cover pMiddleFour .small 125 z639 :=
  z634Ok.append z635Ok
def z640 : Cubes := z636.append 29 z637
theorem z640Ok : Cover pMiddleFour .small 33 z640 :=
  z636Ok.append z637Ok
def z641 : Cubes := z638.append 50 z639
theorem z641Ok : Cover pMiddleFour .small 175 z641 :=
  z638Ok.append z639Ok
def z642 : Cubes := z640.append 33 z641
theorem z642Ok : Cover pMiddleFour .small 208 z642 :=
  z640Ok.append z641Ok
def z643 : Cubes := (q53xInput.drop 113)
theorem z643Ok : Cover pMiddleFour .small 13 z643 :=
  (q53xDone.slice (a:=113) (m:=13) (by decide +kernel)).cover
def z644 : Cubes := (q64xInput.drop 20)
theorem z644Ok : Cover pMiddleFour .small 8 z644 :=
  (q64xDone.slice (a:=20) (m:=8) (by decide +kernel)).cover
def z645 : Cubes := (q71xInput.drop 48)
theorem z645Ok : Cover pMiddleFour .small 2 z645 :=
  (q71xDone.slice (a:=48) (m:=2) (by decide +kernel)).cover
def z646 : Cubes := (q76xInput.drop 7)
theorem z646Ok : Cover pMiddleFour .small 1 z646 :=
  (q76xDone.slice (a:=7) (m:=1) (by decide +kernel)).cover
def z647 : Cubes := (q86xInput.drop 246)
theorem z647Ok : Cover pMiddleFour .small 49 z647 :=
  (q86xDone.slice (offset:=246) (m:=49) (by decide +kernel)).apply (z642Ok.routeTo (v:=(q86xLeft.drop 246)) (code:=0x0011000e000d004f004e000800a0009f00cf00cd00cc009a0099009800010090008e008d008c00c600860084008300bf008100be007600b8007400b70073006e00b60015006600650029006400630062006100af0060005b00a9005a00a800a70059) (by decide +kernel) (by decide +kernel)) (z642Ok.routeTo (v:=(q86xRight.drop 246)) (code:=0x001f001e001d000c000b000900a400a300a200ce0003009d009c009b000200c90094009300c800c7008a0089008800c2008700c100bd007d007c00bc007b007700b9006d006c00b5002a006b006a0069006800b20067005e00ae005d00ad005c00ac) (by decide +kernel) (by decide +kernel))
def z648 : Cubes := (q95xInput.drop 166)
theorem z648Ok : Cover pMiddleFour .small 32 z648 :=
  (q95xDone.slice (offset:=166) (m:=32) (by decide +kernel)).apply (z642Ok.routeTo (v:=(q95xLeft.drop 166)) (code:=0x00040021004b001b00450091008f0042003d0019003b0017008500820035008000ba00780030006f002d002b00b300b00027002600aa00a50057005500530025) (by decide +kernel) (by decide +kernel)) (z642Ok.routeTo (v:=(q95xRight.drop 166)) (code:=0x0005009e00cb009500920044001a004300c3003c00c00018003a00370036003200bb00310075002f002e002c00b400b10028005f00ab00a60058005600540020) (by decide +kernel) (by decide +kernel))
def z649 : Cubes := (q102xInput.drop 274)
theorem z649Ok : Cover pMiddleFour .small 23 z649 :=
  (q102xDone.slice (offset:=274) (m:=23) (by decide +kernel)).apply (z642Ok.routeTo (v:=(q102xLeft.drop 274)) (code:=0x000f00520050001c0006004c004a004800460096008b0040003e000000380033007e007900710070002400230022) (by decide +kernel) (by decide +kernel)) (z642Ok.routeTo (v:=(q102xRight.drop 274)) (code:=0x0010000a005100a10007004d00ca00490047009700c50041003f00c400390034007f007a00720016001400130012) (by decide +kernel) (by decide +kernel))
def z650 : Cubes := z643.append 13 z644
theorem z650Ok : Cover pMiddleFour .small 21 z650 :=
  z643Ok.append z644Ok
def z651 : Cubes := z645.append 2 z646
theorem z651Ok : Cover pMiddleFour .small 3 z651 :=
  z645Ok.append z646Ok
def z652 : Cubes := z647.append 49 z648
theorem z652Ok : Cover pMiddleFour .small 81 z652 :=
  z647Ok.append z648Ok
def z653 : Cubes := z650.append 21 z651
theorem z653Ok : Cover pMiddleFour .small 24 z653 :=
  z650Ok.append z651Ok
def z654 : Cubes := z652.append 81 z649
theorem z654Ok : Cover pMiddleFour .small 104 z654 :=
  z652Ok.append z649Ok
def z655 : Cubes := z653.append 24 z654
theorem z655Ok : Cover pMiddleFour .small 128 z655 :=
  z653Ok.append z654Ok
def z656 : Cubes := (q53xInput.drop 126)
theorem z656Ok : Cover pMiddleFour .small 5 z656 :=
  (q53xDone.slice (a:=126) (m:=5) (by decide +kernel)).cover
def z657 : Cubes := (q64xInput.drop 28)
theorem z657Ok : Cover pMiddleFour .small 1 z657 :=
  (q64xDone.slice (a:=28) (m:=1) (by decide +kernel)).cover
def z658 : Cubes := (q71xInput.drop 50)
theorem z658Ok : Cover pMiddleFour .small 4 z658 :=
  (q71xDone.slice (a:=50) (m:=4) (by decide +kernel)).cover
def z659 : Cubes := (q86xInput.drop 295)
theorem z659Ok : Cover pMiddleFour .small 14 z659 :=
  (q86xDone.slice (offset:=295) (m:=14) (by decide +kernel)).apply (z655Ok.routeTo (v:=(q86xLeft.drop 295)) (code:=0x000c000500040003007b0000007500720060005f006f006d0051004d) (by decide +kernel) (by decide +kernel)) (z655Ok.routeTo (v:=(q86xRight.drop 295)) (code:=0x0016000600080007000200010064006300390013005e006e0052004e) (by decide +kernel) (by decide +kernel))
def z660 : Cubes := (q95xInput.drop 198)
theorem z660Ok : Cover pMiddleFour .small 25 z660 :=
  (q95xDone.slice (offset:=198) (m:=25) (by decide +kernel)).apply (z655Ok.routeTo (v:=(q95xLeft.drop 198)) (code:=0x000a007d0043006800170078003b00140035007300340033005b003000590057002d002a0055002700230021004a006b0069) (by decide +kernel) (by decide +kernel)) (z655Ok.routeTo (v:=(q95xRight.drop 198)) (code:=0x000b007e007c003f006600790077003a00360074005d00710032003100700058002e002b006c001100240022004b0049006a) (by decide +kernel) (by decide +kernel))
def z661 : Cubes := (q102xInput.drop 297)
theorem z661Ok : Cover pMiddleFour .small 25 z661 :=
  (q102xDone.slice (offset:=297) (m:=25) (by decide +kernel)).apply (z655Ok.routeTo (v:=(q102xLeft.drop 297)) (code:=0x0009007f00460044007a00400067003c006500380061005c002f002c0028005300260025001f001e004f001c001a0018004c) (by decide +kernel) (by decide +kernel)) (z655Ok.routeTo (v:=(q102xRight.drop 297)) (code:=0x001500480047004500420041003e003d0076006200370012005a0056002900540010000f00200050000e001d001b0019000d) (by decide +kernel) (by decide +kernel))
def z662 : Cubes := z656.append 5 z657
theorem z662Ok : Cover pMiddleFour .small 6 z662 :=
  z656Ok.append z657Ok
def z663 : Cubes := z658.append 4 z659
theorem z663Ok : Cover pMiddleFour .small 18 z663 :=
  z658Ok.append z659Ok
def z664 : Cubes := z660.append 25 z661
theorem z664Ok : Cover pMiddleFour .small 50 z664 :=
  z660Ok.append z661Ok
def z665 : Cubes := z662.append 6 z663
theorem z665Ok : Cover pMiddleFour .small 24 z665 :=
  z662Ok.append z663Ok
def z666 : Cubes := z665.append 24 z664
theorem z666Ok : Cover pMiddleFour .small 74 z666 :=
  z665Ok.append z664Ok
def z667 : Cubes := (q53xInput.drop 131)
theorem z667Ok : Cover pMiddleFour .small 2 z667 :=
  (q53xDone.slice (a:=131) (m:=2) (by decide +kernel)).cover
def z668 : Cubes := (q64xInput.drop 29)
theorem z668Ok : Cover pMiddleFour .small 4 z668 :=
  (q64xDone.slice (a:=29) (m:=4) (by decide +kernel)).cover
def z669 : Cubes := (q71xInput.drop 54)
theorem z669Ok : Cover pMiddleFour .small 3 z669 :=
  (q71xDone.slice (a:=54) (m:=3) (by decide +kernel)).cover
def z670 : Cubes := (q86xInput.drop 309)
theorem z670Ok : Cover pMiddleFour .small 7 z670 :=
  (q86xDone.slice (offset:=309) (m:=7) (by decide +kernel)).apply (z666Ok.routeTo (v:=(q86xLeft.drop 309)) (code:=0x0003002f00460016002d0043001e) (by decide +kernel) (by decide +kernel)) (z666Ok.routeTo (v:=(q86xRight.drop 309)) (code:=0x0007004800470001002e00130021) (by decide +kernel) (by decide +kernel))
def z671 : Cubes := (q95xInput.drop 223)
theorem z671Ok : Cover pMiddleFour .small 19 z671 :=
  (q95xDone.slice (offset:=223) (m:=19) (by decide +kernel)).apply (z666Ok.routeTo (v:=(q95xLeft.drop 223)) (code:=0x000900080049000600140044002b0012003f003e0024003c003a0039001c00360033000a0018) (by decide +kernel) (by decide +kernel)) (z666Ok.routeTo (v:=(q95xRight.drop 223)) (code:=0x001700040030000200150045004200410040002600250020003b001d00380037003400320019) (by decide +kernel) (by decide +kernel))
def z672 : Cubes := (q102xInput.drop 322)
theorem z672Ok : Cover pMiddleFour .small 11 z672 :=
  (q102xDone.slice (offset:=322) (m:=11) (by decide +kernel)).apply (z666Ok.routeTo (v:=(q102xLeft.drop 322)) (code:=0x0000002900110010000e003d000d000c000b0035001a) (by decide +kernel) (by decide +kernel)) (z666Ok.routeTo (v:=(q102xRight.drop 322)) (code:=0x002c002a00280027000f00230022001f001b00050031) (by decide +kernel) (by decide +kernel))
def z673 : Cubes := z667.append 2 z668
theorem z673Ok : Cover pMiddleFour .small 6 z673 :=
  z667Ok.append z668Ok
def z674 : Cubes := z669.append 3 z670
theorem z674Ok : Cover pMiddleFour .small 10 z674 :=
  z669Ok.append z670Ok
def z675 : Cubes := z671.append 19 z672
theorem z675Ok : Cover pMiddleFour .small 30 z675 :=
  z671Ok.append z672Ok
def z676 : Cubes := z673.append 6 z674
theorem z676Ok : Cover pMiddleFour .small 16 z676 :=
  z673Ok.append z674Ok
def z677 : Cubes := z676.append 16 z675
theorem z677Ok : Cover pMiddleFour .small 46 z677 :=
  z676Ok.append z675Ok
def z678 : Cubes := (q53xInput.drop 133)
theorem z678Ok : Cover pMiddleFour .small 1 z678 :=
  (q53xDone.slice (a:=133) (m:=1) (by decide +kernel)).cover
def z679 : Cubes := (q64xInput.drop 33)
theorem z679Ok : Cover pMiddleFour .small 1 z679 :=
  (q64xDone.slice (a:=33) (m:=1) (by decide +kernel)).cover
def z680 : Cubes := (q71xInput.drop 57)
theorem z680Ok : Cover pMiddleFour .small 3 z680 :=
  (q71xDone.slice (a:=57) (m:=3) (by decide +kernel)).cover
def z681 : Cubes := (q86xInput.drop 316)
theorem z681Ok : Cover pMiddleFour .small 5 z681 :=
  (q86xDone.slice (offset:=316) (m:=5) (by decide +kernel)).apply (z677Ok.routeTo (v:=(q86xLeft.drop 316)) (code:=0x0001000c001b00020010) (by decide +kernel) (by decide +kernel)) (z677Ok.routeTo (v:=(q86xRight.drop 316)) (code:=0x0008000f002d00240023) (by decide +kernel) (by decide +kernel))
def z682 : Cubes := (q95xInput.drop 242)
theorem z682Ok : Cover pMiddleFour .small 9 z682 :=
  (q95xDone.slice (offset:=242) (m:=9) (by decide +kernel)).apply (z677Ok.routeTo (v:=(q95xLeft.drop 242)) (code:=0x00060005000d000400290027001400130011) (by decide +kernel) (by decide +kernel)) (z677Ok.routeTo (v:=(q95xRight.drop 242)) (code:=0x0020001f000e001e002a0028001500250012) (by decide +kernel) (by decide +kernel))
def z683 : Cubes := (q102xInput.drop 333)
theorem z683Ok : Cover pMiddleFour .small 9 z683 :=
  (q102xDone.slice (offset:=333) (m:=9) (by decide +kernel)).apply (z677Ok.routeTo (v:=(q102xLeft.drop 333)) (code:=0x00070021000b0003002c002b001800260016) (by decide +kernel) (by decide +kernel)) (z677Ok.routeTo (v:=(q102xRight.drop 333)) (code:=0x00000022001d000a001c001a001900170009) (by decide +kernel) (by decide +kernel))
def z684 : Cubes := z678.append 1 z679
theorem z684Ok : Cover pMiddleFour .small 2 z684 :=
  z678Ok.append z679Ok
def z685 : Cubes := z680.append 3 z681
theorem z685Ok : Cover pMiddleFour .small 8 z685 :=
  z680Ok.append z681Ok
def z686 : Cubes := z682.append 9 z683
theorem z686Ok : Cover pMiddleFour .small 18 z686 :=
  z682Ok.append z683Ok
def z687 : Cubes := z684.append 2 z685
theorem z687Ok : Cover pMiddleFour .small 10 z687 :=
  z684Ok.append z685Ok
def z688 : Cubes := z687.append 10 z686
theorem z688Ok : Cover pMiddleFour .small 28 z688 :=
  z687Ok.append z686Ok
def z689 : Cubes := (q71xInput.drop 60)
theorem z689Ok : Cover pMiddleFour .small 2 z689 :=
  (q71xDone.slice (a:=60) (m:=2) (by decide +kernel)).cover
def z690 : Cubes := (q86xInput.drop 321)
theorem z690Ok : Cover pMiddleFour .small 6 z690 :=
  (q86xDone.slice (offset:=321) (m:=6) (by decide +kernel)).apply (z688Ok.routeTo (v:=(q86xLeft.drop 321)) (code:=0x000300120000000f00170007) (by decide +kernel) (by decide +kernel)) (z688Ok.routeTo (v:=(q86xRight.drop 321)) (code:=0x0004001a0002001100190018) (by decide +kernel) (by decide +kernel))
def z691 : Cubes := (q95xInput.drop 251)
theorem z691Ok : Cover pMiddleFour .small 3 z691 :=
  (q95xDone.slice (offset:=251) (m:=3) (by decide +kernel)).apply (z688Ok.routeTo (v:=(q95xLeft.drop 251)) (code:=0x0008000e0013) (by decide +kernel) (by decide +kernel)) (z688Ok.routeTo (v:=(q95xRight.drop 251)) (code:=0x001000160014) (by decide +kernel) (by decide +kernel))
def z692 : Cubes := (q102xInput.drop 342)
theorem z692Ok : Cover pMiddleFour .small 5 z692 :=
  (q102xDone.slice (offset:=342) (m:=5) (by decide +kernel)).apply (z688Ok.routeTo (v:=(q102xLeft.drop 342)) (code:=0x001b000d000b000a0005) (by decide +kernel) (by decide +kernel)) (z688Ok.routeTo (v:=(q102xRight.drop 342)) (code:=0x00090015000c00060001) (by decide +kernel) (by decide +kernel))
def z693 : Cubes := z689.append 2 z690
theorem z693Ok : Cover pMiddleFour .small 8 z693 :=
  z689Ok.append z690Ok
def z694 : Cubes := z691.append 3 z692
theorem z694Ok : Cover pMiddleFour .small 8 z694 :=
  z691Ok.append z692Ok
def z695 : Cubes := z693.append 8 z694
theorem z695Ok : Cover pMiddleFour .small 16 z695 :=
  z693Ok.append z694Ok
def z696 : Cubes := (q53xInput.drop 134)
theorem z696Ok : Cover pMiddleFour .small 1 z696 :=
  (q53xDone.slice (a:=134) (m:=1) (by decide +kernel)).cover
def z697 : Cubes := (q71xInput.drop 62)
theorem z697Ok : Cover pMiddleFour .small 1 z697 :=
  (q71xDone.slice (a:=62) (m:=1) (by decide +kernel)).cover
def z698 : Cubes := (q86xInput.drop 327)
theorem z698Ok : Cover pMiddleFour .small 5 z698 :=
  (q86xDone.slice (offset:=327) (m:=5) (by decide +kernel)).apply (z695Ok.routeTo (v:=(q86xLeft.drop 327)) (code:=0x000a0004000e000d000b) (by decide +kernel) (by decide +kernel)) (z695Ok.routeTo (v:=(q86xRight.drop 327)) (code:=0x0006000500090008000c) (by decide +kernel) (by decide +kernel))
def z699 : Cubes := (q95xInput.drop 254)
theorem z699Ok : Cover pMiddleFour .small 1 z699 :=
  (q95xDone.slice (offset:=254) (m:=1) (by decide +kernel)).apply (z695Ok.routeTo (v:=(q95xLeft.drop 254)) (code:=0x0002) (by decide +kernel) (by decide +kernel)) (z695Ok.routeTo (v:=(q95xRight.drop 254)) (code:=0x0003) (by decide +kernel) (by decide +kernel))
def z700 : Cubes := (q102xInput.drop 347)
theorem z700Ok : Cover pMiddleFour .small 2 z700 :=
  (q102xDone.slice (offset:=347) (m:=2) (by decide +kernel)).apply (z695Ok.routeTo (v:=(q102xLeft.drop 347)) (code:=0x00010000) (by decide +kernel) (by decide +kernel)) (z695Ok.routeTo (v:=(q102xRight.drop 347)) (code:=0x0007000f) (by decide +kernel) (by decide +kernel))
def z701 : Cubes := z696.append 1 z697
theorem z701Ok : Cover pMiddleFour .small 2 z701 :=
  z696Ok.append z697Ok
def z702 : Cubes := z698.append 5 z699
theorem z702Ok : Cover pMiddleFour .small 6 z702 :=
  z698Ok.append z699Ok
def z703 : Cubes := z701.append 2 z702
theorem z703Ok : Cover pMiddleFour .small 8 z703 :=
  z701Ok.append z702Ok
def z704 : Cubes := z703.append 8 z700
theorem z704Ok : Cover pMiddleFour .small 10 z704 :=
  z703Ok.append z700Ok
def z705 : Cubes := (q71xInput.drop 63)
theorem z705Ok : Cover pMiddleFour .small 1 z705 :=
  (q71xDone.slice (a:=63) (m:=1) (by decide +kernel)).cover
def z706 : Cubes := (q86xInput.drop 332)
theorem z706Ok : Cover pMiddleFour .small 4 z706 :=
  (q86xDone.slice (offset:=332) (m:=4) (by decide +kernel)).apply (z704Ok.routeTo (v:=(q86xLeft.drop 332)) (code:=0x0000000800040002) (by decide +kernel) (by decide +kernel)) (z704Ok.routeTo (v:=(q86xRight.drop 332)) (code:=0x0001000900070003) (by decide +kernel) (by decide +kernel))
def z707 : Cubes := (q102xInput.drop 349)
theorem z707Ok : Cover pMiddleFour .small 1 z707 :=
  (q102xDone.slice (offset:=349) (m:=1) (by decide +kernel)).apply (z704Ok.routeTo (v:=(q102xLeft.drop 349)) (code:=0x0005) (by decide +kernel) (by decide +kernel)) (z704Ok.routeTo (v:=(q102xRight.drop 349)) (code:=0x0006) (by decide +kernel) (by decide +kernel))
def z708 : Cubes := z705.append 1 z706
theorem z708Ok : Cover pMiddleFour .small 5 z708 :=
  z705Ok.append z706Ok
def z709 : Cubes := z708.append 5 z707
theorem z709Ok : Cover pMiddleFour .small 6 z709 :=
  z708Ok.append z707Ok
def z710 : Cubes := (q71xInput.drop 64)
theorem z710Ok : Cover pMiddleFour .small 1 z710 :=
  (q71xDone.slice (a:=64) (m:=1) (by decide +kernel)).cover
def z711 : Cubes := (q86xInput.drop 336)
theorem z711Ok : Cover pMiddleFour .small 3 z711 :=
  (q86xDone.slice (offset:=336) (m:=3) (by decide +kernel)).apply (z709Ok.routeTo (v:=(q86xLeft.drop 336)) (code:=0x000400050001) (by decide +kernel) (by decide +kernel)) (z709Ok.routeTo (v:=(q86xRight.drop 336)) (code:=0x000000030002) (by decide +kernel) (by decide +kernel))
def z712 : Cubes := z710.append 1 z711
theorem z712Ok : Cover pMiddleFour .small 4 z712 :=
  z710Ok.append z711Ok
def z713 : Cubes := (q86xInput.drop 339)
theorem z713Ok : Cover pMiddleFour .small 2 z713 :=
  (q86xDone.slice (offset:=339) (m:=2) (by decide +kernel)).apply (z712Ok.routeTo (v:=(q86xLeft.drop 339)) (code:=0x00030001) (by decide +kernel) (by decide +kernel)) (z712Ok.routeTo (v:=(q86xRight.drop 339)) (code:=0x00000002) (by decide +kernel) (by decide +kernel))
def z714 : Cubes := (q71xInput.drop 65)
theorem z714Ok : Cover pMiddleFour .small 1 z714 :=
  (q71xDone.slice (a:=65) (m:=1) (by decide +kernel)).cover
def z715 : Cubes := (q86xInput.drop 341)
theorem z715Ok : Cover pMiddleFour .small 1 z715 :=
  (q86xDone.slice (offset:=341) (m:=1) (by decide +kernel)).apply (z713Ok.routeTo (v:=(q86xLeft.drop 341)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z713Ok.routeTo (v:=(q86xRight.drop 341)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z716 : Cubes := z714.append 1 z715
theorem z716Ok : Cover pMiddleFour .small 2 z716 :=
  z714Ok.append z715Ok
def z717 : Cubes := (q86xInput.drop 342)
theorem z717Ok : Cover pMiddleFour .small 1 z717 :=
  (q86xDone.slice (offset:=342) (m:=1) (by decide +kernel)).apply (z716Ok.routeTo (v:=(q86xLeft.drop 342)) (code:=0x0001) (by decide +kernel) (by decide +kernel)) (z716Ok.routeTo (v:=(q86xRight.drop 342)) (code:=0x0000) (by decide +kernel) (by decide +kernel))
theorem complete : Certified pMiddleFour .small (start pMiddleFour .small) :=
  z717Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenFourSmall
