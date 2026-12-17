import FreeOrder.FullInfo.ZeroPost.B0001
import FreeOrder.FullInfo.ZeroPost.B0002
import FreeOrder.FullInfo.ZeroPost.B0003
import FreeOrder.FullInfo.ZeroPost.B0004
import FreeOrder.FullInfo.ZeroPost.B0005
import FreeOrder.FullInfo.ZeroPost.B0006
import FreeOrder.FullInfo.ZeroPost.B0007
import FreeOrder.FullInfo.ZeroPost.B0008
import FreeOrder.FullInfo.ZeroPost.B0009
import FreeOrder.FullInfo.ZeroPost.B0010
import FreeOrder.FullInfo.ZeroPost.B0011
import FreeOrder.FullInfo.ZeroPost.B0012
import FreeOrder.FullInfo.ZeroPost.B0013
import FreeOrder.FullInfo.ZeroPost.B0014
import FreeOrder.FullInfo.ZeroPost.B0015
import FreeOrder.FullInfo.ZeroPost.B0016
import FreeOrder.FullInfo.ZeroPost.B0017
import FreeOrder.FullInfo.ZeroPost.B0018
import FreeOrder.FullInfo.ZeroPost.B0019
import FreeOrder.FullInfo.ZeroPost.B0020
import FreeOrder.FullInfo.ZeroPost.B0021
import FreeOrder.FullInfo.ZeroPost.B0022
import FreeOrder.FullInfo.ZeroPost.B0023
import FreeOrder.FullInfo.ZeroPost.B0024
import FreeOrder.FullInfo.ZeroPost.B0025
import FreeOrder.FullInfo.ZeroPost.B0026
import FreeOrder.FullInfo.ZeroPost.B0027
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenZeroPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q9xInput.drop 0)
theorem z1Ok : Cover pMiddleZero .post 12 z1 :=
  (q9xDone.slice (a:=0) (m:=12) (by decide +kernel)).cover
def z2 : Cubes := (q9xInput.drop 12)
theorem z2Ok : Cover pMiddleZero .post 62 z2 :=
  (q9xDone.slice (a:=12) (m:=62) (by decide +kernel)).cover
def z3 : Cubes := (q21xInput.drop 0)
theorem z3Ok : Cover pMiddleZero .post 6 z3 :=
  (q21xDone.slice (offset:=0) (m:=6) (by decide +kernel)).apply (z1Ok.routeTo (v:=(q21xLeft.drop 0)) (code:=0x000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z1Ok.routeTo (v:=(q21xRight.drop 0)) (code:=0x000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z4 : Cubes := z2.append 62 z3
theorem z4Ok : Cover pMiddleZero .post 68 z4 :=
  z2Ok.append z3Ok
def z5 : Cubes := (q9xInput.drop 74)
theorem z5Ok : Cover pMiddleZero .post 66 z5 :=
  (q9xDone.slice (a:=74) (m:=66) (by decide +kernel)).cover
def z6 : Cubes := (q21xInput.drop 6)
theorem z6Ok : Cover pMiddleZero .post 31 z6 :=
  (q21xDone.slice (offset:=6) (m:=31) (by decide +kernel)).apply (z4Ok.routeTo (v:=(q21xLeft.drop 6)) (code:=0x003c003a0038003600340031002e002b00260024002300210041003f001e001c001b001900170015001300120010000e000c000900070004000200010000) (by decide +kernel) (by decide +kernel)) (z4Ok.routeTo (v:=(q21xRight.drop 6)) (code:=0x003d003b0039003700350032002f002c0033002500300022002d002a0029001d0027001a001800160014003e0011000f000d000a000800050003000b0006) (by decide +kernel) (by decide +kernel))
def z7 : Cubes := (q24xInput.drop 0)
theorem z7Ok : Cover pMiddleZero .post 1 z7 :=
  (q24xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z4Ok.routeTo (v:=(q24xLeft.drop 0)) (code:=0x0028) (by decide +kernel) (by decide +kernel)) (z4Ok.routeTo (v:=(q24xRight.drop 0)) (code:=0x0043) (by decide +kernel) (by decide +kernel))
def z8 : Cubes := (q26xInput.drop 0)
theorem z8Ok : Cover pMiddleZero .post 2 z8 :=
  (q26xDone.slice (offset:=0) (m:=2) (by decide +kernel)).apply (z4Ok.routeTo (v:=(q26xLeft.drop 0)) (code:=0x0020001f) (by decide +kernel) (by decide +kernel)) (z4Ok.routeTo (v:=(q26xRight.drop 0)) (code:=0x00420040) (by decide +kernel) (by decide +kernel))
def z9 : Cubes := z5.append 66 z6
theorem z9Ok : Cover pMiddleZero .post 97 z9 :=
  z5Ok.append z6Ok
def z10 : Cubes := z7.append 1 z8
theorem z10Ok : Cover pMiddleZero .post 3 z10 :=
  z7Ok.append z8Ok
def z11 : Cubes := z9.append 97 z10
theorem z11Ok : Cover pMiddleZero .post 100 z11 :=
  z9Ok.append z10Ok
def z12 : Cubes := (q9xInput.drop 140)
theorem z12Ok : Cover pMiddleZero .post 52 z12 :=
  (q9xDone.slice (a:=140) (m:=52) (by decide +kernel)).cover
def z13 : Cubes := (q10xInput.drop 0)
theorem z13Ok : Cover pMiddleZero .post 52 z13 :=
  (q10xDone.slice (a:=0) (m:=52) (by decide +kernel)).cover
def z14 : Cubes := (q21xInput.drop 37)
theorem z14Ok : Cover pMiddleZero .post 30 z14 :=
  (q21xDone.slice (offset:=37) (m:=30) (by decide +kernel)).apply (z11Ok.routeTo (v:=(q21xLeft.drop 37)) (code:=0x003f003b0039003800360035006000330031002f002a0026002400220021001f001d001b001700150012000f000e000c000a00070005000400020000) (by decide +kernel) (by decide +kernel)) (z11Ok.routeTo (v:=(q21xRight.drop 37)) (code:=0x0040003c003a00410037003e0034003d00320030002b00270029002300250020001e001c001a0016001300100018000d000b00080006000900030001) (by decide +kernel) (by decide +kernel))
def z15 : Cubes := (q24xInput.drop 1)
theorem z15Ok : Cover pMiddleZero .post 15 z15 :=
  (q24xDone.slice (offset:=1) (m:=15) (by decide +kernel)).apply (z11Ok.routeTo (v:=(q24xLeft.drop 1)) (code:=0x002c005b005900560055005300620050004f004d004b0049004700450019) (by decide +kernel) (by decide +kernel)) (z11Ok.routeTo (v:=(q24xRight.drop 1)) (code:=0x005d005c005a005800570054006300520051004e004c004a004800460044) (by decide +kernel) (by decide +kernel))
def z16 : Cubes := (q26xInput.drop 2)
theorem z16Ok : Cover pMiddleZero .post 5 z16 :=
  (q26xDone.slice (offset:=2) (m:=5) (by decide +kernel)).apply (z11Ok.routeTo (v:=(q26xLeft.drop 2)) (code:=0x002e002d002800140011) (by decide +kernel) (by decide +kernel)) (z11Ok.routeTo (v:=(q26xRight.drop 2)) (code:=0x005f005e006100430042) (by decide +kernel) (by decide +kernel))
def z17 : Cubes := z12.append 52 z13
theorem z17Ok : Cover pMiddleZero .post 104 z17 :=
  z12Ok.append z13Ok
def z18 : Cubes := z14.append 30 z15
theorem z18Ok : Cover pMiddleZero .post 45 z18 :=
  z14Ok.append z15Ok
def z19 : Cubes := z17.append 104 z18
theorem z19Ok : Cover pMiddleZero .post 149 z19 :=
  z17Ok.append z18Ok
def z20 : Cubes := z19.append 149 z16
theorem z20Ok : Cover pMiddleZero .post 154 z20 :=
  z19Ok.append z16Ok
def z21 : Cubes := (q1xInput.drop 0)
theorem z21Ok : Cover pMiddleZero .post 4 z21 :=
  (q1xDone.slice (a:=0) (m:=4) (by decide +kernel)).cover
def z22 : Cubes := (q10xInput.drop 52)
theorem z22Ok : Cover pMiddleZero .post 140 z22 :=
  (q10xDone.slice (a:=52) (m:=140) (by decide +kernel)).cover
def z23 : Cubes := (q11xInput.drop 0)
theorem z23Ok : Cover pMiddleZero .post 5 z23 :=
  (q11xDone.slice (a:=0) (m:=5) (by decide +kernel)).cover
def z24 : Cubes := (q18xInput.drop 0)
theorem z24Ok : Cover pMiddleZero .post 8 z24 :=
  (q18xDone.slice (a:=0) (m:=8) (by decide +kernel)).cover
def z25 : Cubes := (q21xInput.drop 67)
theorem z25Ok : Cover pMiddleZero .post 26 z25 :=
  (q21xDone.slice (offset:=67) (m:=26) (by decide +kernel)).apply (z20Ok.routeTo (v:=(q21xLeft.drop 67)) (code:=0x00640062005f0059005800560083004d004b00450043003c0030002900230022001800160014000d000c00080007000300020000) (by decide +kernel) (by decide +kernel)) (z20Ok.routeTo (v:=(q21xRight.drop 67)) (code:=0x006500630060005a00610057005e004e004c0046004400420031002a002b0028001900170015000e006a0010000f000400090001) (by decide +kernel) (by decide +kernel))
def z26 : Cubes := (q24xInput.drop 16)
theorem z26Ok : Cover pMiddleZero .post 9 z26 :=
  (q24xDone.slice (offset:=16) (m:=9) (by decide +kernel)).apply (z20Ok.routeTo (v:=(q24xLeft.drop 16)) (code:=0x0066005b0050003d003300320072000a0005) (by decide +kernel) (by decide +kernel)) (z20Ok.routeTo (v:=(q24xRight.drop 16)) (code:=0x00670085007e007a00770076002100680006) (by decide +kernel) (by decide +kernel))
def z27 : Cubes := (q26xInput.drop 7)
theorem z27Ok : Cover pMiddleZero .post 42 z27 :=
  (q26xDone.slice (offset:=7) (m:=42) (by decide +kernel)).apply (z20Ok.routeTo (v:=(q26xLeft.drop 7)) (code:=0x005c00550054005300520051004f004a00490048004700410040003f003e003b003a003900380037003600350034002f002e002d002c00270026002500240020001f001e001d001c001b001a001300120011000b) (by decide +kernel) (by decide +kernel)) (z20Ok.routeTo (v:=(q26xRight.drop 7)) (code:=0x005d0084008200810080007f007d007c009900980094007b0093009200970079007800910090008f008e008d008c008b008a00890075007400880087008600730096007100950070006f006e006d006c006b0069) (by decide +kernel) (by decide +kernel))
def z28 : Cubes := z21.append 4 z22
theorem z28Ok : Cover pMiddleZero .post 144 z28 :=
  z21Ok.append z22Ok
def z29 : Cubes := z23.append 5 z24
theorem z29Ok : Cover pMiddleZero .post 13 z29 :=
  z23Ok.append z24Ok
def z30 : Cubes := z25.append 26 z26
theorem z30Ok : Cover pMiddleZero .post 35 z30 :=
  z25Ok.append z26Ok
def z31 : Cubes := z28.append 144 z29
theorem z31Ok : Cover pMiddleZero .post 157 z31 :=
  z28Ok.append z29Ok
def z32 : Cubes := z30.append 35 z27
theorem z32Ok : Cover pMiddleZero .post 77 z32 :=
  z30Ok.append z27Ok
def z33 : Cubes := z31.append 157 z32
theorem z33Ok : Cover pMiddleZero .post 234 z33 :=
  z31Ok.append z32Ok
def z34 : Cubes := (q1xInput.drop 4)
theorem z34Ok : Cover pMiddleZero .post 45 z34 :=
  (q1xDone.slice (a:=4) (m:=45) (by decide +kernel)).cover
def z35 : Cubes := (q11xInput.drop 5)
theorem z35Ok : Cover pMiddleZero .post 187 z35 :=
  (q11xDone.slice (a:=5) (m:=187) (by decide +kernel)).cover
def z36 : Cubes := (q12xInput.drop 0)
theorem z36Ok : Cover pMiddleZero .post 32 z36 :=
  (q12xDone.slice (a:=0) (m:=32) (by decide +kernel)).cover
def z37 : Cubes := (q17xInput.drop 0)
theorem z37Ok : Cover pMiddleZero .post 9 z37 :=
  (q17xDone.slice (a:=0) (m:=9) (by decide +kernel)).cover
def z38 : Cubes := (q18xInput.drop 8)
theorem z38Ok : Cover pMiddleZero .post 14 z38 :=
  (q18xDone.slice (a:=8) (m:=14) (by decide +kernel)).cover
def z39 : Cubes := (q21xInput.drop 93)
theorem z39Ok : Cover pMiddleZero .post 56 z39 :=
  (q21xDone.slice (offset:=93) (m:=56) (by decide +kernel)).apply (z33Ok.routeTo (v:=(q21xLeft.drop 93)) (code:=0x0002009b00920090008e008b0089009900b3007d00e8007a007800e60076007400af006c00de006300dd00610060005c00d9005800d700560054004c00960095004a004300a900ce00410040003b00380036002e002300220020001a0000001800110010000e000c000a000800060004) (by decide +kernel) (by decide +kernel)) (z33Ok.routeTo (v:=(q21xRight.drop 93)) (code:=0x0003009c009400910093008c008a009a0084008300b00081007900e700770075006f006d00e2006400e1006b006a006600da006200d800570055004d00980097004b004400aa00d200490048004200390037002f002900270021001b0001001900150014000f000d000b000900070005) (by decide +kernel) (by decide +kernel))
def z40 : Cubes := (q24xInput.drop 25)
theorem z40Ok : Cover pMiddleZero .post 18 z40 :=
  (q24xDone.slice (offset:=25) (m:=18) (by decide +kernel)).apply (z33Ok.routeTo (v:=(q24xLeft.drop 25)) (code:=0x008d00b500b200b100ae00ac00ab005900ca00b900a500a400a300a0001d001c00160012) (by decide +kernel) (by decide +kernel)) (z33Ok.routeTo (v:=(q24xRight.drop 25)) (code:=0x008f0082007c007b006e0065005b005a00a7003a00a6002d002800a1009e009d00170013) (by decide +kernel) (by decide +kernel))
def z41 : Cubes := (q26xInput.drop 49)
theorem z41Ok : Cover pMiddleZero .post 43 z41 :=
  (q26xDone.slice (offset:=49) (m:=43) (by decide +kernel)).apply (z33Ok.routeTo (v:=(q26xLeft.drop 49)) (code:=0x0087008600850080007f007e0073007200710070006900680067005f005e005d0053005200510050004f004e004700460045003f003e003d003c003500340033003200310030002c002b002a002600250024001f001e) (by decide +kernel) (by decide +kernel)) (z33Ok.routeTo (v:=(q26xRight.drop 49)) (code:=0x008800bf00b600b400e900be00e500e400bd00e300e000df00ad00dc00db00bc00d600d500d400d300bb00ba00d100d000cf00cd00cc00cb00a800c900c800c700c600c500c400c300c200c100a200c000b800b7009f) (by decide +kernel) (by decide +kernel))
def z42 : Cubes := z34.append 45 z35
theorem z42Ok : Cover pMiddleZero .post 232 z42 :=
  z34Ok.append z35Ok
def z43 : Cubes := z36.append 32 z37
theorem z43Ok : Cover pMiddleZero .post 41 z43 :=
  z36Ok.append z37Ok
def z44 : Cubes := z38.append 14 z39
theorem z44Ok : Cover pMiddleZero .post 70 z44 :=
  z38Ok.append z39Ok
def z45 : Cubes := z40.append 18 z41
theorem z45Ok : Cover pMiddleZero .post 61 z45 :=
  z40Ok.append z41Ok
def z46 : Cubes := z42.append 232 z43
theorem z46Ok : Cover pMiddleZero .post 273 z46 :=
  z42Ok.append z43Ok
def z47 : Cubes := z44.append 70 z45
theorem z47Ok : Cover pMiddleZero .post 131 z47 :=
  z44Ok.append z45Ok
def z48 : Cubes := z46.append 273 z47
theorem z48Ok : Cover pMiddleZero .post 404 z48 :=
  z46Ok.append z47Ok
def z49 : Cubes := (q1xInput.drop 49)
theorem z49Ok : Cover pMiddleZero .post 67 z49 :=
  (q1xDone.slice (a:=49) (m:=67) (by decide +kernel)).cover
def z50 : Cubes := (q12xInput.drop 32)
theorem z50Ok : Cover pMiddleZero .post 160 z50 :=
  (q12xDone.slice (a:=32) (m:=160) (by decide +kernel)).cover
def z51 : Cubes := (q13xInput.drop 0)
theorem z51Ok : Cover pMiddleZero .post 125 z51 :=
  (q13xDone.slice (a:=0) (m:=125) (by decide +kernel)).cover
def z52 : Cubes := (q17xInput.drop 9)
theorem z52Ok : Cover pMiddleZero .post 2 z52 :=
  (q17xDone.slice (a:=9) (m:=2) (by decide +kernel)).cover
def z53 : Cubes := q20xInput
theorem z53Ok : Cover pMiddleZero .post 2 z53 :=
  q20xDone.cover
def z54 : Cubes := (q21xInput.drop 149)
theorem z54Ok : Cover pMiddleZero .post 117 z54 :=
  (q21xDone.slice (offset:=149) (m:=117) (by decide +kernel)).apply (z48Ok.routeTo (v:=(q21xLeft.drop 149)) (code:=0x0024001f001e011e011c0106010400fc00fb00fa00f900f800f700f4001600f200f0015300ee00ec00e60119001300dc00db00d900d8018e00d600d4001100d200d0016500ce014a00cc00ca018c018a00c8000e00bd00bc016300bb014300ba00b90186018500b8018400b6000c00b400b200af00ad00ab017e00a800a6000a009e009d009b009a009901780097009300920090015f008e008c008a017100820081007f007e016b0007007900770073006f006b00050062005f005d00570055004e004d004b004a004700450043004201120040011f0111003c003b00380035003200310000002f002d) (by decide +kernel) (by decide +kernel)) (z48Ok.routeTo (v:=(q21xRight.drop 149)) (code:=0x0025002200210020011d01070105010301020101010000ff00fe00fd001700f300f1015400ef00ed00e7011a00e500e400e300e100df019100de00dd001200d300d1016600cf014b00cd00cb018d018b00c9000f00c400c3016400c2014500c100c00189018800bf018700be000d00b500b300b000ae00ac017f00a900a7001000a500a400a200a100a0017b009f0094013000910160008f008d008b01720087008600840083016e0008007a007800740070007b000900680060005e00580061005200510050004f00480046004400040114004900530113003e003d003a00390034003700030030002e) (by decide +kernel) (by decide +kernel))
def z55 : Cubes := (q24xInput.drop 43)
theorem z55Ok : Cover pMiddleZero .post 40 z55 :=
  (q24xDone.slice (offset:=43) (m:=40) (by decide +kernel)).apply (z48Ok.routeTo (v:=(q24xLeft.drop 43)) (code:=0x0110010f010e010d010c010b010a01090108001c001a015500180014014f018f0149014701420140013c013a0181018001380137017c013301310179012e017401730088016f016c0116011500020001) (by decide +kernel) (by decide +kernel)) (z48Ok.routeTo (v:=(q24xRight.drop 43)) (code:=0x002c002b002a002900280027002600230156001d001b011b0019001501180190014c014801440141013e013b01830182000b0117017d01340132017a012f01760175012d0170016d0006012800360033) (by decide +kernel) (by decide +kernel))
def z56 : Cubes := (q26xInput.drop 92)
theorem z56Ok : Cover pMiddleZero .post 45 z56 :=
  (q26xDone.slice (offset:=92) (m:=45) (by decide +kernel)).apply (z48Ok.routeTo (v:=(q26xLeft.drop 92)) (code:=0x00f500eb00ea00e900e800e200e000da00d700d500c700c500b7013d00b100aa00a3009c00980095008900850080007d007c0076007500720071006e006d006c006a00690066006500640063005c005b005a00590054004c003f) (by decide +kernel) (by decide +kernel)) (z48Ok.routeTo (v:=(q26xRight.drop 92)) (code:=0x00f60152016801510150019301920167014e014d014600c6013f0162016101390136013501770096015e015d015c015b012c012b012a016a0169015a015901290127015800670157012601250124012301220121005601200041) (by decide +kernel) (by decide +kernel))
def z57 : Cubes := z49.append 67 z50
theorem z57Ok : Cover pMiddleZero .post 227 z57 :=
  z49Ok.append z50Ok
def z58 : Cubes := z51.append 125 z52
theorem z58Ok : Cover pMiddleZero .post 127 z58 :=
  z51Ok.append z52Ok
def z59 : Cubes := z53.append 2 z54
theorem z59Ok : Cover pMiddleZero .post 119 z59 :=
  z53Ok.append z54Ok
def z60 : Cubes := z55.append 40 z56
theorem z60Ok : Cover pMiddleZero .post 85 z60 :=
  z55Ok.append z56Ok
def z61 : Cubes := z57.append 227 z58
theorem z61Ok : Cover pMiddleZero .post 354 z61 :=
  z57Ok.append z58Ok
def z62 : Cubes := z59.append 119 z60
theorem z62Ok : Cover pMiddleZero .post 204 z62 :=
  z59Ok.append z60Ok
def z63 : Cubes := z61.append 354 z62
theorem z63Ok : Cover pMiddleZero .post 558 z63 :=
  z61Ok.append z62Ok
def z64 : Cubes := (q1xInput.drop 116)
theorem z64Ok : Cover pMiddleZero .post 76 z64 :=
  (q1xDone.slice (a:=116) (m:=76) (by decide +kernel)).cover
def z65 : Cubes := q2xInput
theorem z65Ok : Cover pMiddleZero .post 192 z65 :=
  q2xDone.cover
def z66 : Cubes := (q3xInput.drop 0)
theorem z66Ok : Cover pMiddleZero .post 38 z66 :=
  (q3xDone.slice (a:=0) (m:=38) (by decide +kernel)).cover
def z67 : Cubes := (q13xInput.drop 125)
theorem z67Ok : Cover pMiddleZero .post 67 z67 :=
  (q13xDone.slice (a:=125) (m:=67) (by decide +kernel)).cover
def z68 : Cubes := (q14xInput.drop 0)
theorem z68Ok : Cover pMiddleZero .post 191 z68 :=
  (q14xDone.slice (a:=0) (m:=191) (by decide +kernel)).cover
def z69 : Cubes := (q17xInput.drop 11)
theorem z69Ok : Cover pMiddleZero .post 1 z69 :=
  (q17xDone.slice (a:=11) (m:=1) (by decide +kernel)).cover
def z70 : Cubes := (q21xInput.drop 266)
theorem z70Ok : Cover pMiddleZero .post 129 z70 :=
  (q21xDone.slice (offset:=266) (m:=129) (by decide +kernel)).apply (z63Ok.routeTo (v:=(q21xLeft.drop 266)) (code:=0x01f60024015c0023015b015a0159015501530151014e014a001f01440143013d001d01390137022b012f001c01f301c301f2001a012a0226012901f101250017011f011b0117011601150110010d021f010001e900fc00f900f700f600f500140012021c00f101e30010000f01e000de00dc00db00d9000c021701dd0009021300c60211020f00c200c100bf00be00bc00bb017f000600b300b2020a00af00ad00a600a400a200a1009f009a009800960004008f008d00890087008600850083008202010002007d007b0079007800720070006e006c006b006a00690067006300620061005c005b005a00580168005700530051004e004b004a0049000000450043) (by decide +kernel) (by decide +kernel)) (z63Ok.routeTo (v:=(q21xRight.drop 266)) (code:=0x01f7002700260025015f015e015d015601540022014f014b0020014901480147001e013a0138022c0130002101f401d401f5001b012e0228012d0227012c00180120011c012401230019011401130220010101ea00fd010901070106010500160013021d00f401e6001100e401e100ec00ea00e900e8000d021801de000a021400c70212021000c300cd00cb00ca00c9000e00d7000700b800b7020c00b600b500a700a500ac00ab00aa009d009c009b00050090008e008a0094009300920091009e0203000300810080007f007e00730071006f006d0077007600750074006600650064005d0060005f005e016a01d9005600550054004d0164004c000100480044) (by decide +kernel) (by decide +kernel))
def z71 : Cubes := (q24xInput.drop 83)
theorem z71Ok : Cover pMiddleZero .post 69 z71 :=
  (q24xDone.slice (offset:=83) (m:=69) (by decide +kernel)).apply (z63Ok.routeTo (v:=(q24xLeft.drop 83)) (code:=0x00410200003e01ff003b01fe003801fd003501fc003201fb002f01fa002c01f901d601f801cb013c02290131022501bb01b601b1022201ab01a6022101080102021e00fa00f800f2021b00eb00e5021900dd00d4021600cc00c001dc01db020d020b020800ae017c017b0206020400a30202009500880170016d01da0163016601620050004f00460160) (by decide +kernel) (by decide +kernel)) (z63Ok.routeTo (v:=(q24xRight.drop 83)) (code:=0x00420040003f003d003c003a0039003700360034003300310030002e002d01d801d701d5022d013e022a01c401bd0224012101b20223011101a701a401a30103019c019b019a00f30193021a00e7018a01df000b01850215020e0008017e00b900b40209017d00a900a802070205017a0177017501720171016e00680169016700590165005200470161) (by decide +kernel) (by decide +kernel))
def z72 : Cubes := (q26xInput.drop 137)
theorem z72Ok : Cover pMiddleZero .post 81 z72 :=
  (q26xDone.slice (offset:=137) (m:=81) (by decide +kernel)).apply (z63Ok.routeTo (v:=(q26xLeft.drop 137)) (code:=0x002a0028015701520150014c014501d001ce01cc0141013f013b01c801c6013601340132012b01c0012801270126012201b801b501ef011e011d011a0118011201ad01aa01ed010f010e010c010a010401a001eb00ff00fe00fb019901e7019701e400f000ef00ee00ed00e6018f01e200e300e200e100df00d800d5018800d200d100d000ce00c8018200c500c400ba00b0017900990097008c008b016f007c007a) (by decide +kernel) (by decide +kernel)) (z63Ok.routeTo (v:=(q26xRight.drop 137)) (code:=0x002b0029015801d301d2014d014601d101cf01cd0142014001ca01c901c701c50135013301c201c101bf01be01bc01ba01b901b701f001b401b301b0011901af01ae01ac01ee01a901a801a5010b01a201a101ec019f019e019d001501e8019801e5019601950194019201910190018e018d018c018b00e000da00d6018900d30187018600cf018401830181018000bd00b100a001780176017401730084016c016b) (by decide +kernel) (by decide +kernel))
def z73 : Cubes := z64.append 76 z65
theorem z73Ok : Cover pMiddleZero .post 268 z73 :=
  z64Ok.append z65Ok
def z74 : Cubes := z66.append 38 z67
theorem z74Ok : Cover pMiddleZero .post 105 z74 :=
  z66Ok.append z67Ok
def z75 : Cubes := z68.append 191 z69
theorem z75Ok : Cover pMiddleZero .post 192 z75 :=
  z68Ok.append z69Ok
def z76 : Cubes := z70.append 129 z71
theorem z76Ok : Cover pMiddleZero .post 198 z76 :=
  z70Ok.append z71Ok
def z77 : Cubes := z73.append 268 z74
theorem z77Ok : Cover pMiddleZero .post 373 z77 :=
  z73Ok.append z74Ok
def z78 : Cubes := z75.append 192 z76
theorem z78Ok : Cover pMiddleZero .post 390 z78 :=
  z75Ok.append z76Ok
def z79 : Cubes := z77.append 373 z78
theorem z79Ok : Cover pMiddleZero .post 763 z79 :=
  z77Ok.append z78Ok
def z80 : Cubes := z79.append 763 z72
theorem z80Ok : Cover pMiddleZero .post 844 z80 :=
  z79Ok.append z72Ok
def z81 : Cubes := (q3xInput.drop 38)
theorem z81Ok : Cover pMiddleZero .post 154 z81 :=
  (q3xDone.slice (a:=38) (m:=154) (by decide +kernel)).cover
def z82 : Cubes := q4xInput
theorem z82Ok : Cover pMiddleZero .post 192 z82 :=
  q4xDone.cover
def z83 : Cubes := (q5xInput.drop 0)
theorem z83Ok : Cover pMiddleZero .post 128 z83 :=
  (q5xDone.slice (a:=0) (m:=128) (by decide +kernel)).cover
def z84 : Cubes := (q14xInput.drop 191)
theorem z84Ok : Cover pMiddleZero .post 1 z84 :=
  (q14xDone.slice (a:=191) (m:=1) (by decide +kernel)).cover
def z85 : Cubes := (q15xInput.drop 0)
theorem z85Ok : Cover pMiddleZero .post 32 z85 :=
  (q15xDone.slice (a:=0) (m:=32) (by decide +kernel)).cover
def z86 : Cubes := (q17xInput.drop 12)
theorem z86Ok : Cover pMiddleZero .post 1 z86 :=
  (q17xDone.slice (a:=12) (m:=1) (by decide +kernel)).cover
def z87 : Cubes := (q21xInput.drop 395)
theorem z87Ok : Cover pMiddleZero .post 117 z87 :=
  (q21xDone.slice (offset:=395) (m:=117) (by decide +kernel)).apply (z80Ok.routeTo (v:=(q21xLeft.drop 395)) (code:=0x006902d201c2006801c101bf006400630061005d01b10274027302ce01ac005c01ab01a9005a02ca005900550053005102c502c40050004f01970195004b004a004901910046004402ff004202fe01890187004101850183025702fd01800040003d024d0179003b024c017801770176003a017401720036003500340031002f0169016802430167016601650164002e01630162016101600241002b002a0156015501540153015201510150014f014e014b0028002601450144014301420141023a02390024013c002200210018001701350016001500140012000d000a000900080005000400020000) (by decide +kernel) (by decide +kernel)) (z80Ok.routeTo (v:=(q21xRight.drop 395)) (code:=0x006a02d501cb007101ca01c9006700660065005e01b2027802d002cf01b6006001b501b4005b02cb01a6005600540052026802c90058005701a0019f004e004d004c01930047004502c2004303000190018e0048018c018b0262030201820181017a02fc0251003c02fb017f0250017e003f017c017b003900380037003200300246017102450170016f016e016d0033016c016b0244016a0248002d002c015f015e015d015c015b015a015901580157014c00290027014a0149014801470146023d02b90025013e013d0023001d001c0136001b001a00190013000e00110010000f0007000600030001) (by decide +kernel) (by decide +kernel))
def z88 : Cubes := (q22xInput.drop 0)
theorem z88Ok : Cover pMiddleZero .post 120 z88 :=
  (q22xDone.slice (offset:=0) (m:=120) (by decide +kernel)).apply (z80Ok.routeTo (v:=(q22xLeft.drop 0)) (code:=0x0120011d011c034a011201110110010f010e010d010c010b01050103010000fe00fa00f8022e022d022b00f700f600f400ec00eb00ea00e900e800e7022500de00da00d800d600d40346021e02aa00d1021c021b021a021902180217021600c600c400c300c200c100c000bd00ba00b800b600b402e6033a02e500b2020602a1020302020201020001ff01fe029f00a700a500a400a300a200a1009d009b0099009702e1032e02e00095032d01ec009401ea01e901e8008c008b008a008900880087008400820080007e028c031f02da007c02d902d801d8007b01d701d50075007400730072006f006d006b027f02d3) (by decide +kernel) (by decide +kernel)) (z80Ok.routeTo (v:=(q22xRight.drop 0)) (code:=0x0121011e011f034b011a011901180117011601150114011301060104010100ff00fb00f9010a0109022c01080107011b00f200f100f000ef00ee00ed022a00df00db00d900d700d502af0226022400d20223022200e400e300e200e100e000cc00cb00ca00c900c800c700be00bb00b900b700b502e802a602e700b302110210020f020e020d020c00bf020b02b500ad00ac00ab00aa00a900a8009e009c009a009802e4033502e30096029701f600a001f501f401f3009200910090008f008e008d008500830081007f02de032602dd007d032502dc01e0008601df01de00790078007700760070006e006c028202d6) (by decide +kernel) (by decide +kernel))
def z89 : Cubes := (q24xInput.drop 152)
theorem z89Ok : Cover pMiddleZero .post 95 z89 :=
  (q24xDone.slice (offset:=152) (m:=95) (by decide +kernel)).apply (z80Ok.routeTo (v:=(q24xLeft.drop 152)) (code:=0x013002f9012e02f7012c02f5012a02f3012802f1012602ef012402ed012202eb02e90233023102b302b002ae034702a903440342034002a5033e02a2033b029d029c033802980336029603330331032f01ed01eb032b03290327032303220320028901d6031d031c031b031903170316031403120310027d030e0279030b03090308027603060272027002cd02cc026902670301025c025b02bf02be0252024e02bd02bc02bb02ba023e02b8023b023802b7023601380137001e013202b6) (by decide +kernel) (by decide +kernel)) (z80Ok.routeTo (v:=(q24xRight.drop 152)) (code:=0x013102fa012f02f8012d02f6012b02f4012902f2012702f0012502ee012302ec02ea0102023202b402b10349034800c503450343034100bc033f033d033c029e00a60339029a0337009f03340332033002930292032c032a03280324028e0321028a0288031e02850284031a03180281031503130311027e027a030d030c030a005f0307027503050271026d026c026a03030260025d018a025502540253003e02490247023f02420240014d023c0140013b013a01390020001f01330234) (by decide +kernel) (by decide +kernel))
def z90 : Cubes := (q26xInput.drop 218)
theorem z90Ok : Cover pMiddleZero .post 90 z90 :=
  (q26xDone.slice (offset:=218) (m:=90) (by decide +kernel)).apply (z80Ok.routeTo (v:=(q26xLeft.drop 218)) (code:=0x00fc022f00f3022900e5022700dc02ac00d30220021d00ce00cd02a70214021202a302090207020401fd00ae02a0029901fb01f901f7029501f101f001ee01e60291029001e401e301e1028d01dc01db01d901d202870286028301d001ce01cc028001c701c501c301c0027b030f01bc006201b901b701b301af01ad01aa026e030401a501a301a1026602c6019e019c019b01990198019602610192018f018d0188018601840256017d01750173013f0134000b) (by decide +kernel) (by decide +kernel)) (z80Ok.routeTo (v:=(q26xRight.drop 218)) (code:=0x00fd023000f502b200e6022800dd02ad022102ab021f00d000cf02a80215021302a4020a0208020500b100b000af029b01fc01fa01f802e201f2029401ef01e7009302df01e5028f01e202db01dd028b01da01d401d3007a02d701d101cf01cd02d401c801c601c4027c01be01bd02d101bb01ba01b8027701b001ae026f01a801a7026b01a401a202c802c70265019d0264019a02c302630194025f025e02c1025a02c002590258024f024b024a02370235000c) (by decide +kernel) (by decide +kernel))
def z91 : Cubes := z81.append 154 z82
theorem z91Ok : Cover pMiddleZero .post 346 z91 :=
  z81Ok.append z82Ok
def z92 : Cubes := z83.append 128 z84
theorem z92Ok : Cover pMiddleZero .post 129 z92 :=
  z83Ok.append z84Ok
def z93 : Cubes := z85.append 32 z86
theorem z93Ok : Cover pMiddleZero .post 33 z93 :=
  z85Ok.append z86Ok
def z94 : Cubes := z87.append 117 z88
theorem z94Ok : Cover pMiddleZero .post 237 z94 :=
  z87Ok.append z88Ok
def z95 : Cubes := z89.append 95 z90
theorem z95Ok : Cover pMiddleZero .post 185 z95 :=
  z89Ok.append z90Ok
def z96 : Cubes := z91.append 346 z92
theorem z96Ok : Cover pMiddleZero .post 475 z96 :=
  z91Ok.append z92Ok
def z97 : Cubes := z93.append 33 z94
theorem z97Ok : Cover pMiddleZero .post 270 z97 :=
  z93Ok.append z94Ok
def z98 : Cubes := z96.append 475 z97
theorem z98Ok : Cover pMiddleZero .post 745 z98 :=
  z96Ok.append z97Ok
def z99 : Cubes := z98.append 745 z95
theorem z99Ok : Cover pMiddleZero .post 930 z99 :=
  z98Ok.append z95Ok
def z100 : Cubes := (q5xInput.drop 128)
theorem z100Ok : Cover pMiddleZero .post 64 z100 :=
  (q5xDone.slice (a:=128) (m:=64) (by decide +kernel)).cover
def z101 : Cubes := q6xInput
theorem z101Ok : Cover pMiddleZero .post 192 z101 :=
  q6xDone.cover
def z102 : Cubes := (q7xInput.drop 0)
theorem z102Ok : Cover pMiddleZero .post 31 z102 :=
  (q7xDone.slice (a:=0) (m:=31) (by decide +kernel)).cover
def z103 : Cubes := (q15xInput.drop 32)
theorem z103Ok : Cover pMiddleZero .post 1 z103 :=
  (q15xDone.slice (a:=32) (m:=1) (by decide +kernel)).cover
def z104 : Cubes := (q16xInput.drop 0)
theorem z104Ok : Cover pMiddleZero .post 1 z104 :=
  (q16xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z105 : Cubes := (q17xInput.drop 13)
theorem z105Ok : Cover pMiddleZero .post 4 z105 :=
  (q17xDone.slice (a:=13) (m:=4) (by decide +kernel)).cover
def z106 : Cubes := (q22xInput.drop 120)
theorem z106Ok : Cover pMiddleZero .post 264 z106 :=
  (q22xDone.slice (offset:=120) (m:=264) (by decide +kernel)).apply (z99Ok.routeTo (v:=(q22xLeft.drop 120)) (code:=0x01ca01c601c301bb01ba01b901b501ab01a901a701a501a301a201a101a0019e019d019c019b019a0199019801970196019501940192018c018b018a018601720170016d016b01670165016401620160015f015e015d015c015b01580156015401fa015301f901490147014601440143013a013501320336013003a1012f0335012e02d703a0012d02d4012c012b01f0012a01ef02d20125012201200118011403320111039a01100331010f03990398010e039702c1010d032b00fe039100fd032a00fc0390032900fb038f038e02a602a502a3038c038b00f700f600ec032200eb038600ea032100e90385032000e80384038300e200da00d7031a00d6037c00d5031900d4037b031800d3037a0379027b0316027a0378037700ce00cc00c2031000c1037100bf030f00be0370030e00bd036f030d036e00b800af00ac030700ab036600a8030600a70266030500a6036500a5030400a4036402600363025f0362036100a100940092025b0091025a008f008e035c008d035b008c008b0359008a035803570087024e0081024d007f007e02fd007d02fc007c007a0351007903500246034f0245034e00760073006c006b034c006301e8006200610226005d0057005600550054005300520051005001e6004d004b00470045004400430042004101e00212003a003900380037003600350034002c002b002a00290028001f001e001800170016000f000700060004) (by decide +kernel) (by decide +kernel)) (z99Ok.routeTo (v:=(q22xRight.drop 120)) (code:=0x01cb01c701c401bf01be01bd01bc01ac01aa01a801a601a401b801b701b6019f01b401b301b201b101b001af01ae01ad01c201c101c00190018f018e018d01730171016e016c0168018401830181017f017e017d017c017b017a017901780177017601750174014e014d014c014b014a013b0136013302e2014202e0014002df013f02de02dd013e01f8013d013c015201510150014f012801270126011901150334011e039e011d0333011c039d039c011b02ca01ee011a032f010703940106032e01050393032d0104039202be01ed02bb02ba0395039f00f900f800ed032600f5038a00f4032500f30389032400f20388038700e600db00d8031d00e1038000e0031c00df037f031b00de037e037d0290028f028e0382038100d100d000c3031400cb037500c9031300c80374031200c703730311037200bb00b000ad030b00b7036a00b4030a00b30369030900b203680268030800b10367026c036d026b036c036b00a300950093025e009d03600090009a025d009903000098009702ff0096035e035d00890252008802510080008602fe008503540084008303530082035202540356025303550078007700710070034d0068023300670066034b0060005f005e0223005c005b005a005900580222004f004e004c0046004a0049004801e301e2021a0040003f020e003e003d003c003b00310030002f002e002d00230022001b001a00190011000e000d0005) (by decide +kernel) (by decide +kernel))
def z107 : Cubes := (q24xInput.drop 247)
theorem z107Ok : Cover pMiddleZero .post 116 z107 :=
  (q24xDone.slice (offset:=247) (m:=116) (by decide +kernel)).apply (z99Ok.routeTo (v:=(q24xLeft.drop 247)) (code:=0x0346034403420340033e033c033a01c8033802e80337016a01660157015502e402e302dc02da01f701f601f502cf02cd039b02c702c202bf02bd033002b7032c02b102ac02a902a803280327029f0323029a02950293028d028b028702860281027f031502790278027502740271026a026902670264035f035a0257024f024a024802fb02fa02f90242024102f80240023d023c023a023902f702f60235023402320231022e022c022b02f502f402f3021f021e02f202f1020f02f0034a02ed02ec02eb034902070206020502ea034802020201020001ff01fe01da0013001201fd01fc000802e9) (by decide +kernel) (by decide +kernel)) (z99Ok.routeTo (v:=(q24xRight.drop 247)) (code:=0x0347034503430341033f033d033b01c9033901c502e5016f0169015a015901480145013802db02d602d502d302d002ce02c902c802c402c302c002b902b802b302b202ae02ad02aa02a202a102a000ef029b0297029600e4028c00dc00d902830282037600cf00cd00c500c4027200ba00b900ae0265025c025902580250024c024902440243007500740072006f006e006d023f023e023b02370236006a0069006500640230022f022d02240227022502210220021b0219021002130211020b00330032020801df002700260204020301de001d001c01dd01dc01db001500140010000c000b01fb) (by decide +kernel) (by decide +kernel))
def z108 : Cubes := (q26xInput.drop 308)
theorem z108Ok : Cover pMiddleZero .post 85 z108 :=
  (q26xDone.slice (offset:=308) (m:=85) (by decide +kernel)).apply (z99Ok.routeTo (v:=(q26xLeft.drop 308)) (code:=0x01d801d601d401d201d001ce01cc02e702e6018801850180016101410137013102d801f201f102d10123011f02cb0116011202c501ec0396010a010802b50103010100ff02af00fa01eb038d029d00f100ee029800e7031e029100e3028900dd028400d20317027c00ca00c600c000bc030c026d00b500a9030302610301009f009e009b0255007b01ea01e9022801e7021c01e4021701e10214020c02ee020900240020000900020000) (by decide +kernel) (by decide +kernel)) (z99Ok.routeTo (v:=(q26xRight.drop 308)) (code:=0x01d901d701d501d301d101cf01cd01930191018901870182016302e10139013402d901f401f301290124012102cc0117011302c602bc010c010b010902b602b40102010002b002ab02a702a4029e029c00f002990294031f029200e5028a028802850280027e027d0277027602730270026f026e00b600aa02630262030200a200a0009c0256024b02470238022a0229021d01e5021802160215020d02ef020a00250021000a00030001) (by decide +kernel) (by decide +kernel))
def z109 : Cubes := z100.append 64 z101
theorem z109Ok : Cover pMiddleZero .post 256 z109 :=
  z100Ok.append z101Ok
def z110 : Cubes := z102.append 31 z103
theorem z110Ok : Cover pMiddleZero .post 32 z110 :=
  z102Ok.append z103Ok
def z111 : Cubes := z104.append 1 z105
theorem z111Ok : Cover pMiddleZero .post 5 z111 :=
  z104Ok.append z105Ok
def z112 : Cubes := z106.append 264 z107
theorem z112Ok : Cover pMiddleZero .post 380 z112 :=
  z106Ok.append z107Ok
def z113 : Cubes := z109.append 256 z110
theorem z113Ok : Cover pMiddleZero .post 288 z113 :=
  z109Ok.append z110Ok
def z114 : Cubes := z111.append 5 z112
theorem z114Ok : Cover pMiddleZero .post 385 z114 :=
  z111Ok.append z112Ok
def z115 : Cubes := z113.append 288 z114
theorem z115Ok : Cover pMiddleZero .post 673 z115 :=
  z113Ok.append z114Ok
def z116 : Cubes := z115.append 673 z108
theorem z116Ok : Cover pMiddleZero .post 758 z116 :=
  z115Ok.append z108Ok
def z117 : Cubes := (q7xInput.drop 31)
theorem z117Ok : Cover pMiddleZero .post 133 z117 :=
  (q7xDone.slice (a:=31) (m:=133) (by decide +kernel)).cover
def z118 : Cubes := (q16xInput.drop 1)
theorem z118Ok : Cover pMiddleZero .post 5 z118 :=
  (q16xDone.slice (a:=1) (m:=5) (by decide +kernel)).cover
def z119 : Cubes := (q17xInput.drop 17)
theorem z119Ok : Cover pMiddleZero .post 3 z119 :=
  (q17xDone.slice (a:=17) (m:=3) (by decide +kernel)).cover
def z120 : Cubes := (q22xInput.drop 384)
theorem z120Ok : Cover pMiddleZero .post 128 z120 :=
  (q22xDone.slice (offset:=384) (m:=128) (by decide +kernel)).apply (z116Ok.routeTo (v:=(q22xLeft.drop 384)) (code:=0x020d0090020c008f020b008d0295008c02090294008b02e9008501f4008402e70082028f01f202e6028e008102e5028b02e402e3007b01de007a02de00780288007702dd0287007602dc006e02d5006a006902d40280006802d302d2027d02d102d001c202cd005e005d01be0278005c02cc02cb01b1005601b00272005402c502c401a502c302c20052026c019d004f02bf02be018f018e02ba018002b902b801790178017402640047004402b20260015c02b10040025a003d0259003c0258003602500035024f003402af00310030002f002c02aa02a9002900280024002300220020001a00160015001400110010000c000b000a00060005000400020000) (by decide +kernel) (by decide +kernel)) (z116Ok.routeTo (v:=(q22xRight.drop 384)) (code:=0x00970096021100940210009302ec0092020e02eb009102ea008a01f9008901f80087029101f601f50290008602e801fc01fb01fa008001e1007f02e1007d028a01df02e00289007c02df007502d90071007002d80282006f02d702d6028402db02da02e201c00064006301bf027a006202cf02ce02c8005a01b20274005502c702c601b302ca02c90053026e019e005002c102c00269019002bb019102bd02bc017a02b602b40265004900450262016b016a02b30157025d0156025c0041025b003702520039025100380153014d00330032002e02ab02ad002b002a0027002600250021012800190018001700130012000f000e000d00090008000700030001) (by decide +kernel) (by decide +kernel))
def z121 : Cubes := (q23xInput.drop 0)
theorem z121Ok : Cover pMiddleZero .post 50 z121 :=
  (q23xDone.slice (offset:=0) (m:=50) (by decide +kernel)).apply (z116Ok.routeTo (v:=(q23xLeft.drop 0)) (code:=0x0104010301020101010000ff00fe00f600ec00eb00e900e700e600e500e400e300e200e100e000df00de00dd00dc00cb00ca00c900c700c500c400c300c200c100c000bc00a600a500a4022400a2022300a10222022100a0021d021602150214021302ee) (by decide +kernel) (by decide +kernel)) (z116Ok.routeTo (v:=(q23xRight.drop 0)) (code:=0x010b010a0109010801070106010500fa00f900f800f700f500f400f300f200f100f000ef00ee00ed00fd00fc00fb00d800d700d600d400d200d100d000cf00ce00cd00cc00af00ae00ad00ab00a9022900a80228022700a7022600b100b000db00d90297) (by decide +kernel) (by decide +kernel))
def z122 : Cubes := (q24xInput.drop 363)
theorem z122Ok : Cover pMiddleZero .post 128 z122 :=
  (q24xDone.slice (offset:=363) (m:=128) (by decide +kernel)).apply (z116Ok.routeTo (v:=(q24xLeft.drop 363)) (code:=0x02a0029f029e029d029c029b0111029a010c029800bb00ba00b800b700b6009f021b009e0219009c009b0296020f020402030201020001ff01ed01ec01ea01e901e801d801d701d501d401d30283028101cc01cb01c901c801c701c5027c027b027901b901b801b601b501b40275027301ab01aa01a801a701a6026f026d026b01980197019501940193026802670189018801860185018402b702b5017201710170016f016901650163016201610160025f025e025402530151024b024a0249014a0148014702460245013f024402430242013802a702410240023f023e023d023c023b023a023902380233023202310230022e01270126012502a202a1022d) (by decide +kernel) (by decide +kernel)) (z116Ok.routeTo (v:=(q24xRight.drop 363)) (code:=0x02f502f402f302f202f102f0011202ef010e029900bf00be00bd022a00b90220021f021e021c021a009d02ed00950208020702060205020201f101f001ef01ee01eb01dc01db01da01d901d60074006d01d001cf01ce01cd01ca01c601c10067006101bd01bc01bb01ba01b7005b005701af01ae01ad01ac01a901a0019f0051019c019b019a01990196004e004d018d018c018b018a0187017b004c0177017601750173004800460168016701660164015a0158025502b00152014e024c02ae014c014b0149014402ac0141013a013c013b013902a801330136013402a6012e0131012f02a502a4012c0129001e001d001c01200124001b011f012301220121) (by decide +kernel) (by decide +kernel))
def z123 : Cubes := (q26xInput.drop 393)
theorem z123Ok : Cover pMiddleZero .post 73 z123 :=
  (q26xDone.slice (offset:=393) (m:=73) (by decide +kernel)).apply (z116Ok.routeTo (v:=(q26xLeft.drop 393)) (code:=0x011d011b0119011701150113010f022c00e8022b00d300c600b300b200aa00a3021700990212020a029201fd01f701f3028c01e601e301e201e001dd028501d10072006b027e01c30065005f02760058027001a201a1019201820181017d017c004a016d016c015e015d01590042003e02560154003a024d014f0247014501420140013d01350130012d0236012a023402a3) (by decide +kernel) (by decide +kernel)) (z116Ok.routeTo (v:=(q26xRight.drop 393)) (code:=0x011e011c011a0118011601140110010d00ea00da00d500c800b500b400ac02250218009a0098008e029301fe00880083028d01e701e501e4007e0079028601d20073006c027f01c40066006002770059027101a401a3026a02660183017f017e004b0263016e0261015f015b0043003f02570155003b024e0150024801460143002d013e01370132001f0237012b0235022f) (by decide +kernel) (by decide +kernel))
def z124 : Cubes := z117.append 133 z118
theorem z124Ok : Cover pMiddleZero .post 138 z124 :=
  z117Ok.append z118Ok
def z125 : Cubes := z119.append 3 z120
theorem z125Ok : Cover pMiddleZero .post 131 z125 :=
  z119Ok.append z120Ok
def z126 : Cubes := z121.append 50 z122
theorem z126Ok : Cover pMiddleZero .post 178 z126 :=
  z121Ok.append z122Ok
def z127 : Cubes := z124.append 138 z125
theorem z127Ok : Cover pMiddleZero .post 269 z127 :=
  z124Ok.append z125Ok
def z128 : Cubes := z126.append 178 z123
theorem z128Ok : Cover pMiddleZero .post 251 z128 :=
  z126Ok.append z123Ok
def z129 : Cubes := z127.append 269 z128
theorem z129Ok : Cover pMiddleZero .post 520 z129 :=
  z127Ok.append z128Ok
def z130 : Cubes := (q7xInput.drop 164)
theorem z130Ok : Cover pMiddleZero .post 28 z130 :=
  (q7xDone.slice (a:=164) (m:=28) (by decide +kernel)).cover
def z131 : Cubes := (q8xInput.drop 0)
theorem z131Ok : Cover pMiddleZero .post 49 z131 :=
  (q8xDone.slice (a:=0) (m:=49) (by decide +kernel)).cover
def z132 : Cubes := (q16xInput.drop 6)
theorem z132Ok : Cover pMiddleZero .post 8 z132 :=
  (q16xDone.slice (a:=6) (m:=8) (by decide +kernel)).cover
def z133 : Cubes := (q17xInput.drop 20)
theorem z133Ok : Cover pMiddleZero .post 5 z133 :=
  (q17xDone.slice (a:=20) (m:=5) (by decide +kernel)).cover
def z134 : Cubes := (q23xInput.drop 50)
theorem z134Ok : Cover pMiddleZero .post 77 z134 :=
  (q23xDone.slice (offset:=50) (m:=77) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q23xLeft.drop 50)) (code:=0x006f006e006d00650063005f005c005a005200510042004101ff012c012b0036003501fc003001ab01aa01f701f601f50028019e01ef01ee01ea00e701e60197019201e500df019101e400dc01e2018e0187018201df00cc017f001e0178001d017301db01da001a01d700190015016b00b601d401d3001301d0001100ac01cc000f000d01c700a2008b01c4015001bf000300020001008d0140) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q23xRight.drop 50)) (code:=0x007200710070006800670066006a006900540053004500440137013901380039003801fd003301b001fb01fa012901fe002a01a301f301f201eb00f201e70198019901e901e800f401ed01ec01e3018f0188018901e100d3018000200179001f017a01dc00c3001c0171001b0017016c00b901d601d5001401d1001201cd01cf0010000e01c801ca000b01c501540146009900980097008e0141) (by decide +kernel) (by decide +kernel))
def z135 : Cubes := (q24xInput.drop 491)
theorem z135Ok : Cover pMiddleZero .post 21 z135 :=
  (q24xDone.slice (offset:=491) (m:=21) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q24xLeft.drop 491)) (code:=0x0160015f00a6015b015a015801570156015301520151014f014e014d014c014b014a01c201c00149013f) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q24xRight.drop 491)) (code:=0x016201cb0085015c01c900a1015901c60155000a0009009c0008000700060005009b01c301c10004008a) (by decide +kernel) (by decide +kernel))
def z136 : Cubes := (q25xInput.drop 0)
theorem z136Ok : Cover pMiddleZero .post 73 z136 :=
  (q25xDone.slice (offset:=0) (m:=73) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q25xLeft.drop 0)) (code:=0x01be01bd01bc01bb01ba01b9007701b70073006100600059005601b5004b004900480136003f0132003e0130012f003c003a012701220121011f011e011d01f9011c01f8011201a901a8010c01f401050102010101f101f000fa00f700f600ec00e900e800e400e200e100e0019000d800d600d500d400cf00cd018100c700c400c200c0017200bc00ba0166016500b20161) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q25xRight.drop 0)) (code:=0x020702060205020402030202007801b8007400640062005b005802000050004d004a004300400135013401330131003d003b0037012601250124012301200034003200310115010d002f002e002c010901070104002b002900fe00fc00f900f000ee00eb002700e600e500e300db002600da00d900d700d200d001dd008c00c6008800c101d8008700bb00b401d2008600a7) (by decide +kernel) (by decide +kernel))
def z137 : Cubes := (q26xInput.drop 466)
theorem z137Ok : Cover pMiddleZero .post 46 z137 :=
  (q26xDone.slice (offset:=466) (m:=46) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q26xLeft.drop 466)) (code:=0x0194019300dd018b018a01e000d100ce0184018300c901de00c800c5017c017b0175017400bd01d9016e016d00b800b70168016700b300af00ae01ce016300a900a8015d00a400a3009f009d0147014501430095009301420091008f) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q26xRight.drop 466)) (code:=0x0196019500de018d018c0025002400230186018500cb00ca00220021017e017d0177017600bf00be0170016f00180016016a016900b500b100b000ad016400ab00aa015e00a5000c00a0009e0148009a014400960094009200000090) (by decide +kernel) (by decide +kernel))
def z138 : Cubes := (q27xInput.drop 0)
theorem z138Ok : Cover pMiddleZero .post 43 z138 :=
  (q27xDone.slice (offset:=0) (m:=43) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q27xLeft.drop 0)) (code:=0x00830081007f007d007b00790075006b005d020101b6004c013e013c0046013a012d012801b201b1011901180114011301ad01ac0110010e010b0108010301a501a4010000fd00f801a0019f00f300ef00ea019b019a) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q27xRight.drop 0)) (code:=0x008400820080007e007c007a0076006c005e00570055004e004f013d0047013b012e012a01b401b3011b011a0117011601af01ae0111010f002d010a010601a701a6008900ff00fb01a201a100f500f100ed019d019c) (by decide +kernel) (by decide +kernel))
def z139 : Cubes := z130.append 28 z131
theorem z139Ok : Cover pMiddleZero .post 77 z139 :=
  z130Ok.append z131Ok
def z140 : Cubes := z132.append 8 z133
theorem z140Ok : Cover pMiddleZero .post 13 z140 :=
  z132Ok.append z133Ok
def z141 : Cubes := z134.append 77 z135
theorem z141Ok : Cover pMiddleZero .post 98 z141 :=
  z134Ok.append z135Ok
def z142 : Cubes := z136.append 73 z137
theorem z142Ok : Cover pMiddleZero .post 119 z142 :=
  z136Ok.append z137Ok
def z143 : Cubes := z139.append 77 z140
theorem z143Ok : Cover pMiddleZero .post 90 z143 :=
  z139Ok.append z140Ok
def z144 : Cubes := z141.append 98 z142
theorem z144Ok : Cover pMiddleZero .post 217 z144 :=
  z141Ok.append z142Ok
def z145 : Cubes := z143.append 90 z144
theorem z145Ok : Cover pMiddleZero .post 307 z145 :=
  z143Ok.append z144Ok
def z146 : Cubes := z145.append 307 z138
theorem z146Ok : Cover pMiddleZero .post 350 z146 :=
  z145Ok.append z138Ok
def z147 : Cubes := (q8xInput.drop 49)
theorem z147Ok : Cover pMiddleZero .post 48 z147 :=
  (q8xDone.slice (a:=49) (m:=48) (by decide +kernel)).cover
def z148 : Cubes := (q16xInput.drop 14)
theorem z148Ok : Cover pMiddleZero .post 6 z148 :=
  (q16xDone.slice (a:=14) (m:=6) (by decide +kernel)).cover
def z149 : Cubes := (q17xInput.drop 25)
theorem z149Ok : Cover pMiddleZero .post 5 z149 :=
  (q17xDone.slice (a:=25) (m:=5) (by decide +kernel)).cover
def z150 : Cubes := (q23xInput.drop 127)
theorem z150Ok : Cover pMiddleZero .post 60 z150 :=
  (q23xDone.slice (offset:=127) (m:=60) (by decide +kernel)).apply (z146Ok.routeTo (v:=(q23xLeft.drop 127)) (code:=0x003e003d0037002e002a00280020001f0019001800a10155009f00f80154001100ee00ed014d00e300e2014501440092014300de013c00d900d60139013800cf0132013100850130012b00c8012a012900080125000600c3012201210058011b006f011a011900000068011301120064004e010d00b000ac) (by decide +kernel) (by decide +kernel)) (z146Ok.routeTo (v:=(q23xRight.drop 127)) (code:=0x003f0040003800300032003100230022001b001a00a401560025015700fc001300f4014f014e00e500e6014b014a00ec014c00e0014100da00db013e013d00d301340133008c0137012d00ca012f012e00090126000700c5012401230005011c00c0011e011d0001006a0117011601110062010e00b300ad) (by decide +kernel) (by decide +kernel))
def z151 : Cubes := (q25xInput.drop 73)
theorem z151Ok : Cover pMiddleZero .post 50 z151 :=
  (q25xDone.slice (offset:=73) (m:=50) (by decide +kernel)).apply (z146Ok.routeTo (v:=(q25xLeft.drop 73)) (code:=0x01040103010201010100004100ff003900fd002d002b00270024001e00a20016001400f70152015000f3009a00950147014600e1013f013a008a01350089008800ce0080012c00c700c200bf00be011400bc00b800b700b600b500b4006000a9005f00a7) (by decide +kernel) (by decide +kernel)) (z146Ok.routeTo (v:=(q25xRight.drop 73)) (code:=0x015d015c015b015a015900420158003a00fe002f002c00290026002100a3001700150153009e01510054009c009701490148008f0140013b000a0136005300520081005100500127011f006d01180115006700b9011000630065010f00610056004d0055) (by decide +kernel) (by decide +kernel))
def z152 : Cubes := (q27xInput.drop 43)
theorem z152Ok : Cover pMiddleZero .post 65 z152 :=
  (q27xDone.slice (offset:=43) (m:=65) (by decide +kernel)).apply (z146Ok.routeTo (v:=(q27xLeft.drop 43)) (code:=0x004b0049004700450043003b00350033001c00a500fa00f9009d00f5009b00f000ef009800eb009600e800e700e400940091014200df00dc008e00d7008b00d400d100d00084008200cc00cb00c9007b0128007a0078007700740120007200710070006c00bd0002006900ba006600b100ae00aa010c010a005d010901070105005a) (by decide +kernel) (by decide +kernel)) (z146Ok.routeTo (v:=(q27xRight.drop 43)) (code:=0x004c004a004800460044003c00360034001d00a600fb00a0001200f6001000f200f10099000f000e00ea00e9000d000c00930090000b00dd005900d8008d00d5008700d200860083007f00cd007e007d007c00c600c400790076007500c100730004006e006b0003005700bb004f00b200af00ab00a8010b005e005c01080106005b) (by decide +kernel) (by decide +kernel))
def z153 : Cubes := z147.append 48 z148
theorem z153Ok : Cover pMiddleZero .post 54 z153 :=
  z147Ok.append z148Ok
def z154 : Cubes := z149.append 5 z150
theorem z154Ok : Cover pMiddleZero .post 65 z154 :=
  z149Ok.append z150Ok
def z155 : Cubes := z151.append 50 z152
theorem z155Ok : Cover pMiddleZero .post 115 z155 :=
  z151Ok.append z152Ok
def z156 : Cubes := z153.append 54 z154
theorem z156Ok : Cover pMiddleZero .post 119 z156 :=
  z153Ok.append z154Ok
def z157 : Cubes := z156.append 119 z155
theorem z157Ok : Cover pMiddleZero .post 234 z157 :=
  z156Ok.append z155Ok
def z158 : Cubes := (q8xInput.drop 97)
theorem z158Ok : Cover pMiddleZero .post 29 z158 :=
  (q8xDone.slice (a:=97) (m:=29) (by decide +kernel)).cover
def z159 : Cubes := (q16xInput.drop 20)
theorem z159Ok : Cover pMiddleZero .post 10 z159 :=
  (q16xDone.slice (a:=20) (m:=10) (by decide +kernel)).cover
def z160 : Cubes := (q17xInput.drop 30)
theorem z160Ok : Cover pMiddleZero .post 2 z160 :=
  (q17xDone.slice (a:=30) (m:=2) (by decide +kernel)).cover
def z161 : Cubes := (q23xInput.drop 187)
theorem z161Ok : Cover pMiddleZero .post 46 z161 :=
  (q23xDone.slice (offset:=187) (m:=46) (by decide +kernel)).apply (z157Ok.routeTo (v:=(q23xLeft.drop 187)) (code:=0x0021002000760014000d009f009e009a009900df009800de009300da00d900d300d2006300910090006100d100cd005b008d00cc0002008900c900c80000008600c30052004c00bf00be004700b5004300b4003900b100ad00ac00aa) (by decide +kernel) (by decide +kernel)) (z157Ok.routeTo (v:=(q23xRight.drop 187)) (code:=0x00230022001a001e000f00e300e2009b00e100e00071009c009600dc009500d700d6009200d500d4006500d800cf005d008e00ce0003008c008b00ca0001008700c500c4004e00c0004d00bb00b700b6008100b300b2007800ae00ab) (by decide +kernel) (by decide +kernel))
def z162 : Cubes := (q25xInput.drop 123)
theorem z162Ok : Cover pMiddleZero .post 31 z162 :=
  (q25xDone.slice (offset:=123) (m:=31) (by decide +kernel)).apply (z157Ok.routeTo (v:=(q25xLeft.drop 123)) (code:=0x00a800a700a600a5002600a4002400a20016001300a0000b0097008f005c008a008800850084008300820080007d007a003c003b00b0007900af00a90077) (by decide +kernel) (by decide +kernel)) (z157Ok.routeTo (v:=(q25xRight.drop 123)) (code:=0x00e900e800e700e6002700e5002500a30018001500a1000c006800d0003a003400c600c100bc004500b80041003f003d003e003200380031003000370036) (by decide +kernel) (by decide +kernel))
def z163 : Cubes := (q27xInput.drop 108)
theorem z163Ok : Cover pMiddleZero .post 40 z163 :=
  (q27xDone.slice (offset:=108) (m:=40) (by decide +kernel)).apply (z157Ok.routeTo (v:=(q27xLeft.drop 108)) (code:=0x002e002c002a0028001d001b0017007500e400740073009d0070006f006e006d006b0069006700dd009400db00640060005e005800cb005500c70053004f00c2004900bd00ba00b900440040007e007b) (by decide +kernel) (by decide +kernel)) (z157Ok.routeTo (v:=(q27xRight.drop 108)) (code:=0x002f002d002b0029001f001c0019001200110010000e0072000a000900080007006c006a000500060004003500660062005f005a005900570056005400510050004b004a0048003300460042007f007c) (by decide +kernel) (by decide +kernel))
def z164 : Cubes := z158.append 29 z159
theorem z164Ok : Cover pMiddleZero .post 39 z164 :=
  z158Ok.append z159Ok
def z165 : Cubes := z160.append 2 z161
theorem z165Ok : Cover pMiddleZero .post 48 z165 :=
  z160Ok.append z161Ok
def z166 : Cubes := z162.append 31 z163
theorem z166Ok : Cover pMiddleZero .post 71 z166 :=
  z162Ok.append z163Ok
def z167 : Cubes := z164.append 39 z165
theorem z167Ok : Cover pMiddleZero .post 87 z167 :=
  z164Ok.append z165Ok
def z168 : Cubes := z167.append 87 z166
theorem z168Ok : Cover pMiddleZero .post 158 z168 :=
  z167Ok.append z166Ok
def z169 : Cubes := (q8xInput.drop 126)
theorem z169Ok : Cover pMiddleZero .post 18 z169 :=
  (q8xDone.slice (a:=126) (m:=18) (by decide +kernel)).cover
def z170 : Cubes := (q16xInput.drop 30)
theorem z170Ok : Cover pMiddleZero .post 6 z170 :=
  (q16xDone.slice (a:=30) (m:=6) (by decide +kernel)).cover
def z171 : Cubes := (q17xInput.drop 32)
theorem z171Ok : Cover pMiddleZero .post 3 z171 :=
  (q17xDone.slice (a:=32) (m:=3) (by decide +kernel)).cover
def z172 : Cubes := (q23xInput.drop 233)
theorem z172Ok : Cover pMiddleZero .post 18 z172 :=
  (q23xDone.slice (offset:=233) (m:=18) (by decide +kernel)).apply (z168Ok.routeTo (v:=(q23xLeft.drop 233)) (code:=0x0097006c00030093008f004e008d0089008800440086003a008200810028007a00760058) (by decide +kernel) (by decide +kernel)) (z168Ok.routeTo (v:=(q23xRight.drop 233)) (code:=0x00980099000400940091006a0092008b008a00490087003e008400830038007b00770029) (by decide +kernel) (by decide +kernel))
def z173 : Cubes := (q25xInput.drop 154)
theorem z173Ok : Cover pMiddleZero .post 31 z173 :=
  (q25xDone.slice (offset:=154) (m:=31) (by decide +kernel)).apply (z168Ok.routeTo (v:=(q25xLeft.drop 154)) (code:=0x00750074001700730015007200130070000d006e00070005006b006900470046006800400067006500640063006200610060002e005f005e002b002a0057) (by decide +kernel) (by decide +kernel)) (z168Ok.routeTo (v:=(q25xRight.drop 154)) (code:=0x009d009c0018009b0016009a00140071000e006f000800060095008c002600250085002400230080007e007c0031007900300078002d001f001e001d0027) (by decide +kernel) (by decide +kernel))
def z174 : Cubes := (q27xInput.drop 148)
theorem z174Ok : Cover pMiddleZero .post 30 z174 :=
  (q27xDone.slice (offset:=148) (m:=30) (by decide +kernel)).apply (z168Ok.routeTo (v:=(q27xLeft.drop 148)) (code:=0x001b00190011000f000a0056005500540096005200500090008e004d004b004800430041003d0066003c00390035007f0032007d002f002c005b0059) (by decide +kernel) (by decide +kernel)) (z168Ok.routeTo (v:=(q27xRight.drop 148)) (code:=0x001c001a00120010000c000b0009006d00530002005100010000004f004c004a00450042003f00220021003b00370036003400330020005d005c005a) (by decide +kernel) (by decide +kernel))
def z175 : Cubes := z169.append 18 z170
theorem z175Ok : Cover pMiddleZero .post 24 z175 :=
  z169Ok.append z170Ok
def z176 : Cubes := z171.append 3 z172
theorem z176Ok : Cover pMiddleZero .post 21 z176 :=
  z171Ok.append z172Ok
def z177 : Cubes := z173.append 31 z174
theorem z177Ok : Cover pMiddleZero .post 61 z177 :=
  z173Ok.append z174Ok
def z178 : Cubes := z175.append 24 z176
theorem z178Ok : Cover pMiddleZero .post 45 z178 :=
  z175Ok.append z176Ok
def z179 : Cubes := z178.append 45 z177
theorem z179Ok : Cover pMiddleZero .post 106 z179 :=
  z178Ok.append z177Ok
def z180 : Cubes := (q8xInput.drop 144)
theorem z180Ok : Cover pMiddleZero .post 7 z180 :=
  (q8xDone.slice (a:=144) (m:=7) (by decide +kernel)).cover
def z181 : Cubes := (q16xInput.drop 36)
theorem z181Ok : Cover pMiddleZero .post 1 z181 :=
  (q16xDone.slice (a:=36) (m:=1) (by decide +kernel)).cover
def z182 : Cubes := (q17xInput.drop 35)
theorem z182Ok : Cover pMiddleZero .post 1 z182 :=
  (q17xDone.slice (a:=35) (m:=1) (by decide +kernel)).cover
def z183 : Cubes := (q19xInput.drop 0)
theorem z183Ok : Cover pMiddleZero .post 6 z183 :=
  (q19xDone.slice (a:=0) (m:=6) (by decide +kernel)).cover
def z184 : Cubes := (q23xInput.drop 251)
theorem z184Ok : Cover pMiddleZero .post 10 z184 :=
  (q23xDone.slice (offset:=251) (m:=10) (by decide +kernel)).apply (z179Ok.routeTo (v:=(q23xLeft.drop 251)) (code:=0x00050067004100620028005d005c00560054004c) (by decide +kernel) (by decide +kernel)) (z179Ok.routeTo (v:=(q23xRight.drop 251)) (code:=0x00070006006500630060005e005f003a0057004d) (by decide +kernel) (by decide +kernel))
def z185 : Cubes := (q25xInput.drop 185)
theorem z185Ok : Cover pMiddleZero .post 25 z185 :=
  (q25xDone.slice (offset:=185) (m:=25) (by decide +kernel)).apply (z179Ok.routeTo (v:=(q25xLeft.drop 185)) (code:=0x0010004b000e004a000c0048000a00460008004400020042003f003e0024003b0038003700360035003400330032001b002d) (by decide +kernel) (by decide +kernel)) (z179Ok.routeTo (v:=(q25xRight.drop 185)) (code:=0x00110069000f0068000d0049000b004700090045000400430061005b001a0058001f005200500013001d0012004f00190018) (by decide +kernel) (by decide +kernel))
def z186 : Cubes := (q27xInput.drop 178)
theorem z186Ok : Cover pMiddleZero .post 18 z186 :=
  (q27xDone.slice (offset:=178) (m:=18) (by decide +kernel)).apply (z179Ok.routeTo (v:=(q27xLeft.drop 178)) (code:=0x00660064002c002b00290026005a003c0059002200390055002000530051001c004e002e) (by decide +kernel) (by decide +kernel)) (z179Ok.routeTo (v:=(q27xRight.drop 178)) (code:=0x0003000100000040002a002700250017003d0023001600150021001e001400310030002f) (by decide +kernel) (by decide +kernel))
def z187 : Cubes := z180.append 7 z181
theorem z187Ok : Cover pMiddleZero .post 8 z187 :=
  z180Ok.append z181Ok
def z188 : Cubes := z182.append 1 z183
theorem z188Ok : Cover pMiddleZero .post 7 z188 :=
  z182Ok.append z183Ok
def z189 : Cubes := z184.append 10 z185
theorem z189Ok : Cover pMiddleZero .post 35 z189 :=
  z184Ok.append z185Ok
def z190 : Cubes := z187.append 8 z188
theorem z190Ok : Cover pMiddleZero .post 15 z190 :=
  z187Ok.append z188Ok
def z191 : Cubes := z189.append 35 z186
theorem z191Ok : Cover pMiddleZero .post 53 z191 :=
  z189Ok.append z186Ok
def z192 : Cubes := z190.append 15 z191
theorem z192Ok : Cover pMiddleZero .post 68 z192 :=
  z190Ok.append z191Ok
def z193 : Cubes := (q8xInput.drop 151)
theorem z193Ok : Cover pMiddleZero .post 2 z193 :=
  (q8xDone.slice (a:=151) (m:=2) (by decide +kernel)).cover
def z194 : Cubes := (q16xInput.drop 37)
theorem z194Ok : Cover pMiddleZero .post 6 z194 :=
  (q16xDone.slice (a:=37) (m:=6) (by decide +kernel)).cover
def z195 : Cubes := (q17xInput.drop 36)
theorem z195Ok : Cover pMiddleZero .post 1 z195 :=
  (q17xDone.slice (a:=36) (m:=1) (by decide +kernel)).cover
def z196 : Cubes := (q19xInput.drop 6)
theorem z196Ok : Cover pMiddleZero .post 9 z196 :=
  (q19xDone.slice (a:=6) (m:=9) (by decide +kernel)).cover
def z197 : Cubes := (q23xInput.drop 261)
theorem z197Ok : Cover pMiddleZero .post 9 z197 :=
  (q23xDone.slice (offset:=261) (m:=9) (by decide +kernel)).apply (z192Ok.routeTo (v:=(q23xLeft.drop 261)) (code:=0x00410013003c003b0038001c001b00330032) (by decide +kernel) (by decide +kernel)) (z192Ok.routeTo (v:=(q23xRight.drop 261)) (code:=0x0042003f0023003d0039001e001d0034000f) (by decide +kernel) (by decide +kernel))
def z198 : Cubes := (q25xInput.drop 210)
theorem z198Ok : Cover pMiddleZero .post 19 z198 :=
  (q25xDone.slice (offset:=210) (m:=19) (by decide +kernel)).apply (z192Ok.routeTo (v:=(q25xLeft.drop 210)) (code:=0x000600300005002e0004002c0003002a00010028002600250024002200210020001f001a0019) (by decide +kernel) (by decide +kernel)) (z192Ok.routeTo (v:=(q25xRight.drop 210)) (code:=0x000e0031000d002f000c002d000b002b0009002900430040003e003a00370036003500080007) (by decide +kernel) (by decide +kernel))
def z199 : Cubes := (q27xInput.drop 196)
theorem z199Ok : Cover pMiddleZero .post 6 z199 :=
  (q27xDone.slice (offset:=196) (m:=6) (by decide +kernel)).apply (z192Ok.routeTo (v:=(q27xLeft.drop 196)) (code:=0x000200170027001500120010) (by decide +kernel) (by decide +kernel)) (z192Ok.routeTo (v:=(q27xRight.drop 196)) (code:=0x000a00000018001600140011) (by decide +kernel) (by decide +kernel))
def z200 : Cubes := z193.append 2 z194
theorem z200Ok : Cover pMiddleZero .post 8 z200 :=
  z193Ok.append z194Ok
def z201 : Cubes := z195.append 1 z196
theorem z201Ok : Cover pMiddleZero .post 10 z201 :=
  z195Ok.append z196Ok
def z202 : Cubes := z197.append 9 z198
theorem z202Ok : Cover pMiddleZero .post 28 z202 :=
  z197Ok.append z198Ok
def z203 : Cubes := z200.append 8 z201
theorem z203Ok : Cover pMiddleZero .post 18 z203 :=
  z200Ok.append z201Ok
def z204 : Cubes := z202.append 28 z199
theorem z204Ok : Cover pMiddleZero .post 34 z204 :=
  z202Ok.append z199Ok
def z205 : Cubes := z203.append 18 z204
theorem z205Ok : Cover pMiddleZero .post 52 z205 :=
  z203Ok.append z204Ok
def z206 : Cubes := (q8xInput.drop 153)
theorem z206Ok : Cover pMiddleZero .post 2 z206 :=
  (q8xDone.slice (a:=153) (m:=2) (by decide +kernel)).cover
def z207 : Cubes := (q16xInput.drop 43)
theorem z207Ok : Cover pMiddleZero .post 5 z207 :=
  (q16xDone.slice (a:=43) (m:=5) (by decide +kernel)).cover
def z208 : Cubes := (q17xInput.drop 37)
theorem z208Ok : Cover pMiddleZero .post 1 z208 :=
  (q17xDone.slice (a:=37) (m:=1) (by decide +kernel)).cover
def z209 : Cubes := (q23xInput.drop 270)
theorem z209Ok : Cover pMiddleZero .post 1 z209 :=
  (q23xDone.slice (offset:=270) (m:=1) (by decide +kernel)).apply (z205Ok.routeTo (v:=(q23xLeft.drop 270)) (code:=0x001d) (by decide +kernel) (by decide +kernel)) (z205Ok.routeTo (v:=(q23xRight.drop 270)) (code:=0x001e) (by decide +kernel) (by decide +kernel))
def z210 : Cubes := (q25xInput.drop 229)
theorem z210Ok : Cover pMiddleZero .post 18 z210 :=
  (q25xDone.slice (offset:=229) (m:=18) (by decide +kernel)).apply (z205Ok.routeTo (v:=(q25xLeft.drop 229)) (code:=0x0010002c000e002a000c0028000a002600240023002200210020001f00130012001c001b) (by decide +kernel) (by decide +kernel)) (z205Ok.routeTo (v:=(q25xRight.drop 229)) (code:=0x0011002d000f002b000d0029000b0027002500310030002f0017002e0008000400030002) (by decide +kernel) (by decide +kernel))
def z211 : Cubes := (q27xInput.drop 202)
theorem z211Ok : Cover pMiddleZero .post 7 z211 :=
  (q27xDone.slice (offset:=202) (m:=7) (by decide +kernel)).apply (z205Ok.routeTo (v:=(q27xLeft.drop 202)) (code:=0x00330032001a0019001800160014) (by decide +kernel) (by decide +kernel)) (z205Ok.routeTo (v:=(q27xRight.drop 202)) (code:=0x0009000100000007000600050015) (by decide +kernel) (by decide +kernel))
def z212 : Cubes := z206.append 2 z207
theorem z212Ok : Cover pMiddleZero .post 7 z212 :=
  z206Ok.append z207Ok
def z213 : Cubes := z208.append 1 z209
theorem z213Ok : Cover pMiddleZero .post 2 z213 :=
  z208Ok.append z209Ok
def z214 : Cubes := z210.append 18 z211
theorem z214Ok : Cover pMiddleZero .post 25 z214 :=
  z210Ok.append z211Ok
def z215 : Cubes := z212.append 7 z213
theorem z215Ok : Cover pMiddleZero .post 9 z215 :=
  z212Ok.append z213Ok
def z216 : Cubes := z215.append 9 z214
theorem z216Ok : Cover pMiddleZero .post 34 z216 :=
  z215Ok.append z214Ok
def z217 : Cubes := (q16xInput.drop 48)
theorem z217Ok : Cover pMiddleZero .post 9 z217 :=
  (q16xDone.slice (a:=48) (m:=9) (by decide +kernel)).cover
def z218 : Cubes := (q17xInput.drop 38)
theorem z218Ok : Cover pMiddleZero .post 1 z218 :=
  (q17xDone.slice (a:=38) (m:=1) (by decide +kernel)).cover
def z219 : Cubes := (q19xInput.drop 15)
theorem z219Ok : Cover pMiddleZero .post 5 z219 :=
  (q19xDone.slice (a:=15) (m:=5) (by decide +kernel)).cover
def z220 : Cubes := (q23xInput.drop 271)
theorem z220Ok : Cover pMiddleZero .post 1 z220 :=
  (q23xDone.slice (offset:=271) (m:=1) (by decide +kernel)).apply (z216Ok.routeTo (v:=(q23xLeft.drop 271)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z216Ok.routeTo (v:=(q23xRight.drop 271)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z221 : Cubes := (q25xInput.drop 247)
theorem z221Ok : Cover pMiddleZero .post 16 z221 :=
  (q25xDone.slice (offset:=247) (m:=16) (by decide +kernel)).apply (z216Ok.routeTo (v:=(q25xLeft.drop 247)) (code:=0x0019001700150013001200110010000f000e000d0008001b000c000b000a0009) (by decide +kernel) (by decide +kernel)) (z216Ok.routeTo (v:=(q25xRight.drop 247)) (code:=0x001a00180016001400210020001f001e001d001c000700060005000400030002) (by decide +kernel) (by decide +kernel))
def z222 : Cubes := z217.append 9 z218
theorem z222Ok : Cover pMiddleZero .post 10 z222 :=
  z217Ok.append z218Ok
def z223 : Cubes := z219.append 5 z220
theorem z223Ok : Cover pMiddleZero .post 6 z223 :=
  z219Ok.append z220Ok
def z224 : Cubes := z222.append 10 z223
theorem z224Ok : Cover pMiddleZero .post 16 z224 :=
  z222Ok.append z223Ok
def z225 : Cubes := z224.append 16 z221
theorem z225Ok : Cover pMiddleZero .post 32 z225 :=
  z224Ok.append z221Ok
def z226 : Cubes := (q25xInput.drop 263)
theorem z226Ok : Cover pMiddleZero .post 16 z226 :=
  (q25xDone.slice (offset:=263) (m:=16) (by decide +kernel)).apply (z225Ok.routeTo (v:=(q25xLeft.drop 263)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z225Ok.routeTo (v:=(q25xRight.drop 263)) (code:=0x000e000d000c000b000a000f0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z227 : Cubes := (q23xInput.drop 272)
theorem z227Ok : Cover pMiddleZero .post 8 z227 :=
  (q23xDone.slice (offset:=272) (m:=8) (by decide +kernel)).apply (z226Ok.routeTo (v:=(q23xLeft.drop 272)) (code:=0x000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z226Ok.routeTo (v:=(q23xRight.drop 272)) (code:=0x000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z228 : Cubes := (q23xInput.drop 280)
theorem z228Ok : Cover pMiddleZero .post 4 z228 :=
  (q23xDone.slice (offset:=280) (m:=4) (by decide +kernel)).apply (z227Ok.routeTo (v:=(q23xLeft.drop 280)) (code:=0x0006000400020000) (by decide +kernel) (by decide +kernel)) (z227Ok.routeTo (v:=(q23xRight.drop 280)) (code:=0x0007000500030001) (by decide +kernel) (by decide +kernel))
def z229 : Cubes := (q23xInput.drop 284)
theorem z229Ok : Cover pMiddleZero .post 2 z229 :=
  (q23xDone.slice (offset:=284) (m:=2) (by decide +kernel)).apply (z228Ok.routeTo (v:=(q23xLeft.drop 284)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z228Ok.routeTo (v:=(q23xRight.drop 284)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z230 : Cubes := (q23xInput.drop 286)
theorem z230Ok : Cover pMiddleZero .post 1 z230 :=
  (q23xDone.slice (offset:=286) (m:=1) (by decide +kernel)).apply (z229Ok.routeTo (v:=(q23xLeft.drop 286)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z229Ok.routeTo (v:=(q23xRight.drop 286)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
theorem complete : Certified pMiddleZero .post (start pMiddleZero .post) :=
  z230Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenZeroPost
