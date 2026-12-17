import FreeOrder.FullInfo.OnePost.B0001
import FreeOrder.FullInfo.OnePost.B0002
import FreeOrder.FullInfo.OnePost.B0003
import FreeOrder.FullInfo.OnePost.B0004
import FreeOrder.FullInfo.OnePost.B0005
import FreeOrder.FullInfo.OnePost.B0006
import FreeOrder.FullInfo.OnePost.B0007
import FreeOrder.FullInfo.OnePost.B0008
import FreeOrder.FullInfo.OnePost.B0009
import FreeOrder.FullInfo.OnePost.B0010
import FreeOrder.FullInfo.OnePost.B0011
import FreeOrder.FullInfo.OnePost.B0012
import FreeOrder.FullInfo.OnePost.B0013
import FreeOrder.FullInfo.OnePost.B0014
import FreeOrder.FullInfo.OnePost.B0015
import FreeOrder.FullInfo.OnePost.B0016
import FreeOrder.FullInfo.OnePost.B0017
import FreeOrder.FullInfo.OnePost.B0018
import FreeOrder.FullInfo.OnePost.B0019
import FreeOrder.FullInfo.OnePost.B0020
import FreeOrder.FullInfo.OnePost.B0021
import FreeOrder.FullInfo.OnePost.B0022
import FreeOrder.FullInfo.OnePost.B0023
import FreeOrder.FullInfo.OnePost.B0024
import FreeOrder.FullInfo.OnePost.B0025
import FreeOrder.FullInfo.OnePost.B0026
import FreeOrder.FullInfo.OnePost.B0027
import FreeOrder.FullInfo.OnePost.B0028
import FreeOrder.FullInfo.OnePost.B0029
import FreeOrder.FullInfo.OnePost.B0030
import FreeOrder.FullInfo.OnePost.B0031
import FreeOrder.FullInfo.OnePost.Raw000
import FreeOrder.FullInfo.OnePost.Exact000
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOnePost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q16xInput.drop 0)
theorem z1Ok : Cover pMiddleOne .post 30 z1 :=
  (q16xDone.slice (a:=0) (m:=30) (by decide +kernel)).cover
def z2 : Cubes := (q16xInput.drop 30)
theorem z2Ok : Cover pMiddleOne .post 73 z2 :=
  (q16xDone.slice (a:=30) (m:=73) (by decide +kernel)).cover
def z3 : Cubes := (q35xInput.drop 0)
theorem z3Ok : Cover pMiddleOne .post 4 z3 :=
  (q35xDone.slice (offset:=0) (m:=4) (by decide +kernel)).apply (z1Ok.routeTo (v:=(q35xLeft.drop 0)) (code:=0x00150014000b000a) (by decide +kernel) (by decide +kernel)) (z1Ok.routeTo (v:=(q35xRight.drop 0)) (code:=0x00190018000d000c) (by decide +kernel) (by decide +kernel))
def z4 : Cubes := (q42xInput.drop 0)
theorem z4Ok : Cover pMiddleOne .post 11 z4 :=
  (q42xDone.slice (offset:=0) (m:=11) (by decide +kernel)).apply (z1Ok.routeTo (v:=(q42xLeft.drop 0)) (code:=0x001c001a001600120010000e00070005000200010000) (by decide +kernel) (by decide +kernel)) (z1Ok.routeTo (v:=(q42xRight.drop 0)) (code:=0x001d001b001700130011000f00080006000300090004) (by decide +kernel) (by decide +kernel))
def z5 : Cubes := z2.append 73 z3
theorem z5Ok : Cover pMiddleOne .post 77 z5 :=
  z2Ok.append z3Ok
def z6 : Cubes := z5.append 77 z4
theorem z6Ok : Cover pMiddleOne .post 88 z6 :=
  z5Ok.append z4Ok
def z7 : Cubes := (q16xInput.drop 103)
theorem z7Ok : Cover pMiddleOne .post 73 z7 :=
  (q16xDone.slice (a:=103) (m:=73) (by decide +kernel)).cover
def z8 : Cubes := (q17xInput.drop 0)
theorem z8Ok : Cover pMiddleOne .post 17 z8 :=
  (q17xDone.slice (a:=0) (m:=17) (by decide +kernel)).cover
def z9 : Cubes := (q35xInput.drop 4)
theorem z9Ok : Cover pMiddleOne .post 10 z9 :=
  (q35xDone.slice (offset:=4) (m:=10) (by decide +kernel)).apply (z6Ok.routeTo (v:=(q35xLeft.drop 4)) (code:=0x0040003b002a005700560052001b0011004e000c) (by decide +kernel) (by decide +kernel)) (z6Ok.routeTo (v:=(q35xRight.drop 4)) (code:=0x0046003f00310030002f001f001e0012000e000d) (by decide +kernel) (by decide +kernel))
def z10 : Cubes := (q39xInput.drop 0)
theorem z10Ok : Cover pMiddleOne .post 6 z10 :=
  (q39xDone.slice (offset:=0) (m:=6) (by decide +kernel)).apply (z6Ok.routeTo (v:=(q39xLeft.drop 0)) (code:=0x003c002900280027001a0019) (by decide +kernel) (by decide +kernel)) (z6Ok.routeTo (v:=(q39xRight.drop 0)) (code:=0x003e0055004c004b004a0049) (by decide +kernel) (by decide +kernel))
def z11 : Cubes := (q42xInput.drop 11)
theorem z11Ok : Cover pMiddleOne .post 28 z11 :=
  (q42xDone.slice (offset:=11) (m:=28) (by decide +kernel)).apply (z6Ok.routeTo (v:=(q42xLeft.drop 11)) (code:=0x004400430041003d003800350032002d002b002600530025002300220020001c0050001800160014000f000a000900070005000300010000) (by decide +kernel) (by decide +kernel)) (z6Ok.routeTo (v:=(q42xRight.drop 11)) (code:=0x0045004800420047003900360033002e002c003a00540037002400340021001d0051004f001700150010000b004d00080006000400130002) (by decide +kernel) (by decide +kernel))
def z12 : Cubes := z7.append 73 z8
theorem z12Ok : Cover pMiddleOne .post 90 z12 :=
  z7Ok.append z8Ok
def z13 : Cubes := z9.append 10 z10
theorem z13Ok : Cover pMiddleOne .post 16 z13 :=
  z9Ok.append z10Ok
def z14 : Cubes := z12.append 90 z13
theorem z14Ok : Cover pMiddleOne .post 106 z14 :=
  z12Ok.append z13Ok
def z15 : Cubes := z14.append 106 z11
theorem z15Ok : Cover pMiddleOne .post 134 z15 :=
  z14Ok.append z11Ok
def z16 : Cubes := (q17xInput.drop 17)
theorem z16Ok : Cover pMiddleOne .post 113 z16 :=
  (q17xDone.slice (a:=17) (m:=113) (by decide +kernel)).cover
def z17 : Cubes := (q35xInput.drop 14)
theorem z17Ok : Cover pMiddleOne .post 6 z17 :=
  (q35xDone.slice (offset:=14) (m:=6) (by decide +kernel)).apply (z15Ok.routeTo (v:=(q35xLeft.drop 14)) (code:=0x0085007e007d003000760003) (by decide +kernel) (by decide +kernel)) (z15Ok.routeTo (v:=(q35xRight.drop 14)) (code:=0x004c003e003d00780028006a) (by decide +kernel) (by decide +kernel))
def z18 : Cubes := (q39xInput.drop 6)
theorem z18Ok : Cover pMiddleOne .post 37 z18 :=
  (q39xDone.slice (offset:=6) (m:=37) (by decide +kernel)).apply (z15Ok.routeTo (v:=(q39xLeft.drop 6)) (code:=0x004b004a0049004800470046003c003b003a00390038003700360035003400330032003100270026002500240023002200210020001f0019001800170016001500140013001200070001) (by decide +kernel) (by decide +kernel)) (z15Ok.routeTo (v:=(q39xRight.drop 6)) (code:=0x008400830063008200690062007f00610060005f006800670066007c007b007a007900770029005e005d006500640075007400730072005c0071005b005a0070006f006e006c000a0002) (by decide +kernel) (by decide +kernel))
def z19 : Cubes := (q42xInput.drop 39)
theorem z19Ok : Cover pMiddleOne .post 24 z19 :=
  (q42xDone.slice (offset:=39) (m:=24) (by decide +kernel)).apply (z15Ok.routeTo (v:=(q42xLeft.drop 39)) (code:=0x0058005600540052004f004d0081008000420041003f002e002c002a001d001b0011000f000d000b0008000600040000) (by decide +kernel) (by decide +kernel)) (z15Ok.routeTo (v:=(q42xRight.drop 39)) (code:=0x00590057005500530050004e00450044004300510040002f002d002b001e001c006b0010001a000c0009006d0005000e) (by decide +kernel) (by decide +kernel))
def z20 : Cubes := z16.append 113 z17
theorem z20Ok : Cover pMiddleOne .post 119 z20 :=
  z16Ok.append z17Ok
def z21 : Cubes := z18.append 37 z19
theorem z21Ok : Cover pMiddleOne .post 61 z21 :=
  z18Ok.append z19Ok
def z22 : Cubes := z20.append 119 z21
theorem z22Ok : Cover pMiddleOne .post 180 z22 :=
  z20Ok.append z21Ok
def z23 : Cubes := q1xInput
theorem z23Ok : Cover pMiddleOne .post 176 z23 :=
  q1xDone.cover
def z24 : Cubes := (q2xInput.drop 0)
theorem z24Ok : Cover pMiddleOne .post 112 z24 :=
  (q2xDone.slice (a:=0) (m:=112) (by decide +kernel)).cover
def z25 : Cubes := (q17xInput.drop 130)
theorem z25Ok : Cover pMiddleOne .post 46 z25 :=
  (q17xDone.slice (a:=130) (m:=46) (by decide +kernel)).cover
def z26 : Cubes := (q18xInput.drop 0)
theorem z26Ok : Cover pMiddleOne .post 114 z26 :=
  (q18xDone.slice (a:=0) (m:=114) (by decide +kernel)).cover
def z27 : Cubes := (q26xInput.drop 0)
theorem z27Ok : Cover pMiddleOne .post 1 z27 :=
  (q26xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z28 : Cubes := q31xInput
theorem z28Ok : Cover pMiddleOne .post 1 z28 :=
  q31xDone.cover
def z29 : Cubes := q33xInput
theorem z29Ok : Cover pMiddleOne .post 1 z29 :=
  q33xDone.cover
def z30 : Cubes := q34xInput
theorem z30Ok : Cover pMiddleOne .post 1 z30 :=
  q34xDone.cover
def z31 : Cubes := (q35xInput.drop 20)
theorem z31Ok : Cover pMiddleOne .post 8 z31 :=
  (q35xDone.slice (offset:=20) (m:=8) (by decide +kernel)).apply (z22Ok.routeTo (v:=(q35xLeft.drop 20)) (code:=0x005400ac00390038002800a3001c000d) (by decide +kernel) (by decide +kernel)) (z22Ok.routeTo (v:=(q35xRight.drop 20)) (code:=0x005600ad003b00a700a5007900a2009c) (by decide +kernel) (by decide +kernel))
def z32 : Cubes := (q39xInput.drop 43)
theorem z32Ok : Cover pMiddleOne .post 42 z32 :=
  (q39xDone.slice (offset:=43) (m:=42) (by decide +kernel)).apply (z22Ok.routeTo (v:=(q39xLeft.drop 43)) (code:=0x0064006300620061005f005a005500530052004c004b00470046004500440043004200410040003f003e003d003c003a003200310030002f002e002d002c002b002a00290022001e001d0014001200110010000f) (by decide +kernel) (by decide +kernel)) (z22Ok.routeTo (v:=(q39xRight.drop 43)) (code:=0x00b300b200b100b0006000ae0099009600ab00aa00a900940093009200910090008f008e008d0073008c008b008a00a8007200890088008700860085008400830082008100a4007b007a00a1009f009e009d0071) (by decide +kernel) (by decide +kernel))
def z33 : Cubes := (q42xInput.drop 63)
theorem z33Ok : Cover pMiddleOne .post 40 z33 :=
  (q42xDone.slice (offset:=63) (m:=40) (by decide +kernel)).apply (z22Ok.routeTo (v:=(q42xLeft.drop 63)) (code:=0x006f006d006b006900670065005d00af009a005700970050004f004d00750074004a004800360034003300260024007f007d001f001a00180017001500130078000e000b000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z22Ok.routeTo (v:=(q42xRight.drop 63)) (code:=0x0070006e006c006a00680066005e005b009b005800980051005c004e00760095005900490037003500a6002700250080007e0020001b00230021001600a0007c0077000c001900090007000500030001) (by decide +kernel) (by decide +kernel))
def z34 : Cubes := z23.append 176 z24
theorem z34Ok : Cover pMiddleOne .post 288 z34 :=
  z23Ok.append z24Ok
def z35 : Cubes := z25.append 46 z26
theorem z35Ok : Cover pMiddleOne .post 160 z35 :=
  z25Ok.append z26Ok
def z36 : Cubes := z27.append 1 z28
theorem z36Ok : Cover pMiddleOne .post 2 z36 :=
  z27Ok.append z28Ok
def z37 : Cubes := z29.append 1 z30
theorem z37Ok : Cover pMiddleOne .post 2 z37 :=
  z29Ok.append z30Ok
def z38 : Cubes := z31.append 8 z32
theorem z38Ok : Cover pMiddleOne .post 50 z38 :=
  z31Ok.append z32Ok
def z39 : Cubes := z34.append 288 z35
theorem z39Ok : Cover pMiddleOne .post 448 z39 :=
  z34Ok.append z35Ok
def z40 : Cubes := z36.append 2 z37
theorem z40Ok : Cover pMiddleOne .post 4 z40 :=
  z36Ok.append z37Ok
def z41 : Cubes := z38.append 50 z33
theorem z41Ok : Cover pMiddleOne .post 90 z41 :=
  z38Ok.append z33Ok
def z42 : Cubes := z39.append 448 z40
theorem z42Ok : Cover pMiddleOne .post 452 z42 :=
  z39Ok.append z40Ok
def z43 : Cubes := z42.append 452 z41
theorem z43Ok : Cover pMiddleOne .post 542 z43 :=
  z42Ok.append z41Ok
def z44 : Cubes := (q2xInput.drop 112)
theorem z44Ok : Cover pMiddleOne .post 64 z44 :=
  (q2xDone.slice (a:=112) (m:=64) (by decide +kernel)).cover
def z45 : Cubes := (q3xInput.drop 0)
theorem z45Ok : Cover pMiddleOne .post 170 z45 :=
  (q3xDone.slice (a:=0) (m:=170) (by decide +kernel)).cover
def z46 : Cubes := (q18xInput.drop 114)
theorem z46Ok : Cover pMiddleOne .post 62 z46 :=
  (q18xDone.slice (a:=114) (m:=62) (by decide +kernel)).cover
def z47 : Cubes := (q19xInput.drop 0)
theorem z47Ok : Cover pMiddleOne .post 151 z47 :=
  (q19xDone.slice (a:=0) (m:=151) (by decide +kernel)).cover
def z48 : Cubes := (q26xInput.drop 1)
theorem z48Ok : Cover pMiddleOne .post 3 z48 :=
  (q26xDone.slice (a:=1) (m:=3) (by decide +kernel)).cover
def z49 : Cubes := q32xInput
theorem z49Ok : Cover pMiddleOne .post 1 z49 :=
  q32xDone.cover
def z50 : Cubes := (q35xInput.drop 28)
theorem z50Ok : Cover pMiddleOne .post 132 z50 :=
  (q35xDone.slice (offset:=28) (m:=132) (by decide +kernel)).apply (z43Ok.routeTo (v:=(q35xLeft.drop 28)) (code:=0x011e011b0119011601130111010e010b010901060103010100fe00fb00f900f600f300f100ee00eb00e900e600e300e100de00db00d900d600d300d100ce00cb00c900c600c300c100be00bb00b900b600b300b100ae00ab00a900a600a300a1009e009b0099009600930091008e008b0089008600830081007e007b0079007600730071006e006b0069006600630061005e005b0059005600530051004e004b0049004600430041003e003c003a00380036003400320030002e002c002a00280026002400220020001e001c001a00180016001400120010000e000b0009000701b1019d0217021302110210020f020e01e101e001de020a01d601d4020501d10200012a01270123) (by decide +kernel) (by decide +kernel)) (z43Ok.routeTo (v:=(q35xRight.drop 28)) (code:=0x011f011d011a011701150112010f010d010a01070105010200ff00fd00fa00f700f500f200ef00ed00ea00e700e500e200df00dd00da00d700d500d200cf00cd00ca00c700c500c200bf00bd00ba00b700b500b200af00ad00aa00a700a500a2009f009d009a009700950092008f008d008a008700850082007f007d007a007700750072006f006d006a006700650062005f005d005a005700550052004f004d004a004700450042003f003d003b00390037003500330031002f002d002b00290027002500230021001f001d001b00190017001500130011000f000c000a000801b4019e018c0215017b017a01ec01eb01e401e301df016201d701d5020601d20148012b01280125) (by decide +kernel) (by decide +kernel))
def z51 : Cubes := (q39xInput.drop 85)
theorem z51Ok : Cover pMiddleOne .post 81 z51 :=
  (q39xDone.slice (offset:=85) (m:=81) (by decide +kernel)).apply (z43Ok.routeTo (v:=(q39xLeft.drop 85)) (code:=0x011801100108010000f800f000e800e000d800d000c800c000b800b000a800a000980090008800800078007000680060005800500048004001ba01b501b001ad01ab01aa01a801a701a401a301a201a1019a019901960195018e018802140184017d01760175016c0169016801660165015f01580157015201510150014e014c014b014701460143014201410140013b013a01380137013201310130012f012e012c) (by decide +kernel) (by decide +kernel)) (z43Ok.routeTo (v:=(q39xRight.drop 85)) (code:=0x011c0114010c010400fc00f400ec00e400dc00d400cc00c400bc00b400ac00a4009c0094008c0084007c0074006c0064005c0054004c004401bb01b7021d021c01af021b01ac021a01a9021901a601a5021801f501f401f3018f021601f001cb0212020d020c01e201c901c80167020b020901c70208020701d3020401c601c502030202020101d001ff01fe01cf01c401fc01fb013901fa01f901f801f701f6012d) (by decide +kernel) (by decide +kernel))
def z52 : Cubes := (q42xInput.drop 103)
theorem z52Ok : Cover pMiddleOne .post 58 z52 :=
  (q42xDone.slice (offset:=103) (m:=58) (by decide +kernel)).apply (z43Ok.routeTo (v:=(q42xLeft.drop 103)) (code:=0x01c2000d000400030002000001bd01b801b601b201ae019f019b01970193018a018601ca018201ed0180017f017e017c017901770174017201ea01e801e701e50171016f016d016a0163016001dc015d01da01d8015b0154014f014d014a0149014401cd01fd013e013c01350133012201210120) (by decide +kernel) (by decide +kernel)) (z43Ok.routeTo (v:=(q42xRight.drop 103)) (code:=0x01c301c0000601c10005000101be01b901bf01b301bc01a0019c01980194018b018701f2018301f1019201910190018d018901780185017301ef01e901ee01e601810170016e016b0164016101dd015e01db01d9015c0155015a015901560153014501ce01cc013f013d01360134012901260124) (by decide +kernel) (by decide +kernel))
def z53 : Cubes := z44.append 64 z45
theorem z53Ok : Cover pMiddleOne .post 234 z53 :=
  z44Ok.append z45Ok
def z54 : Cubes := z46.append 62 z47
theorem z54Ok : Cover pMiddleOne .post 213 z54 :=
  z46Ok.append z47Ok
def z55 : Cubes := z48.append 3 z49
theorem z55Ok : Cover pMiddleOne .post 4 z55 :=
  z48Ok.append z49Ok
def z56 : Cubes := z50.append 132 z51
theorem z56Ok : Cover pMiddleOne .post 213 z56 :=
  z50Ok.append z51Ok
def z57 : Cubes := z53.append 234 z54
theorem z57Ok : Cover pMiddleOne .post 447 z57 :=
  z53Ok.append z54Ok
def z58 : Cubes := z55.append 4 z56
theorem z58Ok : Cover pMiddleOne .post 217 z58 :=
  z55Ok.append z56Ok
def z59 : Cubes := z57.append 447 z58
theorem z59Ok : Cover pMiddleOne .post 664 z59 :=
  z57Ok.append z58Ok
def z60 : Cubes := z59.append 664 z52
theorem z60Ok : Cover pMiddleOne .post 722 z60 :=
  z59Ok.append z52Ok
def z61 : Cubes := (q3xInput.drop 170)
theorem z61Ok : Cover pMiddleOne .post 6 z61 :=
  (q3xDone.slice (a:=170) (m:=6) (by decide +kernel)).cover
def z62 : Cubes := q4xInput
theorem z62Ok : Cover pMiddleOne .post 176 z62 :=
  q4xDone.cover
def z63 : Cubes := q5xInput
theorem z63Ok : Cover pMiddleOne .post 176 z63 :=
  q5xDone.cover
def z64 : Cubes := (q6xInput.drop 0)
theorem z64Ok : Cover pMiddleOne .post 125 z64 :=
  (q6xDone.slice (a:=0) (m:=125) (by decide +kernel)).cover
def z65 : Cubes := (q19xInput.drop 151)
theorem z65Ok : Cover pMiddleOne .post 25 z65 :=
  (q19xDone.slice (a:=151) (m:=25) (by decide +kernel)).cover
def z66 : Cubes := q20xInput
theorem z66Ok : Cover pMiddleOne .post 176 z66 :=
  q20xDone.cover
def z67 : Cubes := (q21xInput.drop 0)
theorem z67Ok : Cover pMiddleOne .post 81 z67 :=
  (q21xDone.slice (a:=0) (m:=81) (by decide +kernel)).cover
def z68 : Cubes := (q26xInput.drop 4)
theorem z68Ok : Cover pMiddleOne .post 12 z68 :=
  (q26xDone.slice (a:=4) (m:=12) (by decide +kernel)).cover
def z69 : Cubes := (q35xInput.drop 160)
theorem z69Ok : Cover pMiddleOne .post 112 z69 :=
  (q35xDone.slice (offset:=160) (m:=112) (by decide +kernel)).apply (z60Ok.routeTo (v:=(q35xLeft.drop 160)) (code:=0x0246024300e200e00240023d00d800d6023a023700ce00cc0234023100c400c2022e022b00ba00b80228022500b000ae0222021f00a600a4021c0219009c009a02160213009200900210020d00880086020a0207007e007c020402010074007201fe01fb006a006801f801f50060005e01f201ef0056005401ec01e9004c004a01e601e30040003e01e001c001dc003501d9002f02cf002a00280025002300220020001e001b00180013000b027802750274026e026c026902be02bb02b302b2026401cc02ab02a801c9025b02590255011f02520251029f029d024b024900f3) (by decide +kernel) (by decide +kernel)) (z60Ok.routeTo (v:=(q35xRight.drop 160)) (code:=0x00e900e600e300e100df00dc00d900d700d500d200cf00cd00cb00c800c500c300c100be00bb00b900b700b400b100af00ad00aa00a700a500a300a0009d009b0099009600930091008f008c0089008700850082007f007d007b0078007500730071006e006b0069006700640061005f005d005a0057005500530050004d004b004800440041003f003c01dd003802d0003201bf002c02cd00290026002402cc0021001f001c001a0014000c027902770276026f026d026a02c002bd02b502b401ce01cd025f02a901ca025c01c7025601220254025302a0029e024c024a0298) (by decide +kernel) (by decide +kernel))
def z70 : Cubes := (q39xInput.drop 166)
theorem z70Ok : Cover pMiddleOne .post 165 z70 :=
  (q39xDone.slice (offset:=166) (m:=165) (by decide +kernel)).apply (z60Ok.routeTo (v:=(q39xLeft.drop 166)) (code:=0x0245024402420241023f023e023c023b0239023802360235023302320230022f022d022c022a0229022702260224022302210220021e021d021b021a021802170215021402120211020f020e020c020b020902080206020502030202020001ff01fd01fc01fa01f901f701f601f401f301f101f001ee01ed01eb01ea01e801e701e501e401e201e101df01de01db01da01d801d702ce0016001501b901b601b201af01ac01a401a1019f019c01960195019302c8019102c7018e018d018a0189018601850182017e017602c50174017201710170016b02c201690167016602680165016401620161015e0159015802b902b801560266026501510150014f014e014d014c014b014a0147013f02ac013c013b013a01330131012e025a012c012b012a01280124012302a1011e011b011a01150110010a0108010501030101010000f900f800f600f500f2) (by decide +kernel) (by decide +kernel)) (z60Ok.routeTo (v:=(q39xRight.drop 166)) (code:=0x00e800e700e500e400de00dd00db00da00d400d300d100d000ca00c900c700c600c000bf00bd00bc00b600b500b300b200ac00ab00a900a800a200a1009f009e0098009700950094008e008d008b008a0084008300810080007a0079007700760070006f006d006c0066006500630062005c005b0059005800520051004f004e0047004600430042003b003a0037003600310030002b0019001701bb01b801b301b101ad01a502cb027b019d0198019702c9027a019401d60190018f018c018b0188018702c6017f017701d50175017302c402c3016c01d4016a016802c101d302bf02bc016302ba015f015b015a01d201d1015701d001cf0153015202b702b602b102b002af02ae02ad014001cb013d02aa02a702a60132012f01c8012d02a502a402a302a2012501c60120011d011c029c029b02480247010601c501c401c3029a00fa029900f700f4) (by decide +kernel) (by decide +kernel))
def z71 : Cubes := (q42xInput.drop 161)
theorem z71Ok : Cover pMiddleOne .post 84 z71 :=
  (q42xDone.slice (offset:=161) (m:=84) (by decide +kernel)).apply (z60Ok.routeTo (v:=(q42xLeft.drop 161)) (code:=0x0296029402920290028e028c028a02880286028402820280027e027c01c20049003d0034002d00270012000d000a000900080006000401bc01ba01b701b401a601a201a0019e02ca019b019a019901920272027001830180017c017a0178000002670160015d015c0154026202600148014501430141013501340258025701290127012601210118024f024d011601130111010e010b010200ff00fe00fd00fb00f000ee00ec00ea) (by decide +kernel) (by decide +kernel)) (z60Ok.routeTo (v:=(q42xRight.drop 161)) (code:=0x0297029502930291028f028d028b02890287028502830281027f027d02d101c1004500390033002e001d00110010000f000e0007000501bd01be000301b501a701b001ae01ab01aa01a901a8000201a30273027101840181017d017b01790001026b016f016e016d01550263026101490146014401420136013e025e025d013901380137013001190250024e011701140112010f010c010d01090107010400fc00f100ef00ed00eb) (by decide +kernel) (by decide +kernel))
def z72 : Cubes := z61.append 6 z62
theorem z72Ok : Cover pMiddleOne .post 182 z72 :=
  z61Ok.append z62Ok
def z73 : Cubes := z63.append 176 z64
theorem z73Ok : Cover pMiddleOne .post 301 z73 :=
  z63Ok.append z64Ok
def z74 : Cubes := z65.append 25 z66
theorem z74Ok : Cover pMiddleOne .post 201 z74 :=
  z65Ok.append z66Ok
def z75 : Cubes := z67.append 81 z68
theorem z75Ok : Cover pMiddleOne .post 93 z75 :=
  z67Ok.append z68Ok
def z76 : Cubes := z69.append 112 z70
theorem z76Ok : Cover pMiddleOne .post 277 z76 :=
  z69Ok.append z70Ok
def z77 : Cubes := z72.append 182 z73
theorem z77Ok : Cover pMiddleOne .post 483 z77 :=
  z72Ok.append z73Ok
def z78 : Cubes := z74.append 201 z75
theorem z78Ok : Cover pMiddleOne .post 294 z78 :=
  z74Ok.append z75Ok
def z79 : Cubes := z76.append 277 z71
theorem z79Ok : Cover pMiddleOne .post 361 z79 :=
  z76Ok.append z71Ok
def z80 : Cubes := z77.append 483 z78
theorem z80Ok : Cover pMiddleOne .post 777 z80 :=
  z77Ok.append z78Ok
def z81 : Cubes := z80.append 777 z79
theorem z81Ok : Cover pMiddleOne .post 1138 z81 :=
  z80Ok.append z79Ok
def z82 : Cubes := (q6xInput.drop 125)
theorem z82Ok : Cover pMiddleOne .post 51 z82 :=
  (q6xDone.slice (a:=125) (m:=51) (by decide +kernel)).cover
def z83 : Cubes := q7xInput
theorem z83Ok : Cover pMiddleOne .post 176 z83 :=
  q7xDone.cover
def z84 : Cubes := q8xInput
theorem z84Ok : Cover pMiddleOne .post 176 z84 :=
  q8xDone.cover
def z85 : Cubes := (q9xInput.drop 0)
theorem z85Ok : Cover pMiddleOne .post 43 z85 :=
  (q9xDone.slice (a:=0) (m:=43) (by decide +kernel)).cover
def z86 : Cubes := (q21xInput.drop 81)
theorem z86Ok : Cover pMiddleOne .post 95 z86 :=
  (q21xDone.slice (a:=81) (m:=95) (by decide +kernel)).cover
def z87 : Cubes := (q22xInput.drop 0)
theorem z87Ok : Cover pMiddleOne .post 125 z87 :=
  (q22xDone.slice (a:=0) (m:=125) (by decide +kernel)).cover
def z88 : Cubes := (q26xInput.drop 16)
theorem z88Ok : Cover pMiddleOne .post 16 z88 :=
  (q26xDone.slice (a:=16) (m:=16) (by decide +kernel)).cover
def z89 : Cubes := (q27xInput.drop 0)
theorem z89Ok : Cover pMiddleOne .post 11 z89 :=
  (q27xDone.slice (a:=0) (m:=11) (by decide +kernel)).cover
def z90 : Cubes := q29xInput
theorem z90Ok : Cover pMiddleOne .post 6 z90 :=
  q29xDone.cover
def z91 : Cubes := (q35xInput.drop 272)
theorem z91Ok : Cover pMiddleOne .post 206 z91 :=
  (q35xDone.slice (offset:=272) (m:=206) (by decide +kernel)).apply (z81Ok.routeTo (v:=(q35xLeft.drop 272)) (code:=0x01e0037501de01dc01da01d801d601d3037101d101cf01cd01cb01c901c701c4036d01c201c001be01bc01ba01b7036901b501b301b101af01ad01ab01a8036501a601a401a201a0019e019b036101990197019501930191018f018c035d018a0188018601840182017f0359017d017b017901770175017301700355016e016c016a01680166016303510161015f015d015b015901570154034d01520150014e014c014a01470349014501430141013f013d013b013803450136013401320130012e012b034101290127012501230121011f011c033d011a0118011601140112010f0339010d010b01090107010501030100033500fe00fc00fa00f800f600f300f100ef00ed00eb00e900e7045f00dd00db00d900d700d500d300d1032803d1030500c200bf00bc045c00b200a400a304570095008402e7003800300453045203c80022001f03c703c6044a03c30448044603ba044302a0029d03b903b7028f03b303b103ab03aa043f0278027703a803a703a4043d039a043b0439025b0398025104360435038d0433043102410388042c03840382038104230422) (by decide +kernel) (by decide +kernel)) (z81Ok.routeTo (v:=(q35xRight.drop 272)) (code:=0x01e10376047101dd01db01d901d701d40372047001d001ce01cc01ca01c801c5036e046f01c101bf01bd01bb01b8036a046e01b401b201b001ae01ac01a90366046d01a501a301a1019f019c0362046c01980196019401920190018d035e046b01890187018501830180035a046a017c017a017801760174017103560469016d016b016901670164035204680160015e015c015a01580155034e04670151014f014d014b0148034a0466014401420140013e013c013903460465013501330131012f012c0342046401280126012401220120011d033e046301190117011501130110033a0462010c010a01080106010401010336046100fd00fb00f900f700f4046000f000ee00ec00ea00e800e1045e00dc00da00d800d600d400d2032903d2045d00c300c000bd00b700b300a5045800980096008502eb0039003402df02d5044e0023002102ba02b902b302b20449044703bb04450444029f029802950442028e028a03ac04410440000d000c0276027502730272039b043c043a000b025a000a0250024f038e043404320009042f042d04290383021b020a0209) (by decide +kernel) (by decide +kernel))
def z92 : Cubes := (q39xInput.drop 331)
theorem z92Ok : Cover pMiddleOne .post 125 z92 :=
  (q39xDone.slice (offset:=331) (m:=125) (by decide +kernel)).apply (z81Ok.routeTo (v:=(q39xLeft.drop 331)) (code:=0x03780377037403730370036f036c036b03680367036403630360035f035c035b03580357035403530350034f034c034b03480347034403430340033f033c033b0338033703340332033000e3032e00de032a00cb032500c400b8032300b400a6009d0092008f008e008c008b00860081007c007a00770042003d02f102ef02ea02e30033002902d102cf02cd02ca02c902c602c502c302c202c1001d001c02b802ac02aa02a602a4029e0015029b029902860284031b02820280027e027b027a026c026a026802660437026202610248024502440007023d0232030c022f022c022b022702260216021302120210020f020001ff01fd01fc01f8) (by decide +kernel) (by decide +kernel)) (z81Ok.routeTo (v:=(q39xRight.drop 331)) (code:=0x01e201df01d501d201c601c301b901b601aa01a7019d019a018e018b0181017e0172016f016501620156015301490146013a0137012d012a011e011b0111010e010200ff00f500f200e400e500df00e000cc00cd00c500c600ba00b500b600a8009f0093009400910090008d00870082007d007b00780043003f02f302f002ec02e60037002c02d204510450044f02cb02c8044d044c02c4044b0020001e02bb02ad02ab02a902a502a10016029c029a02870285031c0283028103a9043e027c026d026b02690267039904380263038c04300246000802400310030d042e042b0385042a02280426037e04250424021103090379042101fe01f9) (by decide +kernel) (by decide +kernel))
def z93 : Cubes := (q42xInput.drop 245)
theorem z93Ok : Cover pMiddleOne .post 238 z93 :=
  (q42xDone.slice (offset:=245) (m:=238) (by decide +kernel)).apply (z81Ok.routeTo (v:=(q42xLeft.drop 245)) (code:=0x041b041a0417041604130412040f040e040b040a040704060403040203ff03fe03fb03fa03f703f603f303f203ef03ee03eb03ea03e703e603e303e203df03de03db03da03d703d6033100e203d3032d032c00cf00c800c70326032400c100be0304030300b900ad00a900a700a200a100a0009e009c009b009a03010097008a0088007e007900760075006d006b006a00690068006700660065005200510050004f004e004d004c004b004a0049004800470046004500440040003e003c02fb02f902f7045602f402f203d003cf02ed02e802e402e202e10031002f002d002a0027002602fd02d602d402d303cb02d003ca02ce03c902cc02c702c002bf02be0019001702bc02b602b403c402b0032203c002ae03be032003bc02a702a2001400130010028d028b03b20289031d03b0028803af03ae03ad027f027d0279000e027403a5027003a203a0026e039e0319039c03170264025f025e025c0393024e024d0313039203910390024c038f024b0312024a024902470243023e023b02390237038a023502330389030e02300386022d0229022500050003021d021c021a0219021803800217037f02150214020e0002020b02070205037c0203037a020101fa01f6000001f101f001ef01ee01ed01ec01eb01e901e701e501e3) (by decide +kernel) (by decide +kernel)) (z81Ok.routeTo (v:=(q42xRight.drop 245)) (code:=0x041d041c041904180415041404110410040d040c04090408040504040401040003fd03fc03f903f803f503f403f103f003ed03ec03e903e803e503e403e103e003dd03dc03d903d8033300e603d503d4032f00d000c900ce032b0327030700ca0306030800bb00ae00aa00ac00ab045b045a045900b100b000af0302009902ff0089007f008300800300006e006c00740073007200710070006f00640063006200610060005f005e005d005c005b005a005900580057005600550054005302fc02fa02f802f602f5003a0455045402ee02e902e50036003500320041002e002b0028003b02fe02e002de02dd03ce02dc03cd02db03cc02da02d902d802d700250024001802bd02b702b503c502b103c203c102af03bf032103bd02a802a3001b001a00120297029603b80294031f03b6029303b5031e03b40292029102900011028c03a6027103a303a1026f039f031a039d031802650260000f025d039702590258031603960395031502570394025603140255025402530252023f023c023a0238038b023602340311030f02310387022e022a02420006000402240223022202210428030b0220030a0427021f021e020d020c02080206037d0204037b020201fb01f7000101f20420041f01f5041e01f401f301ea01e801e601e4) (by decide +kernel) (by decide +kernel))
def z94 : Cubes := z82.append 51 z83
theorem z94Ok : Cover pMiddleOne .post 227 z94 :=
  z82Ok.append z83Ok
def z95 : Cubes := z84.append 176 z85
theorem z95Ok : Cover pMiddleOne .post 219 z95 :=
  z84Ok.append z85Ok
def z96 : Cubes := z86.append 95 z87
theorem z96Ok : Cover pMiddleOne .post 220 z96 :=
  z86Ok.append z87Ok
def z97 : Cubes := z88.append 16 z89
theorem z97Ok : Cover pMiddleOne .post 27 z97 :=
  z88Ok.append z89Ok
def z98 : Cubes := z90.append 6 z91
theorem z98Ok : Cover pMiddleOne .post 212 z98 :=
  z90Ok.append z91Ok
def z99 : Cubes := z92.append 125 z93
theorem z99Ok : Cover pMiddleOne .post 363 z99 :=
  z92Ok.append z93Ok
def z100 : Cubes := z94.append 227 z95
theorem z100Ok : Cover pMiddleOne .post 446 z100 :=
  z94Ok.append z95Ok
def z101 : Cubes := z96.append 220 z97
theorem z101Ok : Cover pMiddleOne .post 247 z101 :=
  z96Ok.append z97Ok
def z102 : Cubes := z98.append 212 z99
theorem z102Ok : Cover pMiddleOne .post 575 z102 :=
  z98Ok.append z99Ok
def z103 : Cubes := z100.append 446 z101
theorem z103Ok : Cover pMiddleOne .post 693 z103 :=
  z100Ok.append z101Ok
def z104 : Cubes := z103.append 693 z102
theorem z104Ok : Cover pMiddleOne .post 1268 z104 :=
  z103Ok.append z102Ok
def z105 : Cubes := (q9xInput.drop 43)
theorem z105Ok : Cover pMiddleOne .post 133 z105 :=
  (q9xDone.slice (a:=43) (m:=133) (by decide +kernel)).cover
def z106 : Cubes := (q10xInput.drop 0)
theorem z106Ok : Cover pMiddleOne .post 153 z106 :=
  (q10xDone.slice (a:=0) (m:=153) (by decide +kernel)).cover
def z107 : Cubes := (q22xInput.drop 125)
theorem z107Ok : Cover pMiddleOne .post 51 z107 :=
  (q22xDone.slice (a:=125) (m:=51) (by decide +kernel)).cover
def z108 : Cubes := (q23xInput.drop 0)
theorem z108Ok : Cover pMiddleOne .post 39 z108 :=
  (q23xDone.slice (a:=0) (m:=39) (by decide +kernel)).cover
def z109 : Cubes := (q27xInput.drop 11)
theorem z109Ok : Cover pMiddleOne .post 2 z109 :=
  (q27xDone.slice (a:=11) (m:=2) (by decide +kernel)).cover
def z110 : Cubes := (q35xInput.drop 478)
theorem z110Ok : Cover pMiddleOne .post 34 z110 :=
  (q35xDone.slice (offset:=478) (m:=34) (by decide +kernel)).apply (z104Ok.routeTo (v:=(q35xLeft.drop 478)) (code:=0x043b02c50439039d043704340431042f0398039703940231042504240422041f041e038f041c041a041804150414038a020902b801ff040e029a01e102b501ce01c701be) (by decide +kernel) (by decide +kernel)) (z104Ok.routeTo (v:=(q35xRight.drop 478)) (code:=0x043f043d043a039e0438043604330432042e042c0395042a042602220423042103920390038e041b041904170416038b0413029b0411040f02b601e201d001cf01c801bf) (by decide +kernel) (by decide +kernel))
def z111 : Cubes := (q36xInput.drop 0)
theorem z111Ok : Cover pMiddleOne .post 179 z111 :=
  (q36xDone.slice (offset:=0) (m:=179) (by decide +kernel)).apply (z104Ok.routeTo (v:=(q36xLeft.drop 0)) (code:=0x04f2038504f0037e01b001ae02b404ee037604ec036f01a0019e02b304ea036704e803600190018e02b204e6035804e403510180017e02b104e2034904e003420170016e02b004de033a04dc03330160015e02af04da032b04d803240150014e02ae04d6031c04d403150140013e02ad013904d2030d012f04d00307012a012802ac03e004ce03de04cc030004ca03dc04c903da02f702ab04c1010b02f403d704c004bf04be010102f204bd04bb04b700ea03d200e500dc04b300d800cf04b200c700c500c002a402aa00ac00a900a600a300960091008a0087008404ad0074007300710298029504a504a3049b049804930490048e03c7048904870052004a004804810480047f03c2047c047b047a03c003be02e803bc03ba03b90471046d046c046a046903b402e102e003b200320461045e045d045b045a03ac03ab02d603a903a702cf02ce04510450044e044d03a4044a02cd03a203a0029d02c6044404420440043c) (by decide +kernel) (by decide +kernel)) (z104Ok.routeTo (v:=(q36xRight.drop 0)) (code:=0x04f3038604f1037f01b101af037a04ef037704ed037001a1019f036b04eb036804e903610191018f035c04e7035904e503520181017f034d04e3034a04e103430171016f033e04df033b04dd03340161015f032f04db032c04d903250151014f032004d7031d04d503160141013f0311013a04d3030e013004d10308012b0129030301250122011f04cd0301011a01190118011502f804c2010c010d03d9010a010901060103010403d6010004bc02a900ef03d300e600e000db00d900d300ce00cb00c900c102a504af00b100ae00aa00a500990095008f008c0088008304a7007500720299029704a604a4049e049a04940492049103c8048a04880486004d0049029f02850284047e0282047d028103c10478047903bf03bd03bb027a046f046e0276046b03b50468046703b30464026b0460045f0269045c03ad0459045803aa03a80453025f025c0452025b044f03a5044c044b03a303a1029e024a024904450441043e) (by decide +kernel) (by decide +kernel))
def z112 : Cubes := (q39xInput.drop 456)
theorem z112Ok : Cover pMiddleOne .post 56 z112 :=
  (q39xDone.slice (offset:=456) (m:=56) (by decide +kernel)).apply (z104Ok.routeTo (v:=(q39xLeft.drop 456)) (code:=0x002b0029026c02670265026302d40262026102600257025502cb0253025202510250024e0019001800160247024302c30241023b023802350396022e022d022a0229000e0223021e021c02190217020a02050204041201fd01fb01f901f8000401f101f001ef01ee01e901e801de01dc) (by decide +kernel) (by decide +kernel)) (z104Ok.routeTo (v:=(q39xRight.drop 456)) (code:=0x002d002a046202680266026402d50457045604550258025602cc0254044904480447024f001b001a00170443024402c402420430042d042b02c004290230022c0010000f04270420041d021a0218020b0208020603890410040d040c040b0005040904080407040601eb01ea01df01dd) (by decide +kernel) (by decide +kernel))
def z113 : Cubes := (q40xInput.drop 0)
theorem z113Ok : Cover pMiddleOne .post 182 z113 :=
  (q40xDone.slice (offset:=0) (m:=182) (by decide +kernel)).apply (z104Ok.routeTo (v:=(q40xLeft.drop 0)) (code:=0x01bb038803870384038301b503810380037d037c01ab037903780375037401a503720371036e036d019b036a036903660365019503630362035f035e018b035b035a035703560185035403530350034f017b034c034b0348034701750345034403410340016b033d033c0339033801650336033503320331015b032e032d032a032901550327032603230322014b031f031e031b031a01450318031703140313013b0310030f030c030b0131030904cf0306030501240302011e04cb02ff02fe04c804c704c604c502f6010f04ba04b904b800f300f100ec04b500eb00e703d400de00da00d100cd00ca00c600c204b102a600b600b200ad00a800a4009d00980094008d008b008604ae007f04ac007b04ab007a04aa04a9007604a802a102930064006204a1049d006004990290028e028c028a0055005403c603c5028703c40051004e0482004b0046027f027d027c027b04740473027902740272027102de0270026f026e0031002e002c) (by decide +kernel) (by decide +kernel)) (z104Ok.routeTo (v:=(q40xRight.drop 0)) (code:=0x01bd01bc01ba01b901b801b701b601b401b301b201ad01ac01aa01a901a801a701a601a401a301a2019d019c019a0199019801970196019401930192018d018c018a0189018801870186018401830182017d017c017a0179017801770176017401730172016d016c016a0169016801670166016401630162015d015c015a0159015801570156015401530152014d014c014a0149014801470146014401430142013d013c01380137013601340132012e012d012c012601210120011d011c011b01170116011401130112011000ff00fe00fd00f500f400f000ee00ed00e900e800e100dd00d400d000cc00c800c400c300bf00b700b500b000ab00a700a0009c00970090008e00890085008200810080007e007c007d00790078007702a202940065006304a2049f0061049c0291028f028d048f028b0289048d02ed028802ec00530050004f004c00470280027e04770476047503b7047202750273046602df046503b103af0463002f0030) (by decide +kernel) (by decide +kernel))
def z114 : Cubes := (q42xInput.drop 483)
theorem z114Ok : Cover pMiddleOne .post 29 z114 :=
  (q42xDone.slice (offset:=483) (m:=29) (by decide +kernel)).apply (z104Ok.routeTo (v:=(q42xLeft.drop 483)) (code:=0x020702b9029c000601fe01fc01fa01f7000201f401f201ed01ec01e701e301e001db01d701d501d301d201d1000001ca01c901c601c201c101c0) (by decide +kernel) (by decide +kernel)) (z104Ok.routeTo (v:=(q42xRight.drop 483)) (code:=0x021602ba000d00070203020202010200000301f501f3040a01f602b701e601e501e401d801d601d401da01d9000101cd01cc01cb01c501c401c3) (by decide +kernel) (by decide +kernel))
def z115 : Cubes := (q43xInput.drop 0)
theorem z115Ok : Cover pMiddleOne .post 154 z115 :=
  (q43xDone.slice (offset:=0) (m:=154) (by decide +kernel)).apply (z104Ok.routeTo (v:=(q43xLeft.drop 0)) (code:=0x04040402037b040003fe036c03fc03fa035d03f803f6034e03f403f2033f03f003ee033003ec03ea032103e803e6031203e4013303e20304012303df03db02f904c404c302f5010e0105010202f103d500f800f700f600f202ef00e300d600d500d203cd03cc03cb04b002a802a702a300b900b800b400b300af00a1009e009a0092006a00690068006702960066005e005c005a00580056048c048b02eb0485048403c304830045003f003e003d028302e9003c003b003900370470027702e4003502e2003302dd02dc03b0002402d90023026a02d8002202d70020001e02d2001c025d02d00259039f04460015001202c8001102c7024802460245039b0435023c039902390236023302320393022f022b000c022102bd0220021f021d0391021b000a0008021402bb02120210020e020c038c) (by decide +kernel) (by decide +kernel)) (z104Ok.routeTo (v:=(q43xRight.drop 0)) (code:=0x040504030382040103ff037303fd03fb036403f903f7035503f503f3034603f103ef033703ed03eb032803e903e7031903e5013503e3030a012703e103dd02fa02fd02fc02fb01110108010703d802f300fc00fb00fa00f902f000e400d700e200df03cf02ee03ce03d103d004b404b600be00bd00bc00bb00ba00a2009f009b00930070006f006e006d006c006b005f005d005b00590057029204a003ca0497049603c9049502a0004400430042028602ea00410040003a003803b6027802e5003602e3003402e702e603b8002703ae0026026d02db002502da0021001f02d3001d025e02d1025a03a604540028001402ca001302c9024d024c024b02c2039a023d02c1023a023702340240039c023f023e0428022802bf02270226022502be0224000b0009021502bc02130211020f020d038d) (by decide +kernel) (by decide +kernel))
def z116 : Cubes := z105.append 133 z106
theorem z116Ok : Cover pMiddleOne .post 286 z116 :=
  z105Ok.append z106Ok
def z117 : Cubes := z107.append 51 z108
theorem z117Ok : Cover pMiddleOne .post 90 z117 :=
  z107Ok.append z108Ok
def z118 : Cubes := z109.append 2 z110
theorem z118Ok : Cover pMiddleOne .post 36 z118 :=
  z109Ok.append z110Ok
def z119 : Cubes := z111.append 179 z112
theorem z119Ok : Cover pMiddleOne .post 235 z119 :=
  z111Ok.append z112Ok
def z120 : Cubes := z113.append 182 z114
theorem z120Ok : Cover pMiddleOne .post 211 z120 :=
  z113Ok.append z114Ok
def z121 : Cubes := z116.append 286 z117
theorem z121Ok : Cover pMiddleOne .post 376 z121 :=
  z116Ok.append z117Ok
def z122 : Cubes := z118.append 36 z119
theorem z122Ok : Cover pMiddleOne .post 271 z122 :=
  z118Ok.append z119Ok
def z123 : Cubes := z120.append 211 z115
theorem z123Ok : Cover pMiddleOne .post 365 z123 :=
  z120Ok.append z115Ok
def z124 : Cubes := z121.append 376 z122
theorem z124Ok : Cover pMiddleOne .post 647 z124 :=
  z121Ok.append z122Ok
def z125 : Cubes := z124.append 647 z123
theorem z125Ok : Cover pMiddleOne .post 1012 z125 :=
  z124Ok.append z123Ok
def z126 : Cubes := (q10xInput.drop 153)
theorem z126Ok : Cover pMiddleOne .post 23 z126 :=
  (q10xDone.slice (a:=153) (m:=23) (by decide +kernel)).cover
def z127 : Cubes := q11xInput
theorem z127Ok : Cover pMiddleOne .post 176 z127 :=
  q11xDone.cover
def z128 : Cubes := (q12xInput.drop 0)
theorem z128Ok : Cover pMiddleOne .post 63 z128 :=
  (q12xDone.slice (a:=0) (m:=63) (by decide +kernel)).cover
def z129 : Cubes := (q23xInput.drop 39)
theorem z129Ok : Cover pMiddleOne .post 13 z129 :=
  (q23xDone.slice (a:=39) (m:=13) (by decide +kernel)).cover
def z130 : Cubes := (q27xInput.drop 13)
theorem z130Ok : Cover pMiddleOne .post 1 z130 :=
  (q27xDone.slice (a:=13) (m:=1) (by decide +kernel)).cover
def z131 : Cubes := (q36xInput.drop 179)
theorem z131Ok : Cover pMiddleOne .post 202 z131 :=
  (q36xDone.slice (offset:=179) (m:=202) (by decide +kernel)).apply (z125Ok.routeTo (v:=(q36xLeft.drop 179)) (code:=0x033b0336011c024a02480331032c011a02430241032703220118023c023a031d03180116023502330313030e0114022e022c0309030401120227022502ff02fa01100220021e02f502f0010e02190217010c02eb021603da02e602130210020e02e203d700fe02e102e0020a00fc020900f300f200ec02db03d400e8020403d2020300e402d700e000d403ce00ce01f802d400c700bf00b803c802d101f603c701f500ac00a900a703c6009a009600940092009003c503c4008c03c301ed03c103c003be02c401ea03bb03ba03b903b70073006d006902be02bd02bc02bb02b502b402b102b001df006003b203af03ad02ad02ab03ac03ab03aa02a302a103a6029b029901cd039f039e039c0296039802910395028f01b702880286038d0284038a038903870282038503820381027c037e0275027301a1037c037a03790271037601960195026d036c0269036b0266018f018e03670366018a026001880360035e0184025d018201810355016602580257016102550253034d0251017f024f017d017c017b0340033e033d01250122011e0178) (by decide +kernel) (by decide +kernel)) (z125Ok.routeTo (v:=(q36xRight.drop 179)) (code:=0x033c0337011d03f102490332032d011b03ee024203280323011903eb023b031e0319011703e802340314030f011503e5022d030a0305011303e20226030002fb011103df021f02f602f1010f03dc0218010d02ec010a010802e7010603d8020f010401000101020c00ff03d600fd02df00f600f400f002dc03d500e902da03d303d100e600e300e100d700d200cf03cd02d500c900c200bd00b700b602d202d002cd00b100ae00aa00a600a0009c0097009800930091008e008f008d02c803c202c503bf03bd03bc0080007d007a03b800760072006c03b603b503b403b302b702b602b202b302af0062005f005c005a03ae02ac00590056005102a402a203a7029c029a03a000480046039d02970040003f03970290038e0289028700380037038b038c01b602830033038303840380037f02760274037d002d002b037b03780377037503740373036e036d02680267036a02640369016f0364026103620361016e035a025e035700180356016702590016001102560254034e0252034c02500345034403420341033f012701260123011f0179) (by decide +kernel) (by decide +kernel))
def z132 : Cubes := (q40xInput.drop 182)
theorem z132Ok : Cover pMiddleOne .post 93 z132 :=
  (q40xDone.slice (offset:=182) (m:=93) (by decide +kernel)).apply (z125Ok.routeTo (v:=(q40xLeft.drop 182)) (code:=0x01090105010200fa00f500ed00ea00e500d500d002d603cc00bc00bb03cb03c902d300ad00a800a1009b009500850081007c007902c20077006701e403b001db01d902a501d503a801d301d003a303a101cb01ca039901c701c601c303960392039101bd01bc01b9038f017701b301b201af0386017501a801a701a4002c019f0173019d019a0171037201700192018d018b0187016c0185016a0169025a0351034f01580157034a014f014d014901430141013e013600060003) (by decide +kernel) (by decide +kernel)) (z125Ok.routeTo (v:=(q40xRight.drop 182)) (code:=0x010b0107010300fb00f700ef00eb00e700d800d100cd00cc00c000be00ba00b903ca00b000ab00a2009f009900860082007f007b02c30078006801e503b101dc01da02a601d603a901d403a503a403a201cc039b039a01c901c801c401c00394039301bf01be01ba0390038801b501b401b00034017601aa01a901a5002f01a00174019e019b01720194037101930368018c035f016d0186025f03590180001203500159034b017e03480347034603430142013f013700070004) (by decide +kernel) (by decide +kernel))
def z133 : Cubes := (q43xInput.drop 154)
theorem z133Ok : Cover pMiddleOne .post 211 z133 :=
  (q43xDone.slice (offset:=154) (m:=211) (by decide +kernel)).apply (z125Ok.routeTo (v:=(q43xLeft.drop 154)) (code:=0x03f2024c0335024b0334033303ef0245032b0244032a032903ec023e0321023d0320031f03e90237031702360316031503e60230030d022f030c030b03e30229030302280302030103e0022202f9022102f802f703dd021b02ef021a02ee02ed03d9021202e5021102e402e3020b00f100ee0206020502d902d800db00da00d900d600d301fd03cf01fc01fb01fa01f900c500c400c300c100b200af00a500a3009d02ca01f002c901ef01ee02c702c601ec01eb008700840083007e00740070006e006a02ba01e301e202b901e102b801e00061005e005d005b005700540052004f02a0029f029e01d2029d01d101cf01ce0298004900470045004400430041003d003b01bb028e01b8028d028c028b028a00360035003101ab01a6027b01a3027a027901a2027802770272002e00290027026c0370026b026a036f01910190002200210020001f001d001b035d035c035b016b018303580019025b0165001400130010015f015e015d015c015b015a000d000c014e014c014b014a01480147014601450140000a013801350134013301320008012f012c012a012901280121012000020000) (by decide +kernel) (by decide +kernel)) (z125Ok.routeTo (v:=(q43xRight.drop 154)) (code:=0x03f3024e033a024d0339033803f0024703300246032f032e03ed02400326023f0325032403ea0239031c0238031b031a03e70232031202310311031003e4022b0308022a0307030603e1022402fe022302fd02fc03de021d02f4021c02f302f203db021502ea021402e902e8020d00f900f80208020702de02dd00dc00df00de00dd00e201fe03d002020201020001ff00c600cb00ca00c800b500b400b300a4009e02cc01f302cb01f201f102cf02ce01f401f7008b008a0089008800750071006f006b02c101e901e802c001e702bf01e60066006500640063005800550053005002aa02a902a801d802a701d701de01dd02ae004e004d004c004b004a0042003e003c01c5029501c201c1029402930292003a0039003201ac01b1028101ae0280027f01ad027e027d02850030002a0028019c02700199026f026e019801970026002500240023001e001c026303650262036301890265001a025c0168001500170160035401640353016303520162000f000e015601550154015301520151034901500144000b0139013d013c013b013a000901310130012e012d012b0124017a00050001) (by decide +kernel) (by decide +kernel))
def z134 : Cubes := z126.append 23 z127
theorem z134Ok : Cover pMiddleOne .post 199 z134 :=
  z126Ok.append z127Ok
def z135 : Cubes := z128.append 63 z129
theorem z135Ok : Cover pMiddleOne .post 76 z135 :=
  z128Ok.append z129Ok
def z136 : Cubes := z130.append 1 z131
theorem z136Ok : Cover pMiddleOne .post 203 z136 :=
  z130Ok.append z131Ok
def z137 : Cubes := z132.append 93 z133
theorem z137Ok : Cover pMiddleOne .post 304 z137 :=
  z132Ok.append z133Ok
def z138 : Cubes := z134.append 199 z135
theorem z138Ok : Cover pMiddleOne .post 275 z138 :=
  z134Ok.append z135Ok
def z139 : Cubes := z136.append 203 z137
theorem z139Ok : Cover pMiddleOne .post 507 z139 :=
  z136Ok.append z137Ok
def z140 : Cubes := z138.append 275 z139
theorem z140Ok : Cover pMiddleOne .post 782 z140 :=
  z138Ok.append z139Ok
def z141 : Cubes := (q12xInput.drop 63)
theorem z141Ok : Cover pMiddleOne .post 113 z141 :=
  (q12xDone.slice (a:=63) (m:=113) (by decide +kernel)).cover
def z142 : Cubes := (q13xInput.drop 0)
theorem z142Ok : Cover pMiddleOne .post 90 z142 :=
  (q13xDone.slice (a:=0) (m:=90) (by decide +kernel)).cover
def z143 : Cubes := (q23xInput.drop 52)
theorem z143Ok : Cover pMiddleOne .post 1 z143 :=
  (q23xDone.slice (a:=52) (m:=1) (by decide +kernel)).cover
def z144 : Cubes := (q24xInput.drop 0)
theorem z144Ok : Cover pMiddleOne .post 5 z144 :=
  (q24xDone.slice (a:=0) (m:=5) (by decide +kernel)).cover
def z145 : Cubes := (q27xInput.drop 14)
theorem z145Ok : Cover pMiddleOne .post 4 z145 :=
  (q27xDone.slice (a:=14) (m:=4) (by decide +kernel)).cover
def z146 : Cubes := (q36xInput.drop 381)
theorem z146Ok : Cover pMiddleOne .post 131 z146 :=
  (q36xDone.slice (offset:=381) (m:=131) (by decide +kernel)).apply (z140Ok.routeTo (v:=(q36xLeft.drop 381)) (code:=0x00cd00cc00c901bd02e802e401bb00c400c300c001b802e202de01b6023a00b6023902dc02d801ae023800aa01ab01aa0237023601a501a402d501a301a2023402d1019d0091008e008902d0008002cf02cd02c802c70197022f00760073006b00670064006102c3022a005a005802c0004e02bf02be02bd02b802b6017a02b202b002ae02ac02a702a5016e016c02a402a302a102a0029f029d029b0299029702150213015b0291028f028d028c0289028702060285028402830282027e027c027b02790142002b02720270026f02650264012a025f01eb025c02590258011f02510250011d011c0247011b011a0243024001190116023d01df011501de023b000200000114) (by decide +kernel) (by decide +kernel)) (z140Ok.routeTo (v:=(q36xRight.drop 381)) (code:=0x00ce00cf00cb00ca02e902e501bc00c500c600c200c102e302df01b700bc00b800b702dd02d901af00ae00ac00ab01ac00a600a200a1009e009b02d602d4023502d2019e00930090008b00860083007f007d02ca02c902310230007a0075006f006a006900660062022b005e005b00570055004f0050004c02ba02b702b4004802b1004202ad02ab02a802a6016d0040003e02a2003c003a029e029c015e029a02980214029400370290028e0031028b028a028802860030002f002c0280027f027d027a027801fc027402730271026702660262002500240023025b025a012002530252024d024c02480246024502440241023f010a023e0108000800060004000300010113) (by decide +kernel) (by decide +kernel))
def z147 : Cubes := (q37xInput.drop 0)
theorem z147Ok : Cover pMiddleOne .post 42 z147 :=
  (q37xDone.slice (offset:=0) (m:=42) (by decide +kernel)).apply (z140Ok.routeTo (v:=(q37xLeft.drop 0)) (code:=0x0103010200ff01db030c030801d900fa00f900f601d60306030201d400f100f000ed01d1030002fc01cf00e800e700e401cc02fa02f601ca00df00de00db01c702f402f001c500d600d500d201c202ee02ea01c0) (by decide +kernel) (by decide +kernel)) (z140Ok.routeTo (v:=(q37xRight.drop 0)) (code:=0x0104010501010100030d030901da00fb00fc00f800f70307030301d500f200f300ef00ee030102fd01d000e900ea00e600e502fb02f701cb00e000e100dd00dc02f502f101c600d700d800d400d302ef02eb01c1) (by decide +kernel) (by decide +kernel))
def z148 : Cubes := (q40xInput.drop 275)
theorem z148Ok : Cover pMiddleOne .post 92 z148 :=
  (q40xDone.slice (offset:=275) (m:=92) (by decide +kernel)).apply (z140Ok.routeTo (v:=(q40xLeft.drop 275)) (code:=0x030b030a0305030402ff02fe02f902f802f302f202ed02ec02e702e602e102e000ba02db02da00b100af01a800a800a4009f009c01a10097009400920082007e02cc019600780074006d02c5006502c402c20192022c0190005d00590054004d0184018002bc02b9017c0047022300450041017402a9003d016800390162029502920036015901550151014e014b014902810144014101fb0276013b013901370134012e01ed026101280125025601e9024e001301170106) (by decide +kernel) (by decide +kernel)) (z140Ok.routeTo (v:=(q40xRight.drop 275)) (code:=0x00fe00fd00f500f400ec00eb00e300e200da00d900d100d000c800c700bf00be00bb00b500b400b200b002d700a900a500a0009d02d300990096009500840081007c02c6007b00770070006c006800630060022d022e0191005f005c0056005101860181018202bb02b50049022400460043017502aa003f0169003b0163029602930038015a01560152014f014c0201014701450277013f002a013c026e01380135012f026300270129025d02570121024f00140118023c) (by decide +kernel) (by decide +kernel))
def z149 : Cubes := (q43xInput.drop 365)
theorem z149Ok : Cover pMiddleOne .post 126 z149 :=
  (q43xDone.slice (offset:=365) (m:=126) (by decide +kernel)).apply (z140Ok.routeTo (v:=(q43xLeft.drop 365)) (code:=0x01dc01d701d201cd01c801c301be01b900b901b201b101b000ad01a900a301a0019f009800880087008502ce0232019902cb01980071006e019300520227022601880187022501850183017f017e017d017b021f004402af017301720171021e0170021d016f021901610218021701600216015f015d015c00340032020c0154020b020a0209020801530207002d0148020001ff01fe014601fd0143027501f7013a01f601f501f40029002802690268012d01f101f001ef012c01ee012b025e012401ea012301220020001f001d001c001b01e6001a01e501e40018024a02490110010f01e0001600120011010d000d000c000b000a010900070005) (by decide +kernel) (by decide +kernel)) (z140Ok.routeTo (v:=(q43xRight.drop 365)) (code:=0x01dd01d801d301ce01c901c401bf01ba00bd01b501b401b300b301ad00a701a701a6009a008d008c008a008f0233019c019b019a007200790194005302c10229018c018b0228018a0189018f018e018d0195004b004a02b30222017901780221017702200176021c0167021b01660165021a0164016b016a003500330212015802110210020f020e0157020d002e014d020502040203014a02020150014001fa013e01f9013d01f8026d026c026b026a013301f3013201f201310130013600260127026001ec012600220021001e0255025401e8011201e7011e001901e301e2024b011101e10017010e001502420010010c000f000e010b00090107) (by decide +kernel) (by decide +kernel))
def z150 : Cubes := z141.append 113 z142
theorem z150Ok : Cover pMiddleOne .post 203 z150 :=
  z141Ok.append z142Ok
def z151 : Cubes := z143.append 1 z144
theorem z151Ok : Cover pMiddleOne .post 6 z151 :=
  z143Ok.append z144Ok
def z152 : Cubes := z145.append 4 z146
theorem z152Ok : Cover pMiddleOne .post 135 z152 :=
  z145Ok.append z146Ok
def z153 : Cubes := z147.append 42 z148
theorem z153Ok : Cover pMiddleOne .post 134 z153 :=
  z147Ok.append z148Ok
def z154 : Cubes := z150.append 203 z151
theorem z154Ok : Cover pMiddleOne .post 209 z154 :=
  z150Ok.append z151Ok
def z155 : Cubes := z152.append 135 z153
theorem z155Ok : Cover pMiddleOne .post 269 z155 :=
  z152Ok.append z153Ok
def z156 : Cubes := z154.append 209 z155
theorem z156Ok : Cover pMiddleOne .post 478 z156 :=
  z154Ok.append z155Ok
def z157 : Cubes := z156.append 478 z149
theorem z157Ok : Cover pMiddleOne .post 604 z157 :=
  z156Ok.append z149Ok
def z158 : Cubes := (q13xInput.drop 90)
theorem z158Ok : Cover pMiddleOne .post 86 z158 :=
  (q13xDone.slice (a:=90) (m:=86) (by decide +kernel)).cover
def z159 : Cubes := (q14xInput.drop 0)
theorem z159Ok : Cover pMiddleOne .post 50 z159 :=
  (q14xDone.slice (a:=0) (m:=50) (by decide +kernel)).cover
def z160 : Cubes := (q23xInput.drop 53)
theorem z160Ok : Cover pMiddleOne .post 1 z160 :=
  (q23xDone.slice (a:=53) (m:=1) (by decide +kernel)).cover
def z161 : Cubes := (q24xInput.drop 5)
theorem z161Ok : Cover pMiddleOne .post 7 z161 :=
  (q24xDone.slice (a:=5) (m:=7) (by decide +kernel)).cover
def z162 : Cubes := (q27xInput.drop 18)
theorem z162Ok : Cover pMiddleOne .post 2 z162 :=
  (q27xDone.slice (a:=18) (m:=2) (by decide +kernel)).cover
def z163 : Cubes := (q37xInput.drop 42)
theorem z163Ok : Cover pMiddleOne .post 150 z163 :=
  (q37xDone.slice (offset:=42) (m:=150) (by decide +kernel)).apply (z157Ok.routeTo (v:=(q37xLeft.drop 42)) (code:=0x00c900c70180025b017f01dc017b00c100bf0179025a017801da017400b900b701720259017101d8016d00b100af016b0258016a01d6016600a900a701640257016301d4015f00a1009f015d0256015c01d201580099009701560255015501d001510091008f014f0254014e01ce014a008201cd007e0148025101cb0144006e01c90143014201c701c6024d013b0136004a0047024a01c1003e003b003802480131024402430242003102400124023f01b40238023701ac011901a602310230022b022901a30110010f010d010c022602240222010a0105019d01040102021b02190217021600fc00fb00fa02120210020f00f500f4020b0209020802030201020000ee018901fb01f900e801f101f001ec00e200e100de018301e300dc00da00d9018200d800d700d600d5) (by decide +kernel) (by decide +kernel)) (z157Ok.routeTo (v:=(q37xRight.drop 42)) (code:=0x00ca00c800c5018100c301dd017c00c200c000bd017a00bb01db017500ba00b800b5017300b301d9016e00b200b000ad016c00ab01d7016700aa00a800a5016500a301d5016000a200a0009d015e009b01d30159009a009800950157009301d1015200920090008d0150008b01cf014b00840081007f0253025201cc01450070006d01ca024f0067005e005901c40137004e00490046004500420040003c003702470246024501bd0033003201b701b601b5023c023901ad0233002e002f0232022f022c022a00d0002d00cf002c0228022702250223019e002b002a00ce021d021c021a021800cd00260025021402130211020e0022020d020c020a02050204020201fd018a01fc01fa018601f501f201ed01e900e300df01e501e401e0000a000901de00d2000800cc00d1) (by decide +kernel) (by decide +kernel))
def z164 : Cubes := (q40xInput.drop 367)
theorem z164Ok : Cover pMiddleOne .post 79 z164 :=
  (q40xDone.slice (offset:=367) (m:=79) (by decide +kernel)).apply (z157Ok.routeTo (v:=(q40xLeft.drop 367)) (code:=0x00c4017d00bc017600b4016f00ac016800a40161009c015a00940153008c014c0089008600830146007c007a007500730071006b014000680063005f005b005801c5013c0139024b0051004d004c0048003a0249012d01bc0125023d023a02350234022d011301080220021f00ff00270215002300f80020001c00f2001a0206001800ef00e9018701f300e6018500e40014001101ea01e601e101df0006) (by decide +kernel) (by decide +kernel)) (z157Ok.routeTo (v:=(q40xRight.drop 367)) (code:=0x00c6017e00be017700b6017000ae016900a60162009e015b00960154008e014d008a008700850250007d007b007600740072006c0141006900640060005d005a0057013d013a024c0053004f0050004b003d0039012e012c0126011e023b0236011a022e01140109022100290100002800d4002400f90021001d00f3001b0207001900f000ea01f801f400e701ef00e50015001201eb01e701e200cb0007) (by decide +kernel) (by decide +kernel))
def z165 : Cubes := (q43xInput.drop 491)
theorem z165Ok : Cover pMiddleOne .post 21 z165 :=
  (q43xDone.slice (offset:=491) (m:=21) (by decide +kernel)).apply (z157Ok.routeTo (v:=(q43xLeft.drop 491)) (code:=0x001e01910190018c01ff01fe018b00ec00eb001700160010000f00d3000c000b018400db000400010000) (by decide +kernel) (by decide +kernel)) (z157Ok.routeTo (v:=(q43xRight.drop 491)) (code:=0x001f01930192018d00f1018f018e018800ed01f701f6001301ee01e8000e000d00e000dd000500030002) (by decide +kernel) (by decide +kernel))
def z166 : Cubes := (q44xInput.drop 0)
theorem z166Ok : Cover pMiddleOne .post 52 z166 :=
  (q44xDone.slice (offset:=0) (m:=52) (by decide +kernel)).apply (z157Ok.routeTo (v:=(q44xLeft.drop 0)) (code:=0x008001470077006f00620061005c013e013801c3005400520041003f013201bf01be0130012f0034024101b9012801b8012701af023e011f01ae011d011c01ab01aa011b01a901a5011601a4011501a0019f010b01070106021e019a01010196019500f700f60194) (by decide +kernel) (by decide +kernel)) (z157Ok.routeTo (v:=(q44xRight.drop 0)) (code:=0x0088014900780079006a00650066013f024e01c80056005500440043013301c201c0013501340036003501bb012a01ba0129003001b1012201b00121012001b3012301b2012b01a8011801a7011701a201a1010e01120111019c019b01030198019700fe00fd0199) (by decide +kernel) (by decide +kernel))
def z167 : Cubes := z158.append 86 z159
theorem z167Ok : Cover pMiddleOne .post 136 z167 :=
  z158Ok.append z159Ok
def z168 : Cubes := z160.append 1 z161
theorem z168Ok : Cover pMiddleOne .post 8 z168 :=
  z160Ok.append z161Ok
def z169 : Cubes := z162.append 2 z163
theorem z169Ok : Cover pMiddleOne .post 152 z169 :=
  z162Ok.append z163Ok
def z170 : Cubes := z164.append 79 z165
theorem z170Ok : Cover pMiddleOne .post 100 z170 :=
  z164Ok.append z165Ok
def z171 : Cubes := z167.append 136 z168
theorem z171Ok : Cover pMiddleOne .post 144 z171 :=
  z167Ok.append z168Ok
def z172 : Cubes := z169.append 152 z170
theorem z172Ok : Cover pMiddleOne .post 252 z172 :=
  z169Ok.append z170Ok
def z173 : Cubes := z171.append 144 z172
theorem z173Ok : Cover pMiddleOne .post 396 z173 :=
  z171Ok.append z172Ok
def z174 : Cubes := z173.append 396 z166
theorem z174Ok : Cover pMiddleOne .post 448 z174 :=
  z173Ok.append z166Ok
def z175 : Cubes := (q14xInput.drop 50)
theorem z175Ok : Cover pMiddleOne .post 105 z175 :=
  (q14xDone.slice (a:=50) (m:=105) (by decide +kernel)).cover
def z176 : Cubes := (q24xInput.drop 12)
theorem z176Ok : Cover pMiddleOne .post 5 z176 :=
  (q24xDone.slice (a:=12) (m:=5) (by decide +kernel)).cover
def z177 : Cubes := (q25xInput.drop 0)
theorem z177Ok : Cover pMiddleOne .post 4 z177 :=
  (q25xDone.slice (a:=0) (m:=4) (by decide +kernel)).cover
def z178 : Cubes := (q27xInput.drop 20)
theorem z178Ok : Cover pMiddleOne .post 2 z178 :=
  (q27xDone.slice (a:=20) (m:=2) (by decide +kernel)).cover
def z179 : Cubes := (q37xInput.drop 192)
theorem z179Ok : Cover pMiddleOne .post 105 z179 :=
  (q37xDone.slice (offset:=192) (m:=105) (by decide +kernel)).apply (z174Ok.routeTo (v:=(q37xLeft.drop 192)) (code:=0x01270126017601210120011f0174011a0119011801720113011201110170010c010b010a016e010501040103016c00fe00fd00fc016a00f700f600f5016800f001660041016500ef00ee00ed00e900370162016101bd0160015f015e00e8015d00230020001e01b900e2015600e00152015100df00de01b300db00da00d900d801ae01ad00d300d201a901a7014a01a501a401a201a10148019f00cb00c900c8019b01990145019600c000bc00bb0141019100b8013e018f00ae0189018800a600a2012f017e009c009b0099017a00960092) (by decide +kernel) (by decide +kernel)) (z174Ok.routeTo (v:=(q37xRight.drop 192)) (code:=0x0085008200810122007e007b007a011b00770074007301140070006d006c010d00690066006501060062005f005e00ff005b0058005700f800540051005000f1004b00440042003f016401bf00ea003a00380036003300310030002f002e01bc015a002201bb001c015801570153001b001a01b4015000170018001601b2014e01b001af001501ac01ab01aa01a8008f001401a601a3014901a0019d008e001300ca019c019a019801970142008d008c01930192008b0190018c018a01370185013301300089017b012b009a012a01290090) (by decide +kernel) (by decide +kernel))
def z180 : Cubes := (q40xInput.drop 446)
theorem z180Ok : Cover pMiddleOne .post 66 z180 :=
  (q40xDone.slice (offset:=446) (m:=66) (by decide +kernel)).apply (z174Ok.routeTo (v:=(q40xLeft.drop 446)) (code:=0x016f006a00670108016d006300600101016b005c005900fa01690055005200f30167004e004c00460043003d00eb0163003b003400e6002c002a00270026002401ba001d015501b601b500d5014c00d000cd014700c600c400c200be019400b6013f00b0018d00ab0138013600a8018601830134018100a10131017f012c009d017c0177) (by decide +kernel) (by decide +kernel)) (z174Ok.routeTo (v:=(q40xRight.drop 446)) (code:=0x010e006b0068010901070064006101020100005d005a00fb00f90056005300f400f2004f004d00470045003e00ec01be003c003500e7002d002b0028002900250021001f01b801b7001900d600d400d100ce019e00c70012001100bf019500b7001000b1018e00ac000d000c00a9018700a400a30182013200a00180009f009e017d0178) (by decide +kernel) (by decide +kernel))
def z181 : Cubes := (q41xInput.drop 0)
theorem z181Ok : Cover pMiddleOne .post 15 z181 :=
  (q41xDone.slice (offset:=0) (m:=15) (by decide +kernel)).apply (z174Ok.routeTo (v:=(q41xLeft.drop 0)) (code:=0x0086008301240175007f007c011d017300780075011601710071006e010f) (by decide +kernel) (by decide +kernel)) (z174Ok.routeTo (v:=(q41xRight.drop 0)) (code:=0x00870084012501230080007d011e011c00790076011701150072006f0110) (by decide +kernel) (by decide +kernel))
def z182 : Cubes := (q44xInput.drop 52)
theorem z182Ok : Cover pMiddleOne .post 38 z182 :=
  (q44xDone.slice (offset:=52) (m:=38) (by decide +kernel)).apply (z174Ok.routeTo (v:=(q44xLeft.drop 52)) (code:=0x004800400032015900e300e10154014d01b100d700cc014600c100bd014300b9013d00b200af013c000e018b013a00a70135000a0184008a012d009100970093012800080005000400010000) (by decide +kernel) (by decide +kernel)) (z174Ok.routeTo (v:=(q44xRight.drop 52)) (code:=0x0049004a0039015b00e400e5015c014f00dd00dc00cf014b00c300c5014400ba00b400b300b50140000f013b00ad00aa0139000b00a50009012e008800980095009401790007000600030002) (by decide +kernel) (by decide +kernel))
def z183 : Cubes := z175.append 105 z176
theorem z183Ok : Cover pMiddleOne .post 110 z183 :=
  z175Ok.append z176Ok
def z184 : Cubes := z177.append 4 z178
theorem z184Ok : Cover pMiddleOne .post 6 z184 :=
  z177Ok.append z178Ok
def z185 : Cubes := z179.append 105 z180
theorem z185Ok : Cover pMiddleOne .post 171 z185 :=
  z179Ok.append z180Ok
def z186 : Cubes := z181.append 15 z182
theorem z186Ok : Cover pMiddleOne .post 53 z186 :=
  z181Ok.append z182Ok
def z187 : Cubes := z183.append 110 z184
theorem z187Ok : Cover pMiddleOne .post 116 z187 :=
  z183Ok.append z184Ok
def z188 : Cubes := z185.append 171 z186
theorem z188Ok : Cover pMiddleOne .post 224 z188 :=
  z185Ok.append z186Ok
def z189 : Cubes := z187.append 116 z188
theorem z189Ok : Cover pMiddleOne .post 340 z189 :=
  z187Ok.append z188Ok
def z190 : Cubes := (q14xInput.drop 155)
theorem z190Ok : Cover pMiddleOne .post 21 z190 :=
  (q14xDone.slice (a:=155) (m:=21) (by decide +kernel)).cover
def z191 : Cubes := (q15xInput.drop 0)
theorem z191Ok : Cover pMiddleOne .post 67 z191 :=
  (q15xDone.slice (a:=0) (m:=67) (by decide +kernel)).cover
def z192 : Cubes := (q24xInput.drop 17)
theorem z192Ok : Cover pMiddleOne .post 1 z192 :=
  (q24xDone.slice (a:=17) (m:=1) (by decide +kernel)).cover
def z193 : Cubes := (q25xInput.drop 4)
theorem z193Ok : Cover pMiddleOne .post 4 z193 :=
  (q25xDone.slice (a:=4) (m:=4) (by decide +kernel)).cover
def z194 : Cubes := (q27xInput.drop 22)
theorem z194Ok : Cover pMiddleOne .post 3 z194 :=
  (q27xDone.slice (a:=22) (m:=3) (by decide +kernel)).cover
def z195 : Cubes := (q37xInput.drop 297)
theorem z195Ok : Cover pMiddleOne .post 44 z195 :=
  (q37xDone.slice (offset:=297) (m:=44) (by decide +kernel)).apply (z189Ok.routeTo (v:=(q37xLeft.drop 297)) (code:=0x012c00d9012800d5012400d1012000cd011c00c9011800c5011400c1011000bd001e010d010c00170153010b010a00bb010900b60151010200ac00a900a600fa00a1014b008f00870080007d007c007b00df007700760074) (by decide +kernel) (by decide +kernel)) (z189Ok.routeTo (v:=(q37xRight.drop 297)) (code:=0x0061012a00590126005101220049011e0041011a00390116003101120025010e0020001f001d0018001600150014001301520107000c000b000a00fd00fb006d006c014c014800f000ec00e700e500e200e0006901360072) (by decide +kernel) (by decide +kernel))
def z196 : Cubes := (q41xInput.drop 15)
theorem z196Ok : Cover pMiddleOne .post 99 z196 :=
  (q41xDone.slice (offset:=15) (m:=99) (by decide +kernel)).apply (z189Ok.routeTo (v:=(q41xLeft.drop 15)) (code:=0x006700640063012d00db012b0070005f005c005b012900d70127005700540053012500d30123006e004f004c004b012100cf011f004700440043011d00cb011b003f003c003b011900c70117003700340033011500c30113002f002d002b00280027011100bf010f00230021001b001900b801080106000d010500ae0008015000a8014d00a400a2009f009d009c00f90004009900970002009400920090008d008b00890145008401420140013f013d013b013a00e6013800e300e100de00780075013300dd) (by decide +kernel) (by decide +kernel)) (z189Ok.routeTo (v:=(q41xRight.drop 15)) (code:=0x006800650066006200dc00da00710060005d005e005a00d800d6005800550056005200d400d2006f0050004d004e004a00d000ce004800450046004200cc00ca0040003d003e003a00c800c6003800350036003200c400c20030002e002c0029002a002600c000be00240022001c001a00b900b70010000f000e00af000900aa014f014e00a500a300a0009e014a009b0005009a00980003009500930149008e008c01470146014401430141006b013e013c00730139006a00e40137007a0079013501340132) (by decide +kernel) (by decide +kernel))
def z197 : Cubes := (q44xInput.drop 90)
theorem z197Ok : Cover pMiddleOne .post 27 z197 :=
  (q44xDone.slice (offset:=90) (m:=27) (by decide +kernel)).apply (z189Ok.routeTo (v:=(q44xLeft.drop 90)) (code:=0x00ba001100b200b100b000ff00ab00fe00a700fc0006009100f600f5000000f2008800f100850082008100ed00e9007e00e8012f012e) (by decide +kernel) (by decide +kernel)) (z189Ok.routeTo (v:=(q44xRight.drop 90)) (code:=0x00bc001200b500b400b301030101010000ad01040007009600f700f8000100f3008a00f4008600ee008300ef00ea007f00eb01310130) (by decide +kernel) (by decide +kernel))
def z198 : Cubes := z190.append 21 z191
theorem z198Ok : Cover pMiddleOne .post 88 z198 :=
  z190Ok.append z191Ok
def z199 : Cubes := z192.append 1 z193
theorem z199Ok : Cover pMiddleOne .post 5 z199 :=
  z192Ok.append z193Ok
def z200 : Cubes := z194.append 3 z195
theorem z200Ok : Cover pMiddleOne .post 47 z200 :=
  z194Ok.append z195Ok
def z201 : Cubes := z196.append 99 z197
theorem z201Ok : Cover pMiddleOne .post 126 z201 :=
  z196Ok.append z197Ok
def z202 : Cubes := z198.append 88 z199
theorem z202Ok : Cover pMiddleOne .post 93 z202 :=
  z198Ok.append z199Ok
def z203 : Cubes := z200.append 47 z201
theorem z203Ok : Cover pMiddleOne .post 173 z203 :=
  z200Ok.append z201Ok
def z204 : Cubes := z202.append 93 z203
theorem z204Ok : Cover pMiddleOne .post 266 z204 :=
  z202Ok.append z203Ok
def z205 : Cubes := (q15xInput.drop 67)
theorem z205Ok : Cover pMiddleOne .post 60 z205 :=
  (q15xDone.slice (a:=67) (m:=60) (by decide +kernel)).cover
def z206 : Cubes := (q24xInput.drop 18)
theorem z206Ok : Cover pMiddleOne .post 6 z206 :=
  (q24xDone.slice (a:=18) (m:=6) (by decide +kernel)).cover
def z207 : Cubes := (q25xInput.drop 8)
theorem z207Ok : Cover pMiddleOne .post 40 z207 :=
  (q25xDone.slice (a:=8) (m:=40) (by decide +kernel)).cover
def z208 : Cubes := (q27xInput.drop 25)
theorem z208Ok : Cover pMiddleOne .post 1 z208 :=
  (q27xDone.slice (a:=25) (m:=1) (by decide +kernel)).cover
def z209 : Cubes := (q37xInput.drop 341)
theorem z209Ok : Cover pMiddleOne .post 27 z209 :=
  (q37xDone.slice (offset:=341) (m:=27) (by decide +kernel)).apply (z204Ok.routeTo (v:=(q37xLeft.drop 341)) (code:=0x008a00880086008400820080007e00c2001400c1007c00ba00b7000700720071010300af006d00690066006500640063008f008e0060) (by decide +kernel) (by decide +kernel)) (z204Ok.routeTo (v:=(q37xRight.drop 341)) (code:=0x00e900e200dc00d500cf00c900c300170016001500bb000d000b000800b500b30104010200ad00fc00960094009200910090005e005d) (by decide +kernel) (by decide +kernel))
def z210 : Cubes := (q41xInput.drop 114)
theorem z210Ok : Cover pMiddleOne .post 77 z210 :=
  (q41xDone.slice (offset:=114) (m:=77) (by decide +kernel)).apply (z204Ok.routeTo (v:=(q41xLeft.drop 114)) (code:=0x00560053005200ee00ec00eb00ea005b004e004b004a00e700e500e400e300460043004200e100df00de00dd003e003b003a00da00d800d700d600360033003200d400d200d100d0002e002c002a0027002600ce00cc00cb00ca0020001d001c00c800c600c500c400180011001000c000be00bd00bc0009010900b601060070006f0100006c006b00a800a600a300fd00f800f400f1006100ef) (by decide +kernel) (by decide +kernel)) (z204Ok.routeTo (v:=(q41xRight.drop 114)) (code:=0x0057005400550051005000ed008b005c004f004c004d0049004800e600890047004400450041004000e00087003f003c003d0039003800d900850037003400350031003000d30083002f002d002b002800290025002400cd00810022001e001f001b001a00c7007f001900120013000f000e00bf007d000a007400730107000300b0010100ff0002006a0001005800fe00f900f500f2006200f0) (by decide +kernel) (by decide +kernel))
def z211 : Cubes := (q44xInput.drop 117)
theorem z211Ok : Cover pMiddleOne .post 29 z211 :=
  (q44xDone.slice (offset:=117) (m:=29) (by decide +kernel)).apply (z204Ok.routeTo (v:=(q44xLeft.drop 117)) (code:=0x005a0059002100b800780077007600750005000400b2006e00ae00aa00a900a200a100a0000000fa009d00f6009a00990067005f00f30093008c) (by decide +kernel) (by decide +kernel)) (z204Ok.routeTo (v:=(q44xRight.drop 117)) (code:=0x00e800db0023000c00b9007b007a00790006010800b4010500b100ac00ab00a500a400a700fb009f009e00f7009b009c0068009800970095008d) (by decide +kernel) (by decide +kernel))
def z212 : Cubes := z205.append 60 z206
theorem z212Ok : Cover pMiddleOne .post 66 z212 :=
  z205Ok.append z206Ok
def z213 : Cubes := z207.append 40 z208
theorem z213Ok : Cover pMiddleOne .post 41 z213 :=
  z207Ok.append z208Ok
def z214 : Cubes := z209.append 27 z210
theorem z214Ok : Cover pMiddleOne .post 104 z214 :=
  z209Ok.append z210Ok
def z215 : Cubes := z212.append 66 z213
theorem z215Ok : Cover pMiddleOne .post 107 z215 :=
  z212Ok.append z213Ok
def z216 : Cubes := z214.append 104 z211
theorem z216Ok : Cover pMiddleOne .post 133 z216 :=
  z214Ok.append z211Ok
def z217 : Cubes := z215.append 107 z216
theorem z217Ok : Cover pMiddleOne .post 240 z217 :=
  z215Ok.append z216Ok
def z218 : Cubes := (q15xInput.drop 127)
theorem z218Ok : Cover pMiddleOne .post 5 z218 :=
  (q15xDone.slice (a:=127) (m:=5) (by decide +kernel)).cover
def z219 : Cubes := (q24xInput.drop 24)
theorem z219Ok : Cover pMiddleOne .post 3 z219 :=
  (q24xDone.slice (a:=24) (m:=3) (by decide +kernel)).cover
def z220 : Cubes := (q25xInput.drop 48)
theorem z220Ok : Cover pMiddleOne .post 5 z220 :=
  (q25xDone.slice (a:=48) (m:=5) (by decide +kernel)).cover
def z221 : Cubes := (q27xInput.drop 26)
theorem z221Ok : Cover pMiddleOne .post 3 z221 :=
  (q27xDone.slice (a:=26) (m:=3) (by decide +kernel)).cover
def z222 : Cubes := (q37xInput.drop 368)
theorem z222Ok : Cover pMiddleOne .post 50 z222 :=
  (q37xDone.slice (offset:=368) (m:=50) (by decide +kernel)).apply (z217Ok.routeTo (v:=(q37xLeft.drop 368)) (code:=0x0066006500620061005f003b00cd008500590056003400c500840050004d002d002800c300be00830047002600b70082001f001a00b500b000810015001000ac00a7008000a0007f0005007d0099007b00eb007800770073007200d7007100d30086006b) (by decide +kernel) (by decide +kernel)) (z217Ok.routeTo (v:=(q37xRight.drop 368)) (code:=0x00680069006700640063005e00ce00cc00ef005a005500c600c400530051004c002c002900bf00bd00ee004600b800b60043001e001b00b100af00ad0014001100a800a600a1009f00070006009a009800ec00970095009100de00d80088003d003c006a) (by decide +kernel) (by decide +kernel))
def z223 : Cubes := (q41xInput.drop 191)
theorem z223Ok : Cover pMiddleOne .post 54 z223 :=
  (q41xDone.slice (offset:=191) (m:=54) (by decide +kernel)).apply (z217Ok.routeTo (v:=(q41xLeft.drop 191)) (code:=0x005d0038003700d200d000cf005800540031003000ca00c800c7004f004b002a00c100c0004900450023002200bc00ba00b90042001c00b300b20016001200aa00a9000d000900ed00a500a300a2009e009c009b00e9009600e600e500e300e100df00dd00db00d900d500d4) (by decide +kernel) (by decide +kernel)) (z217Ok.routeTo (v:=(q41xRight.drop 191)) (code:=0x00600039003a0036003500d1005b005700320033002f002e00c90052004e002b002700c2004a0048002400250021002000bb0044001d001900b400180013000f00ab000e000b000c000a000800a400410004009d00ea00e8004000e700e400e200e0003f00dc00da00d6003e) (by decide +kernel) (by decide +kernel))
def z224 : Cubes := (q44xInput.drop 146)
theorem z224Ok : Cover pMiddleOne .post 16 z224 :=
  (q44xDone.slice (offset:=146) (m:=16) (by decide +kernel)).apply (z217Ok.routeTo (v:=(q44xLeft.drop 146)) (code:=0x005c0017007c000200790000009200750074008f008c008b0089006f006d006c) (by decide +kernel) (by decide +kernel)) (z217Ok.routeTo (v:=(q44xRight.drop 146)) (code:=0x00cb00ae007e0003007a00010093007600940090008d008e008a0070006e0087) (by decide +kernel) (by decide +kernel))
def z225 : Cubes := z218.append 5 z219
theorem z225Ok : Cover pMiddleOne .post 8 z225 :=
  z218Ok.append z219Ok
def z226 : Cubes := z220.append 5 z221
theorem z226Ok : Cover pMiddleOne .post 8 z226 :=
  z220Ok.append z221Ok
def z227 : Cubes := z222.append 50 z223
theorem z227Ok : Cover pMiddleOne .post 104 z227 :=
  z222Ok.append z223Ok
def z228 : Cubes := z225.append 8 z226
theorem z228Ok : Cover pMiddleOne .post 16 z228 :=
  z225Ok.append z226Ok
def z229 : Cubes := z227.append 104 z224
theorem z229Ok : Cover pMiddleOne .post 120 z229 :=
  z227Ok.append z224Ok
def z230 : Cubes := z228.append 16 z229
theorem z230Ok : Cover pMiddleOne .post 136 z230 :=
  z228Ok.append z229Ok
def z231 : Cubes := (q15xInput.drop 132)
theorem z231Ok : Cover pMiddleOne .post 2 z231 :=
  (q15xDone.slice (a:=132) (m:=2) (by decide +kernel)).cover
def z232 : Cubes := (q24xInput.drop 27)
theorem z232Ok : Cover pMiddleOne .post 5 z232 :=
  (q24xDone.slice (a:=27) (m:=5) (by decide +kernel)).cover
def z233 : Cubes := (q25xInput.drop 53)
theorem z233Ok : Cover pMiddleOne .post 6 z233 :=
  (q25xDone.slice (a:=53) (m:=6) (by decide +kernel)).cover
def z234 : Cubes := (q27xInput.drop 29)
theorem z234Ok : Cover pMiddleOne .post 1 z234 :=
  (q27xDone.slice (a:=29) (m:=1) (by decide +kernel)).cover
def z235 : Cubes := (q28xInput.drop 0)
theorem z235Ok : Cover pMiddleOne .post 1 z235 :=
  (q28xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z236 : Cubes := q30xInput
theorem z236Ok : Cover pMiddleOne .post 1 z236 :=
  q30xDone.cover
def z237 : Cubes := (q37xInput.drop 418)
theorem z237Ok : Cover pMiddleOne .post 34 z237 :=
  (q37xDone.slice (offset:=418) (m:=34) (by decide +kernel)).apply (z230Ok.routeTo (v:=(q37xLeft.drop 418)) (code:=0x0072003a006b00350033003200680066002e005f002a0029005d005b002500590057002000530051001e001d004e001a0017004a0016001500140013007a007900780010) (by decide +kernel) (by decide +kernel)) (z230Ok.routeTo (v:=(q37xRight.drop 418)) (code:=0x0073003b006c0036000b006a00690067002f0060002b0008005e005c0026005a0058002100540052001f0001004f001b004c004b0049007c007b00430042000e0005000d) (by decide +kernel) (by decide +kernel))
def z238 : Cubes := (q41xInput.drop 245)
theorem z238Ok : Cover pMiddleOne .post 30 z238 :=
  (q41xDone.slice (offset:=245) (m:=30) (by decide +kernel)).apply (z230Ok.routeTo (v:=(q41xLeft.drop 245)) (code:=0x003f003e003c00750074003900710037006e006d003400300065002c0062006100270024002200030055008500840019004d0081007f007e007d0046) (by decide +kernel) (by decide +kernel)) (z230Ok.routeTo (v:=(q41xRight.drop 245)) (code:=0x00400041003d00770076000c008700380070006f000a00310009002d0064006300280086002300040056001c00000083001800820080000f00070006) (by decide +kernel) (by decide +kernel))
def z239 : Cubes := (q44xInput.drop 162)
theorem z239Ok : Cover pMiddleOne .post 4 z239 :=
  (q44xDone.slice (offset:=162) (m:=4) (by decide +kernel)).apply (z230Ok.routeTo (v:=(q44xLeft.drop 162)) (code:=0x0002004700440011) (by decide +kernel) (by decide +kernel)) (z230Ok.routeTo (v:=(q44xRight.drop 162)) (code:=0x0050004800450012) (by decide +kernel) (by decide +kernel))
def z240 : Cubes := z231.append 2 z232
theorem z240Ok : Cover pMiddleOne .post 7 z240 :=
  z231Ok.append z232Ok
def z241 : Cubes := z233.append 6 z234
theorem z241Ok : Cover pMiddleOne .post 7 z241 :=
  z233Ok.append z234Ok
def z242 : Cubes := z235.append 1 z236
theorem z242Ok : Cover pMiddleOne .post 2 z242 :=
  z235Ok.append z236Ok
def z243 : Cubes := z237.append 34 z238
theorem z243Ok : Cover pMiddleOne .post 64 z243 :=
  z237Ok.append z238Ok
def z244 : Cubes := z240.append 7 z241
theorem z244Ok : Cover pMiddleOne .post 14 z244 :=
  z240Ok.append z241Ok
def z245 : Cubes := z242.append 2 z243
theorem z245Ok : Cover pMiddleOne .post 66 z245 :=
  z242Ok.append z243Ok
def z246 : Cubes := z244.append 14 z245
theorem z246Ok : Cover pMiddleOne .post 80 z246 :=
  z244Ok.append z245Ok
def z247 : Cubes := z246.append 80 z239
theorem z247Ok : Cover pMiddleOne .post 84 z247 :=
  z246Ok.append z239Ok
def z248 : Cubes := (q15xInput.drop 134)
theorem z248Ok : Cover pMiddleOne .post 3 z248 :=
  (q15xDone.slice (a:=134) (m:=3) (by decide +kernel)).cover
def z249 : Cubes := (q24xInput.drop 32)
theorem z249Ok : Cover pMiddleOne .post 4 z249 :=
  (q24xDone.slice (a:=32) (m:=4) (by decide +kernel)).cover
def z250 : Cubes := (q25xInput.drop 59)
theorem z250Ok : Cover pMiddleOne .post 1 z250 :=
  (q25xDone.slice (a:=59) (m:=1) (by decide +kernel)).cover
def z251 : Cubes := (q27xInput.drop 30)
theorem z251Ok : Cover pMiddleOne .post 1 z251 :=
  (q27xDone.slice (a:=30) (m:=1) (by decide +kernel)).cover
def z252 : Cubes := (q28xInput.drop 1)
theorem z252Ok : Cover pMiddleOne .post 1 z252 :=
  (q28xDone.slice (a:=1) (m:=1) (by decide +kernel)).cover
def z253 : Cubes := (q37xInput.drop 452)
theorem z253Ok : Cover pMiddleOne .post 27 z253 :=
  (q37xDone.slice (offset:=452) (m:=27) (by decide +kernel)).apply (z247Ok.routeTo (v:=(q37xLeft.drop 452)) (code:=0x004f004d004b0030004a00480046002e004500290042004000270023003e0020001f001d001a00190017001600150014001300500010) (by decide +kernel) (by decide +kernel)) (z247Ok.routeTo (v:=(q37xRight.drop 452)) (code:=0x000c004e004c0031000f00490047002f000e002a004300410028002400010021003b001e001b00370035005200510005000400030002) (by decide +kernel) (by decide +kernel))
def z254 : Cubes := (q41xInput.drop 275)
theorem z254Ok : Cover pMiddleOne .post 11 z254 :=
  (q41xDone.slice (offset:=275) (m:=11) (by decide +kernel)).apply (z247Ok.routeTo (v:=(q41xLeft.drop 275)) (code:=0x000a002c004400080026003f003d003c0053003a0038) (by decide +kernel) (by decide +kernel)) (z247Ok.routeTo (v:=(q41xRight.drop 275)) (code:=0x000b002d002b000900070025002200000006001c0039) (by decide +kernel) (by decide +kernel))
def z255 : Cubes := (q44xInput.drop 166)
theorem z255Ok : Cover pMiddleOne .post 4 z255 :=
  (q44xDone.slice (offset:=166) (m:=4) (by decide +kernel)).apply (z247Ok.routeTo (v:=(q44xLeft.drop 166)) (code:=0x00360033000d0011) (by decide +kernel) (by decide +kernel)) (z247Ok.routeTo (v:=(q44xRight.drop 166)) (code:=0x0018003400320012) (by decide +kernel) (by decide +kernel))
def z256 : Cubes := z248.append 3 z249
theorem z256Ok : Cover pMiddleOne .post 7 z256 :=
  z248Ok.append z249Ok
def z257 : Cubes := z250.append 1 z251
theorem z257Ok : Cover pMiddleOne .post 2 z257 :=
  z250Ok.append z251Ok
def z258 : Cubes := z252.append 1 z253
theorem z258Ok : Cover pMiddleOne .post 28 z258 :=
  z252Ok.append z253Ok
def z259 : Cubes := z254.append 11 z255
theorem z259Ok : Cover pMiddleOne .post 15 z259 :=
  z254Ok.append z255Ok
def z260 : Cubes := z256.append 7 z257
theorem z260Ok : Cover pMiddleOne .post 9 z260 :=
  z256Ok.append z257Ok
def z261 : Cubes := z258.append 28 z259
theorem z261Ok : Cover pMiddleOne .post 43 z261 :=
  z258Ok.append z259Ok
def z262 : Cubes := z260.append 9 z261
theorem z262Ok : Cover pMiddleOne .post 52 z262 :=
  z260Ok.append z261Ok
def z263 : Cubes := (q24xInput.drop 36)
theorem z263Ok : Cover pMiddleOne .post 7 z263 :=
  (q24xDone.slice (a:=36) (m:=7) (by decide +kernel)).cover
def z264 : Cubes := (q25xInput.drop 60)
theorem z264Ok : Cover pMiddleOne .post 1 z264 :=
  (q25xDone.slice (a:=60) (m:=1) (by decide +kernel)).cover
def z265 : Cubes := (q28xInput.drop 2)
theorem z265Ok : Cover pMiddleOne .post 2 z265 :=
  (q28xDone.slice (a:=2) (m:=2) (by decide +kernel)).cover
def z266 : Cubes := (q37xInput.drop 479)
theorem z266Ok : Cover pMiddleOne .post 15 z266 :=
  (q37xDone.slice (offset:=479) (m:=15) (by decide +kernel)).apply (z262Ok.routeTo (v:=(q37xLeft.drop 479)) (code:=0x0021001d001b0018001700150013001200110010000f000e0030000b000a) (by decide +kernel) (by decide +kernel)) (z262Ok.routeTo (v:=(q37xRight.drop 479)) (code:=0x0022001e002d0019002a0029001400260025003300320031000500040003) (by decide +kernel) (by decide +kernel))
def z267 : Cubes := (q41xInput.drop 286)
theorem z267Ok : Cover pMiddleOne .post 8 z267 :=
  (q41xDone.slice (offset:=286) (m:=8) (by decide +kernel)).apply (z262Ok.routeTo (v:=(q41xLeft.drop 286)) (code:=0x002f0023001f002e001a002b00160028) (by decide +kernel) (by decide +kernel)) (z262Ok.routeTo (v:=(q41xRight.drop 286)) (code:=0x000900240020001c002c000700020006) (by decide +kernel) (by decide +kernel))
def z268 : Cubes := (q44xInput.drop 170)
theorem z268Ok : Cover pMiddleOne .post 3 z268 :=
  (q44xDone.slice (offset:=170) (m:=3) (by decide +kernel)).apply (z262Ok.routeTo (v:=(q44xLeft.drop 170)) (code:=0x00010008000c) (by decide +kernel) (by decide +kernel)) (z262Ok.routeTo (v:=(q44xRight.drop 170)) (code:=0x00270000000d) (by decide +kernel) (by decide +kernel))
def z269 : Cubes := z263.append 7 z264
theorem z269Ok : Cover pMiddleOne .post 8 z269 :=
  z263Ok.append z264Ok
def z270 : Cubes := z265.append 2 z266
theorem z270Ok : Cover pMiddleOne .post 17 z270 :=
  z265Ok.append z266Ok
def z271 : Cubes := z267.append 8 z268
theorem z271Ok : Cover pMiddleOne .post 11 z271 :=
  z267Ok.append z268Ok
def z272 : Cubes := z269.append 8 z270
theorem z272Ok : Cover pMiddleOne .post 25 z272 :=
  z269Ok.append z270Ok
def z273 : Cubes := z272.append 25 z271
theorem z273Ok : Cover pMiddleOne .post 36 z273 :=
  z272Ok.append z271Ok
def z274 : Cubes := (q24xInput.drop 43)
theorem z274Ok : Cover pMiddleOne .post 11 z274 :=
  (q24xDone.slice (a:=43) (m:=11) (by decide +kernel)).cover
def z275 : Cubes := (q25xInput.drop 61)
theorem z275Ok : Cover pMiddleOne .post 1 z275 :=
  (q25xDone.slice (a:=61) (m:=1) (by decide +kernel)).cover
def z276 : Cubes := (q28xInput.drop 4)
theorem z276Ok : Cover pMiddleOne .post 2 z276 :=
  (q28xDone.slice (a:=4) (m:=2) (by decide +kernel)).cover
def z277 : Cubes := (q37xInput.drop 494)
theorem z277Ok : Cover pMiddleOne .post 16 z277 :=
  (q37xDone.slice (offset:=494) (m:=16) (by decide +kernel)).apply (z273Ok.routeTo (v:=(q37xLeft.drop 494)) (code:=0x001800170016001500140013001200110010000f000e000d0021000c000b000a) (by decide +kernel) (by decide +kernel)) (z273Ok.routeTo (v:=(q37xRight.drop 494)) (code:=0x001f001e001d001c001b001a0019002300220006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z278 : Cubes := (q41xInput.drop 294)
theorem z278Ok : Cover pMiddleOne .post 2 z278 :=
  (q41xDone.slice (offset:=294) (m:=2) (by decide +kernel)).apply (z273Ok.routeTo (v:=(q41xLeft.drop 294)) (code:=0x00200007) (by decide +kernel) (by decide +kernel)) (z273Ok.routeTo (v:=(q41xRight.drop 294)) (code:=0x00090008) (by decide +kernel) (by decide +kernel))
def z279 : Cubes := z274.append 11 z275
theorem z279Ok : Cover pMiddleOne .post 12 z279 :=
  z274Ok.append z275Ok
def z280 : Cubes := z276.append 2 z277
theorem z280Ok : Cover pMiddleOne .post 18 z280 :=
  z276Ok.append z277Ok
def z281 : Cubes := z279.append 12 z280
theorem z281Ok : Cover pMiddleOne .post 30 z281 :=
  z279Ok.append z280Ok
def z282 : Cubes := z281.append 30 z278
theorem z282Ok : Cover pMiddleOne .post 32 z282 :=
  z281Ok.append z278Ok
def z283 : Cubes := (q24xInput.drop 54)
theorem z283Ok : Cover pMiddleOne .post 11 z283 :=
  (q24xDone.slice (a:=54) (m:=11) (by decide +kernel)).cover
def z284 : Cubes := (q28xInput.drop 6)
theorem z284Ok : Cover pMiddleOne .post 5 z284 :=
  (q28xDone.slice (a:=6) (m:=5) (by decide +kernel)).cover
def z285 : Cubes := (q37xInput.drop 510)
theorem z285Ok : Cover pMiddleOne .post 2 z285 :=
  (q37xDone.slice (offset:=510) (m:=2) (by decide +kernel)).apply (z282Ok.routeTo (v:=(q37xLeft.drop 510)) (code:=0x000f000e) (by decide +kernel) (by decide +kernel)) (z282Ok.routeTo (v:=(q37xRight.drop 510)) (code:=0x00010000) (by decide +kernel) (by decide +kernel))
def z286 : Cubes := (q38xInput.drop 0)
theorem z286Ok : Cover pMiddleOne .post 14 z286 :=
  (q38xDone.slice (offset:=0) (m:=14) (by decide +kernel)).apply (z282Ok.routeTo (v:=(q38xLeft.drop 0)) (code:=0x001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z282Ok.routeTo (v:=(q38xRight.drop 0)) (code:=0x001f001e000b000d000c000a00090008000700060005000400030002) (by decide +kernel) (by decide +kernel))
def z287 : Cubes := z283.append 11 z284
theorem z287Ok : Cover pMiddleOne .post 16 z287 :=
  z283Ok.append z284Ok
def z288 : Cubes := z285.append 2 z286
theorem z288Ok : Cover pMiddleOne .post 16 z288 :=
  z285Ok.append z286Ok
def z289 : Cubes := z287.append 16 z288
theorem z289Ok : Cover pMiddleOne .post 32 z289 :=
  z287Ok.append z288Ok
def z290 : Cubes := (q38xInput.drop 14)
theorem z290Ok : Cover pMiddleOne .post 16 z290 :=
  (q38xDone.slice (offset:=14) (m:=16) (by decide +kernel)).apply (z289Ok.routeTo (v:=(q38xLeft.drop 14)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z289Ok.routeTo (v:=(q38xRight.drop 14)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z291 : Cubes := (q44xInput.drop 173)
theorem z291Ok : Cover pMiddleOne .post 8 z291 :=
  (q44xDone.slice (offset:=173) (m:=8) (by decide +kernel)).apply (z290Ok.routeTo (v:=(q44xLeft.drop 173)) (code:=0x000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z290Ok.routeTo (v:=(q44xRight.drop 173)) (code:=0x000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z292 : Cubes := (q44xInput.drop 181)
theorem z292Ok : Cover pMiddleOne .post 4 z292 :=
  (q44xDone.slice (offset:=181) (m:=4) (by decide +kernel)).apply (z291Ok.routeTo (v:=(q44xLeft.drop 181)) (code:=0x0006000400020000) (by decide +kernel) (by decide +kernel)) (z291Ok.routeTo (v:=(q44xRight.drop 181)) (code:=0x0007000500030001) (by decide +kernel) (by decide +kernel))
def z293 : Cubes := (q44xInput.drop 185)
theorem z293Ok : Cover pMiddleOne .post 2 z293 :=
  (q44xDone.slice (offset:=185) (m:=2) (by decide +kernel)).apply (z292Ok.routeTo (v:=(q44xLeft.drop 185)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z292Ok.routeTo (v:=(q44xRight.drop 185)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z294 : Cubes := (q44xInput.drop 187)
theorem z294Ok : Cover pMiddleOne .post 1 z294 :=
  (q44xDone.slice (offset:=187) (m:=1) (by decide +kernel)).apply (z293Ok.routeTo (v:=(q44xLeft.drop 187)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z293Ok.routeTo (v:=(q44xRight.drop 187)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
theorem complete : Certified pMiddleOne .post (start pMiddleOne .post) :=
  z294Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenOnePost
