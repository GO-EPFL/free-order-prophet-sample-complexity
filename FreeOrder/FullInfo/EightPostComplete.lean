import FreeOrder.FullInfo.EightPost.B0001
import FreeOrder.FullInfo.EightPost.B0002
import FreeOrder.FullInfo.EightPost.B0003
import FreeOrder.FullInfo.EightPost.B0004
import FreeOrder.FullInfo.EightPost.B0005
import FreeOrder.FullInfo.EightPost.B0006
import FreeOrder.FullInfo.EightPost.B0007
import FreeOrder.FullInfo.EightPost.B0008
import FreeOrder.FullInfo.EightPost.B0009
import FreeOrder.FullInfo.EightPost.B0010
import FreeOrder.FullInfo.EightPost.B0011
import FreeOrder.FullInfo.EightPost.B0012
import FreeOrder.FullInfo.EightPost.B0013
import FreeOrder.FullInfo.EightPost.B0014
import FreeOrder.FullInfo.EightPost.B0015
import FreeOrder.FullInfo.EightPost.B0016
import FreeOrder.FullInfo.EightPost.B0017
import FreeOrder.FullInfo.EightPost.B0018
import FreeOrder.FullInfo.EightPost.B0019
import FreeOrder.FullInfo.EightPost.B0020
import FreeOrder.FullInfo.EightPost.B0021
import FreeOrder.FullInfo.EightPost.B0022
import FreeOrder.FullInfo.EightPost.B0023
import FreeOrder.FullInfo.EightPost.B0024
import FreeOrder.FullInfo.EightPost.B0025
import FreeOrder.FullInfo.EightPost.B0026
import FreeOrder.FullInfo.EightPost.B0027
import FreeOrder.FullInfo.EightPost.B0028
import FreeOrder.FullInfo.EightPost.B0029
import FreeOrder.FullInfo.EightPost.B0030
import FreeOrder.FullInfo.EightPost.B0031
import FreeOrder.FullInfo.EightPost.B0032
import FreeOrder.FullInfo.EightPost.B0033
import FreeOrder.FullInfo.EightPost.B0034
import FreeOrder.FullInfo.EightPost.B0035
import FreeOrder.FullInfo.EightPost.B0036
import FreeOrder.FullInfo.EightPost.B0037
import FreeOrder.FullInfo.EightPost.B0038
import FreeOrder.FullInfo.EightPost.B0039
import FreeOrder.FullInfo.EightPost.B0040
import FreeOrder.FullInfo.EightPost.B0041
import FreeOrder.FullInfo.EightPost.B0042
import FreeOrder.FullInfo.EightPost.B0043
import FreeOrder.FullInfo.EightPost.B0044
import FreeOrder.FullInfo.EightPost.B0045
import FreeOrder.FullInfo.EightPost.B0046
import FreeOrder.FullInfo.EightPost.B0047
import FreeOrder.FullInfo.EightPost.B0048
import FreeOrder.FullInfo.EightPost.B0049
import FreeOrder.FullInfo.EightPost.B0050
import FreeOrder.FullInfo.EightPost.B0051
import FreeOrder.FullInfo.EightPost.B0052
import FreeOrder.FullInfo.EightPost.B0053
import FreeOrder.FullInfo.EightPost.B0054
import FreeOrder.FullInfo.EightPost.B0055
import FreeOrder.FullInfo.EightPost.B0056
import FreeOrder.FullInfo.EightPost.B0057
import FreeOrder.FullInfo.EightPost.B0058
import FreeOrder.FullInfo.EightPost.B0059
import FreeOrder.FullInfo.EightPost.B0060
import FreeOrder.FullInfo.EightPost.B0061
import FreeOrder.FullInfo.EightPost.B0062
import FreeOrder.FullInfo.EightPost.B0063
import FreeOrder.FullInfo.EightPost.B0064
import FreeOrder.FullInfo.EightPost.B0065
import FreeOrder.FullInfo.EightPost.B0066
import FreeOrder.FullInfo.EightPost.B0067
import FreeOrder.FullInfo.EightPost.B0068
import FreeOrder.FullInfo.EightPost.B0069
import FreeOrder.FullInfo.EightPost.B0070
import FreeOrder.FullInfo.EightPost.B0071
import FreeOrder.FullInfo.EightPost.B0072
import FreeOrder.FullInfo.EightPost.B0073
import FreeOrder.FullInfo.EightPost.B0074
import FreeOrder.FullInfo.EightPost.B0075
import FreeOrder.FullInfo.EightPost.B0076
import FreeOrder.FullInfo.EightPost.B0077
import FreeOrder.FullInfo.EightPost.B0078
import FreeOrder.FullInfo.EightPost.B0079
import FreeOrder.FullInfo.EightPost.B0080
import FreeOrder.FullInfo.EightPost.B0081
import FreeOrder.FullInfo.EightPost.B0082
import FreeOrder.FullInfo.EightPost.B0083
import FreeOrder.FullInfo.EightPost.B0084
import FreeOrder.FullInfo.EightPost.B0085
import FreeOrder.FullInfo.EightPost.B0086
import FreeOrder.FullInfo.EightPost.B0087
import FreeOrder.FullInfo.EightPost.B0088
import FreeOrder.FullInfo.EightPost.B0089
import FreeOrder.FullInfo.EightPost.B0090
import FreeOrder.FullInfo.EightPost.B0091
import FreeOrder.FullInfo.EightPost.B0092
import FreeOrder.FullInfo.EightPost.B0093
import FreeOrder.FullInfo.EightPost.B0094
import FreeOrder.FullInfo.EightPost.B0095
import FreeOrder.FullInfo.EightPost.B0096
import FreeOrder.FullInfo.EightPost.B0097
import FreeOrder.FullInfo.EightPost.Raw000
import FreeOrder.FullInfo.EightPost.Raw001
import FreeOrder.FullInfo.EightPost.Raw002
import FreeOrder.FullInfo.MidEightPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenEightPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q1xInput.drop 0)
theorem z1Ok : Cover pMidEight .post 1 z1 :=
  (q1xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z2 : Cubes := (q64xInput.drop 0)
theorem z2Ok : Cover pMidEight .post 1 z2 :=
  (q64xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z3 : Cubes := z1.append 1 z2
theorem z3Ok : Cover pMidEight .post 2 z3 :=
  z1Ok.append z2Ok
def z4 : Cubes := (q1xInput.drop 1)
theorem z4Ok : Cover pMidEight .post 12 z4 :=
  (q1xDone.slice (a:=1) (m:=12) (by decide +kernel)).cover
def z5 : Cubes := (q64xInput.drop 1)
theorem z5Ok : Cover pMidEight .post 5 z5 :=
  (q64xDone.slice (a:=1) (m:=5) (by decide +kernel)).cover
def z6 : Cubes := (q111xInput.drop 0)
theorem z6Ok : Cover pMidEight .post 1 z6 :=
  (q111xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z3Ok.routeTo (v:=(q111xLeft.drop 0)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z3Ok.routeTo (v:=(q111xRight.drop 0)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z7 : Cubes := z4.append 12 z5
theorem z7Ok : Cover pMidEight .post 17 z7 :=
  z4Ok.append z5Ok
def z8 : Cubes := z7.append 17 z6
theorem z8Ok : Cover pMidEight .post 18 z8 :=
  z7Ok.append z6Ok
def z9 : Cubes := (q1xInput.drop 13)
theorem z9Ok : Cover pMidEight .post 37 z9 :=
  (q1xDone.slice (a:=13) (m:=37) (by decide +kernel)).cover
def z10 : Cubes := (q64xInput.drop 6)
theorem z10Ok : Cover pMidEight .post 18 z10 :=
  (q64xDone.slice (a:=6) (m:=18) (by decide +kernel)).cover
def z11 : Cubes := (q98xInput.drop 0)
theorem z11Ok : Cover pMidEight .post 4 z11 :=
  (q98xDone.slice (offset:=0) (m:=4) (by decide +kernel)).apply (z8Ok.routeTo (v:=(q98xLeft.drop 0)) (code:=0x0009000e00060001) (by decide +kernel) (by decide +kernel)) (z8Ok.routeTo (v:=(q98xRight.drop 0)) (code:=0x000a001100070002) (by decide +kernel) (by decide +kernel))
def z12 : Cubes := (q111xInput.drop 1)
theorem z12Ok : Cover pMidEight .post 3 z12 :=
  (q111xDone.slice (offset:=1) (m:=3) (by decide +kernel)).apply (z8Ok.routeTo (v:=(q111xLeft.drop 1)) (code:=0x000800030000) (by decide +kernel) (by decide +kernel)) (z8Ok.routeTo (v:=(q111xRight.drop 1)) (code:=0x000f000d000c) (by decide +kernel) (by decide +kernel))
def z13 : Cubes := (q121xInput.drop 0)
theorem z13Ok : Cover pMidEight .post 2 z13 :=
  (q121xDone.slice (offset:=0) (m:=2) (by decide +kernel)).apply (z8Ok.routeTo (v:=(q121xLeft.drop 0)) (code:=0x00050004) (by decide +kernel) (by decide +kernel)) (z8Ok.routeTo (v:=(q121xRight.drop 0)) (code:=0x0010000b) (by decide +kernel) (by decide +kernel))
def z14 : Cubes := z9.append 37 z10
theorem z14Ok : Cover pMidEight .post 55 z14 :=
  z9Ok.append z10Ok
def z15 : Cubes := z11.append 4 z12
theorem z15Ok : Cover pMidEight .post 7 z15 :=
  z11Ok.append z12Ok
def z16 : Cubes := z14.append 55 z15
theorem z16Ok : Cover pMidEight .post 62 z16 :=
  z14Ok.append z15Ok
def z17 : Cubes := z16.append 62 z13
theorem z17Ok : Cover pMidEight .post 64 z17 :=
  z16Ok.append z13Ok
def z18 : Cubes := (q1xInput.drop 50)
theorem z18Ok : Cover pMidEight .post 126 z18 :=
  (q1xDone.slice (a:=50) (m:=126) (by decide +kernel)).cover
def z19 : Cubes := (q2xInput.drop 0)
theorem z19Ok : Cover pMidEight .post 17 z19 :=
  (q2xDone.slice (a:=0) (m:=17) (by decide +kernel)).cover
def z20 : Cubes := (q64xInput.drop 24)
theorem z20Ok : Cover pMidEight .post 25 z20 :=
  (q64xDone.slice (a:=24) (m:=25) (by decide +kernel)).cover
def z21 : Cubes := (q98xInput.drop 4)
theorem z21Ok : Cover pMidEight .post 15 z21 :=
  (q98xDone.slice (offset:=4) (m:=15) (by decide +kernel)).apply (z17Ok.routeTo (v:=(q98xLeft.drop 4)) (code:=0x00340032003a003e002e0019002b00140011000e00290037000800050000) (by decide +kernel) (by decide +kernel)) (z17Ok.routeTo (v:=(q98xRight.drop 4)) (code:=0x0024003300210020001d001a001600150012000f000c000b000900060001) (by decide +kernel) (by decide +kernel))
def z22 : Cubes := (q121xInput.drop 2)
theorem z22Ok : Cover pMidEight .post 17 z22 :=
  (q121xDone.slice (offset:=2) (m:=17) (by decide +kernel)).apply (z17Ok.routeTo (v:=(q121xLeft.drop 2)) (code:=0x00230022001f001e001c001b003c0018001700130010000d003b0007000400030002) (by decide +kernel) (by decide +kernel)) (z17Ok.routeTo (v:=(q121xRight.drop 2)) (code:=0x0036003500310030003d0039002f0038003f002d002c002a00280027000a00260025) (by decide +kernel) (by decide +kernel))
def z23 : Cubes := z18.append 126 z19
theorem z23Ok : Cover pMidEight .post 143 z23 :=
  z18Ok.append z19Ok
def z24 : Cubes := z20.append 25 z21
theorem z24Ok : Cover pMidEight .post 40 z24 :=
  z20Ok.append z21Ok
def z25 : Cubes := z23.append 143 z24
theorem z25Ok : Cover pMidEight .post 183 z25 :=
  z23Ok.append z24Ok
def z26 : Cubes := z25.append 183 z22
theorem z26Ok : Cover pMidEight .post 200 z26 :=
  z25Ok.append z22Ok
def z27 : Cubes := (q2xInput.drop 17)
theorem z27Ok : Cover pMidEight .post 159 z27 :=
  (q2xDone.slice (a:=17) (m:=159) (by decide +kernel)).cover
def z28 : Cubes := (q3xInput.drop 0)
theorem z28Ok : Cover pMidEight .post 171 z28 :=
  (q3xDone.slice (a:=0) (m:=171) (by decide +kernel)).cover
def z29 : Cubes := (q64xInput.drop 49)
theorem z29Ok : Cover pMidEight .post 96 z29 :=
  (q64xDone.slice (a:=49) (m:=96) (by decide +kernel)).cover
def z30 : Cubes := (q98xInput.drop 19)
theorem z30Ok : Cover pMidEight .post 75 z30 :=
  (q98xDone.slice (offset:=19) (m:=75) (by decide +kernel)).apply (z26Ok.routeTo (v:=(q98xLeft.drop 19)) (code:=0x008b0089008700850083007f007d007b00790077007500730071006f006d006b0069006700650061005f005c005a0058005600540052004f004e004c004b00490045003f00a5003b00c600a20036003400c50032009f002f00c3002c00b100bf002900af00ae009e002500bc0020001b001900990097001500a900b800940012000f000d009300920091000800a8000400900001008f) (by decide +kernel) (by decide +kernel)) (z26Ok.routeTo (v:=(q98xRight.drop 19)) (code:=0x008c008a0088008600840080007e007c007a00780076007400720070006e006c006a0068006600620060005d005b0059005700550053005e0051004d0050004a0046004000b6003c00c700380037003500b3003300c40030002e002d002b00c0002a0028002700bd002600220021001c001a001700bb0016001400b900b700130010000e000c000b000a000900070005000300020000) (by decide +kernel) (by decide +kernel))
def z31 : Cubes := (q111xInput.drop 4)
theorem z31Ok : Cover pMidEight .post 15 z31 :=
  (q111xDone.slice (offset:=4) (m:=15) (by decide +kernel)).apply (z26Ok.routeTo (v:=(q111xLeft.drop 4)) (code:=0x008d0081006300470043003d003a003900be001f001e001d009a001800ba) (by decide +kernel) (by decide +kernel)) (z26Ok.routeTo (v:=(q111xRight.drop 4)) (code:=0x008e0082006400480044003e00a400b500a300ac009d009c009b00a10096) (by decide +kernel) (by decide +kernel))
def z32 : Cubes := (q121xInput.drop 19)
theorem z32Ok : Cover pMidEight .post 10 z32 :=
  (q121xDone.slice (offset:=19) (m:=10) (by decide +kernel)).apply (z26Ok.routeTo (v:=(q121xLeft.drop 19)) (code:=0x00a60041003100b200ad0024002300aa00110006) (by decide +kernel) (by decide +kernel)) (z26Ok.routeTo (v:=(q121xRight.drop 19)) (code:=0x00a7004200b400a000b000c200c100ab00950098) (by decide +kernel) (by decide +kernel))
def z33 : Cubes := z27.append 159 z28
theorem z33Ok : Cover pMidEight .post 330 z33 :=
  z27Ok.append z28Ok
def z34 : Cubes := z29.append 96 z30
theorem z34Ok : Cover pMidEight .post 171 z34 :=
  z29Ok.append z30Ok
def z35 : Cubes := z31.append 15 z32
theorem z35Ok : Cover pMidEight .post 25 z35 :=
  z31Ok.append z32Ok
def z36 : Cubes := z33.append 330 z34
theorem z36Ok : Cover pMidEight .post 501 z36 :=
  z33Ok.append z34Ok
def z37 : Cubes := z36.append 501 z35
theorem z37Ok : Cover pMidEight .post 526 z37 :=
  z36Ok.append z35Ok
def z38 : Cubes := (q3xInput.drop 171)
theorem z38Ok : Cover pMidEight .post 5 z38 :=
  (q3xDone.slice (a:=171) (m:=5) (by decide +kernel)).cover
def z39 : Cubes := q4xInput
theorem z39Ok : Cover pMidEight .post 176 z39 :=
  q4xDone.cover
def z40 : Cubes := q5xInput
theorem z40Ok : Cover pMidEight .post 176 z40 :=
  q5xDone.cover
def z41 : Cubes := q6xInput
theorem z41Ok : Cover pMidEight .post 176 z41 :=
  q6xDone.cover
def z42 : Cubes := (q7xInput.drop 0)
theorem z42Ok : Cover pMidEight .post 119 z42 :=
  (q7xDone.slice (a:=0) (m:=119) (by decide +kernel)).cover
def z43 : Cubes := (q64xInput.drop 145)
theorem z43Ok : Cover pMidEight .post 31 z43 :=
  (q64xDone.slice (a:=145) (m:=31) (by decide +kernel)).cover
def z44 : Cubes := q65xInput
theorem z44Ok : Cover pMidEight .post 176 z44 :=
  q65xDone.cover
def z45 : Cubes := (q66xInput.drop 0)
theorem z45Ok : Cover pMidEight .post 82 z45 :=
  (q66xDone.slice (a:=0) (m:=82) (by decide +kernel)).cover
def z46 : Cubes := (q98xInput.drop 94)
theorem z46Ok : Cover pMidEight .post 154 z46 :=
  (q98xDone.slice (offset:=94) (m:=154) (by decide +kernel)).apply (z37Ok.routeTo (v:=(q98xLeft.drop 94)) (code:=0x014801460144014201a601a5013d013b01390137013501330131012f011c011a01180116011402030111010f01f20202010c010a0108010601e701030101020100f800f600f400f200f000ee00ec00ea00e701a301a201a101a0019f00e0019c019a00db019900d9019600d700d400d200d000ce00cc00c700c500c400c200c100bf01ff00bd00bb00b900b700b500b300b100af00ad00ab00a900a700a500a300a1009f009d009b019501940193019201910190018f018c018b0189018801860185008d0184008a0088018200850180017f017e017d017c017a017801770175007a020c01fe0170016e0071006e016a00670165006501630162005f005c015e00510207004d01f70046015b003c0037003400310156002e0022001c001a001800160014000f000b000900070005014a00020000) (by decide +kernel) (by decide +kernel)) (z37Ok.routeTo (v:=(q98xRight.drop 94)) (code:=0x014901470145014301410140013e013c013a01380136013401320130011d011b011901170115011301120110010e01f0010d010b0109010701050104010201e200f900f700f500f300f100ef00ed00eb00e801a400e500e400e300e200e100df019b00dc020d00da019700d8010000d300d100cf00cd00e900c600e600c3020000c001d400be00bc00ba00b800b600b400b200b000ae00ac00aa00a800a600a400a200a0009e009c009a00990098009700960095009400920091018a00900187008f008e008c008b00890183008601810084008300820081017b01790080007f007b00790078007701fd0072006f006c006801660066006300620060005d01fb00520208004e01f8004701f6003d0038003500320030002f0023001d001b0019001700150010000c000a00080006000400030001) (by decide +kernel) (by decide +kernel))
def z47 : Cubes := (q111xInput.drop 19)
theorem z47Ok : Cover pMidEight .post 53 z47 :=
  (q111xDone.slice (offset:=19) (m:=53) (by decide +kernel)).apply (z37Ok.routeTo (v:=(q111xLeft.drop 19)) (code:=0x01a801d301d0007500740070006d01ce006b006a0064005e020b005b020a01c7005901c50058005601c3005301c00209004f004c004a004901bc0045004400410040003e003a0039003601ba01b701b5020501b2002a00290028002700260020001f001e01ac001101aa) (by decide +kernel) (by decide +kernel)) (z37Ok.routeTo (v:=(q111xRight.drop 19)) (code:=0x01a9017201710076016f016c01cf016b01690168016401cd01ca01c9016001c8005a015f01c401fc016d01c201c1015d01bf01be004b01bd015c0069016701bb015a003f003b015901580155015401b601520150002b01b1014f01b0014e002101af01ae014b01b30151) (by decide +kernel) (by decide +kernel))
def z48 : Cubes := (q121xInput.drop 29)
theorem z48Ok : Cover pMidEight .post 56 z48 :=
  (q121xDone.slice (offset:=29) (m:=56) (by decide +kernel)).apply (z37Ok.routeTo (v:=(q121xLeft.drop 29)) (code:=0x013f01f401f301f101ef01ee01ed01ec01eb01ea01e901e801e601e501e401e301e101e001df01de01dd01dc01db01da00de00dd00d601d901d801d701d601d500930087007e007d007c007300610057005500540050004300420033002d002c01b4002500240013001201ab000e000d) (by decide +kernel) (by decide +kernel)) (z37Ok.routeTo (v:=(q121xRight.drop 29)) (code:=0x01a7012e012d012c012b012a0129012801270126012501240123012201210120011f011e00ff00fe00fd00fc00fb00fa019e019d019800d500cb00ca00c900c8018e018d01760174017301d2016101d101cc01cb01c601fa01f901570048020601f5014d014c01b901b80153020401ad) (by decide +kernel) (by decide +kernel))
def z49 : Cubes := z38.append 5 z39
theorem z49Ok : Cover pMidEight .post 181 z49 :=
  z38Ok.append z39Ok
def z50 : Cubes := z40.append 176 z41
theorem z50Ok : Cover pMidEight .post 352 z50 :=
  z40Ok.append z41Ok
def z51 : Cubes := z42.append 119 z43
theorem z51Ok : Cover pMidEight .post 150 z51 :=
  z42Ok.append z43Ok
def z52 : Cubes := z44.append 176 z45
theorem z52Ok : Cover pMidEight .post 258 z52 :=
  z44Ok.append z45Ok
def z53 : Cubes := z46.append 154 z47
theorem z53Ok : Cover pMidEight .post 207 z53 :=
  z46Ok.append z47Ok
def z54 : Cubes := z49.append 181 z50
theorem z54Ok : Cover pMidEight .post 533 z54 :=
  z49Ok.append z50Ok
def z55 : Cubes := z51.append 150 z52
theorem z55Ok : Cover pMidEight .post 408 z55 :=
  z51Ok.append z52Ok
def z56 : Cubes := z53.append 207 z48
theorem z56Ok : Cover pMidEight .post 263 z56 :=
  z53Ok.append z48Ok
def z57 : Cubes := z54.append 533 z55
theorem z57Ok : Cover pMidEight .post 941 z57 :=
  z54Ok.append z55Ok
def z58 : Cubes := z57.append 941 z56
theorem z58Ok : Cover pMidEight .post 1204 z58 :=
  z57Ok.append z56Ok
def z59 : Cubes := (q7xInput.drop 119)
theorem z59Ok : Cover pMidEight .post 57 z59 :=
  (q7xDone.slice (a:=119) (m:=57) (by decide +kernel)).cover
def z60 : Cubes := q8xInput
theorem z60Ok : Cover pMidEight .post 176 z60 :=
  q8xDone.cover
def z61 : Cubes := q9xInput
theorem z61Ok : Cover pMidEight .post 176 z61 :=
  q9xDone.cover
def z62 : Cubes := q10xInput
theorem z62Ok : Cover pMidEight .post 176 z62 :=
  q10xDone.cover
def z63 : Cubes := q11xInput
theorem z63Ok : Cover pMidEight .post 176 z63 :=
  q11xDone.cover
def z64 : Cubes := q12xInput
theorem z64Ok : Cover pMidEight .post 176 z64 :=
  q12xDone.cover
def z65 : Cubes := (q13xInput.drop 0)
theorem z65Ok : Cover pMidEight .post 35 z65 :=
  (q13xDone.slice (a:=0) (m:=35) (by decide +kernel)).cover
def z66 : Cubes := (q66xInput.drop 82)
theorem z66Ok : Cover pMidEight .post 94 z66 :=
  (q66xDone.slice (a:=82) (m:=94) (by decide +kernel)).cover
def z67 : Cubes := q67xInput
theorem z67Ok : Cover pMidEight .post 176 z67 :=
  q67xDone.cover
def z68 : Cubes := (q68xInput.drop 0)
theorem z68Ok : Cover pMidEight .post 112 z68 :=
  (q68xDone.slice (a:=0) (m:=112) (by decide +kernel)).cover
def z69 : Cubes := (q98xInput.drop 248)
theorem z69Ok : Cover pMidEight .post 195 z69 :=
  (q98xDone.slice (offset:=248) (m:=195) (by decide +kernel)).apply (z58Ok.routeTo (v:=(q98xLeft.drop 248)) (code:=0x03ac028803a9028403a403a303a1027c02770275039803970271026f026d026b026902630261025d02570390038f038c038a0389038703860248038304b302360233020e020c020a0208020601f301f001ee01ec01ea01e801e601e4038201da0374041b041a04190417049b036f036c036a036501bf035f01b101ae01ac0191018f018d018901870185017f017d017b01790177017501730171016f016d016a016801660164035c016103580351034f034d033f014b033b03370143014103e903e8033503e7033203e1012c032f03df0321011b03dd03dc03db0319011401120318010a0107010300fb00f9030c00ee00eb02ff00d5049102f800cd02f200ca02ea02e800c502e600c002e202e102df02dd02d900b7049002d602d500ae02d102cf048f02cc009d02c902c802c702c602c402c302c2009502bf009002bd00830080007c02aa007a02a7006f02a30069006500610487005c00580052004d004800440042029a003d003904850033002e00270020001e001c001700150011000e028c00060003) (by decide +kernel) (by decide +kernel)) (z58Ok.routeTo (v:=(q98xRight.drop 248)) (code:=0x028b028903aa0285028302810280027d027802760399047b02720270026e026c026a02640262025e025803910252024f024d0442024c024b02490244024302370234020f020d020b0209020701f401f101ef01ed01eb01e901e701e5024a01db01d601d401d301d201d101d001ce036d036b036601c00360020501af01ad01920190018e018a0188018601e3017e017c017a01780176017401720170016e016b01690167016501630162015f0367015a0159014f014c033c033801440142013b0139013701360132012e012d03e001250322011c011a011901180116011501130111010b0108010400fc00fa00f600ef00ec00e100d600d400cf00ce02f300cb02fe02e900c600c400c102e300be00ba02de02da00b800b502d700b200af00ac02d000a300a1009e009c009b009a009902c500980097009600920091008d008f0081007d02ab007b048d007002a4006a006600620488005d00590053004e0049004500430041003e003a00360034002f00280021001f001d001800160012000f028d00070004) (by decide +kernel) (by decide +kernel))
def z70 : Cubes := (q111xInput.drop 72)
theorem z70Ok : Cover pMidEight .post 67 z70 :=
  (q111xDone.slice (offset:=72) (m:=67) (by decide +kernel)).apply (z58Ok.routeTo (v:=(q111xLeft.drop 72)) (code:=0x039f0279027402730267026504460445025a0259044302550250024e044102450440043f043e01dc01d901d8041d01d501cf049a01bd01bc041501ba01b901b804110499040f018b03f10156015503ed0151015003eb011700ff00c700a0008e008c0077046f048c048a04660489045f005f03c00056003c0480047f047e047c001a000c0001) (by decide +kernel) (by decide +kernel)) (z58Ok.routeTo (v:=(q111xRight.drop 72)) (code:=0x03a0039c039b039a026802660260025f025c025b04440256038d038b03880384023b023a0239037a037903780377041c0371037004180373037201bb04130412035e035d01b0018c034a03ef03460344049303410340031a010002e702ca02be02c102a902b7048e048b03c703c502a1006002a00057006c048404830297047d028f000d0481) (by decide +kernel) (by decide +kernel))
def z71 : Cubes := (q121xInput.drop 85)
theorem z71Ok : Cover pMidEight .post 340 z71 :=
  (q121xDone.slice (offset:=85) (m:=340) (by decide +kernel)).apply (z58Ok.routeTo (v:=(q121xLeft.drop 85)) (code:=0x028a028702860282027f027e027b027a0393025402530251024702460238043d043c043b043a0439023504380437043604350434043304b20432043104b1043004b0042f04af04ae04ad04ac042e042d04ab04aa04a904a8042c042b042a04a704a604a5042904a40428042704a304a201f204260425042404a104a0042304220421049f049e049d0420049c041f041e01e201e101df01de01dd01cd01cc01cb01ca01c901c801c601c501c401c301c201c1041601be01b704100498040e040d040c049704960495040b0494040a040904080407040604050404040304020401040003ff03fe03fd03fc03fb03fa03f903f803f703f603f503f403f3016c0160015e015d015c015b03f20158015703ee01530152014e014d014a01490147014601450140013f013d013c013a01380134013303e50131013003e4012f012b012a0492012901280127012601240123012201210120011e011d0110010f010e010d010c0109010601050102010100fe00fd00f800f700f500f400f300f200f100f000ea00e900e800e703d900e600e500e400e300e000df00de00dd00dc00db00da00d900d803d700d700d300d200d100d000cc00c900c300c200bf00bd00bc00bb00b900b600b400b300b100b000ad00ab00aa00a900a800a700a600a500a400a2009f009400930089008803d300870478047703d2008603cf00850084047304720082007f007e03cb0079007800760075007400730072046800710467006e006d0465046403c6046300680067045e0064045d03c10063045c005e045b045a005b005a03be04860055005403bd00510050004c004b004a004700460040003b03bb00380037003504540453044e044d00310030002d0448002b002a00290026044703b40025002403b303b200230022001b00190013001003ae03ad000b000a00090008000500020000) (by decide +kernel) (by decide +kernel)) (z58Ok.routeTo (v:=(q121xRight.drop 85)) (code:=0x03ab03a803a703a603a2039e03a5039d03960395039403920385038e024202410240023f023e023d023c023202310230022f022e022d022c022b022a0229022802270226022502240223022202210220021f021e021d021c021b021a02190218021702160215021402130212021102100204020302020201020001ff01fe01fd01fc01fb01fa01f901f801f701f601f503810380037f037e037d036e01e0037c037b0369036801d70376037501c70364036303620361041401b601b501b401b301b201ab01aa01a901a801a701a601a501a401a301a201a101a0019f019e019d019c019b019a019901980197019601950194019301840183018201810180035b03570356035503540350034e034b034903450154033e033d035a0359035303520148033a0339034c033603ea013e03f00348034703340135033303e603ec0343034203e3033103e20330032e032c032b032a03290326032503170316032d031503140313031203110310030f03280327030e030d011f03240323030b030a03090320031f03da0308030700ed03060305030403de031e031d00e20303030203010300031c031b03d802fd02fc02fb02fa02f502ef02f902e502e402f702f602e002dc02db02f402d802d402d302d202f102f002ce02ee02ed00c802ec02eb02cd02cb02c003d602bc008b02bb03d5047a02ba02b902b602b503d1047602b402b302b003ce03cd02af03ca02ac02a802a6008a03d403c90479047002b803c8046e046d02a5046c046a03d00475047403c402b202b1046203c3046102a2046003cc047102ae02ad04590458029f03bf0457004f029e029d03bc029c029b046b0469003f006b03c20456029904520296048202940292045503ba044c044b002c0298044a03b903b80449029103b703b603b5029004510450044f029503b103b003af028e001400320293) (by decide +kernel) (by decide +kernel))
def z72 : Cubes := z59.append 57 z60
theorem z72Ok : Cover pMidEight .post 233 z72 :=
  z59Ok.append z60Ok
def z73 : Cubes := z61.append 176 z62
theorem z73Ok : Cover pMidEight .post 352 z73 :=
  z61Ok.append z62Ok
def z74 : Cubes := z63.append 176 z64
theorem z74Ok : Cover pMidEight .post 352 z74 :=
  z63Ok.append z64Ok
def z75 : Cubes := z65.append 35 z66
theorem z75Ok : Cover pMidEight .post 129 z75 :=
  z65Ok.append z66Ok
def z76 : Cubes := z67.append 176 z68
theorem z76Ok : Cover pMidEight .post 288 z76 :=
  z67Ok.append z68Ok
def z77 : Cubes := z69.append 195 z70
theorem z77Ok : Cover pMidEight .post 262 z77 :=
  z69Ok.append z70Ok
def z78 : Cubes := z72.append 233 z73
theorem z78Ok : Cover pMidEight .post 585 z78 :=
  z72Ok.append z73Ok
def z79 : Cubes := z74.append 352 z75
theorem z79Ok : Cover pMidEight .post 481 z79 :=
  z74Ok.append z75Ok
def z80 : Cubes := z76.append 288 z77
theorem z80Ok : Cover pMidEight .post 550 z80 :=
  z76Ok.append z77Ok
def z81 : Cubes := z78.append 585 z79
theorem z81Ok : Cover pMidEight .post 1066 z81 :=
  z78Ok.append z79Ok
def z82 : Cubes := z80.append 550 z71
theorem z82Ok : Cover pMidEight .post 890 z82 :=
  z80Ok.append z71Ok
def z83 : Cubes := z81.append 1066 z82
theorem z83Ok : Cover pMidEight .post 1956 z83 :=
  z81Ok.append z82Ok
def z84 : Cubes := (q13xInput.drop 35)
theorem z84Ok : Cover pMidEight .post 141 z84 :=
  (q13xDone.slice (a:=35) (m:=141) (by decide +kernel)).cover
def z85 : Cubes := q14xInput
theorem z85Ok : Cover pMidEight .post 176 z85 :=
  q14xDone.cover
def z86 : Cubes := q15xInput
theorem z86Ok : Cover pMidEight .post 176 z86 :=
  q15xDone.cover
def z87 : Cubes := q16xInput
theorem z87Ok : Cover pMidEight .post 176 z87 :=
  q16xDone.cover
def z88 : Cubes := q17xInput
theorem z88Ok : Cover pMidEight .post 176 z88 :=
  q17xDone.cover
def z89 : Cubes := (q18xInput.drop 0)
theorem z89Ok : Cover pMidEight .post 172 z89 :=
  (q18xDone.slice (a:=0) (m:=172) (by decide +kernel)).cover
def z90 : Cubes := (q68xInput.drop 112)
theorem z90Ok : Cover pMidEight .post 64 z90 :=
  (q68xDone.slice (a:=112) (m:=64) (by decide +kernel)).cover
def z91 : Cubes := q69xInput
theorem z91Ok : Cover pMidEight .post 176 z91 :=
  q69xDone.cover
def z92 : Cubes := (q70xInput.drop 0)
theorem z92Ok : Cover pMidEight .post 175 z92 :=
  (q70xDone.slice (a:=0) (m:=175) (by decide +kernel)).cover
def z93 : Cubes := (q98xInput.drop 443)
theorem z93Ok : Cover pMidEight .post 69 z93 :=
  (q98xDone.slice (offset:=443) (m:=69) (by decide +kernel)).apply (z83Ok.routeTo (v:=(q98xLeft.drop 443)) (code:=0x03dc006205590675005f0558005c055700560052004e004c067003d8004703d503d4061300450666066500440042066406100661065f065d055303d1054f003f0658060e003c003a054c0655065300380036065200340032003003cf002e054a002d060d002b002903ce0027002500230021001f001500130011000f000d000b00090007000503cc0000) (by decide +kernel) (by decide +kernel)) (z83Ok.routeTo (v:=(q98xRight.drop 443)) (code:=0x03dd0063006106140060005e005d067200570053004f004d0690066b006d004600660674005b06670554005a00430611066306620660065e0041065b055000400659054d003d003b06570656065400390037054b00350033003103d0002f0556004b0651002c002a0650002800260024002200200016001400120010000e000c000a0008000600020001) (by decide +kernel) (by decide +kernel))
def z94 : Cubes := (q99xInput.drop 0)
theorem z94Ok : Cover pMidEight .post 294 z94 :=
  (q99xDone.slice (offset:=0) (m:=294) (by decide +kernel)).apply (z83Ok.routeTo (v:=(q99xLeft.drop 0)) (code:=0x054705460545054407a305370533052d07a003b5052903a4039a039803960392039003860384036e036a0362035d051a079a05140513051103500510050e034c0349050b034705090340033c0331032b03220320031e031c031a031603140310030b0309030703050303030102fe02fc02f702ed02e7050502e104ff0758063b04ee04ed02c804e302c00750063504dd0632062f02b302b102af02aa02a502960294028f0289028602840282027d0277027502730271026f026d026b02690267026502630261025f025d025b02590240023e0238023404da023104d8022f04d1072304d00721022704ce04cc04cb062904ca071b071a021e04c5021704c004bd071905b2020904b907150201070e070d01fb04b301f6070401f201f001e901e201e001dd01db01d901d801d601d401d204a306f804a2049d01ca049a01c60498059e059d0493049001b806f606f506f4048d06ee06ed01a8048606e5059406e201a0019e06da047e06d5047c05910187018504770470046a0181017e0467017a04660465017604630460058a01670459058806c706c6015d0585015906c3057f044d06bf06ba044506b9013d06b6013205790437042f01180116042d042a0106010304200575010000fe041d041c041b00f800f4041800f2041300e900e8040f00e6040e00e200e000de040c040a0409040700d500d300d1040600ce00cb00c90404040200c503fe00c003fc03f603f500b100ae03f400a500a306ab06a8056b03eb009a03ea03e7009800950091008f056706920619008d068a00860560067900730676006e006900670064) (by decide +kernel) (by decide +kernel)) (z83Ok.routeTo (v:=(q99xRight.drop 0)) (code:=0x054803ca03c903c803c50538053403b903b703b6052a03a5039b039903970393039103870385036f036b0363035e079b0356051507980512035106420641034d034a050c0348050a0341033d0332032c03230321031f031d031b031703150311030c030a030803060304030202ff02fd02f802ee02e802e502e202e002d902d704ef02d102c904e402c102be02ba05d102b9063002b402b202b002ab02a602fb02950290028a028702850283027e027802f1027402720270026e026c026a02680266026402620260025e025c025a0241023f0239023504db02d204d9023005d402c50722022902bf071f062b074a062a071c074802b7021f04c6021804c104be02110210020a04ba0207020201fe01fd01fc070a01f7070501f301f101ea01e301e101de01dc01da023201d701d501d304a406f905a4049e01cb01c801c7049901c301c1049406f701b901b601b501b406f201ac01ab01a906e701a401a206e301a1019f019a047f06d6047d019101880186049b0471058c0182017f017d017b01790178017701750172016f016806c8016501630161015e015b015a0157014f044e014c014504460142013e06b7013301310438012e01190117042e012d0107010401020127010100ff00fd00fc00fa00f900f500f3012200ef00ea011f041000e700e500e300e100df00dd011a0436040800d600d400d200d000cf00cc00ca0405040300c600c200c100bf06b2057000b200af056f00a600a406ac06a9009f0568009b069d03e80099009600920090008e0693069100a1068b00870082067a00740070006f006a00680065) (by decide +kernel) (by decide +kernel))
def z95 : Cubes := (q111xInput.drop 139)
theorem z95Ok : Cover pMidEight .post 373 z95 :=
  (q111xDone.slice (offset:=139) (m:=373) (by decide +kernel)).apply (z83Ok.routeTo (v:=(q111xLeft.drop 139)) (code:=0x05fc05fb05fa036c036903660365036103590358035703550354034f034e034b05f10346034403430797034205ef033e0334079505ed032d078e078d05eb078a078907880786078407820780077e077d077c077a077805e805e70770076e02fa02f905e602f502f4076a076902f305e30767076605e2076307620761075f075d02eb02ea02e905df05de075b02dc075902d805dc05db02d505d905d802d404f102d002cd02cc05d6075605d502c402c302c20752075105d302bd074d074c074b02bc02bb074705cf02a707420741073f073d073a073907370735073405cd0732073005cc072b05ca027a05c705c6025702550729072802540253072707260252025105c105c00250072505bd05bc024f024e024d024b0242023c023b023a02370236022c022b022a0720071e0225021d0219021502140718020d020c0206071302050204020301ff070f01fa01f90708070601f40702070101ef01ee01eb01e401d101ce06fb06fa01cd059f01bf01be01bd01bc01bb01ba048f01b3059b01b101b001ae01ad059906ef048901aa059801a701a606e601a3059506e106e006df019d019c019b06db019906d7019701960195019206d00190018f06cd06cc018e018a018906ca01830180017c016d016c016a016906c905870160015f06c40156058206c20155058106c1015301520151014b057e06bd0148014701440143014101400139057b06b40137013506b30130012c012b012a0129012805780126012501240123011d011c011b01150113011201110110010d010c010b057701090576057400fb057300f100f0057200d700cd00c400bd00bb00b900b8057100b600b500b300ad00ac00aa00a800a206af06ad06aa00a0056c06a206a106a0056a06990697061b0566008c0565068f068e068d0089008805630617068706850084008306150680067f067e03e1007f007e007d007c055e067b0078007700760075055c0072007103de006c006b005500510050066e066d0555066a06120669065c060f054e001c001a00180017) (by decide +kernel) (by decide +kernel)) (z83Ok.routeTo (v:=(q111xRight.drop 139)) (code:=0x037803770376037a05f9036705f80364051c0521051b05f6052005f505f305f2050d05f00507079905190796050f05ee03350330032f032e07940793078c078b0792079107870785078f0781077f05ec032a077b0779032903280771076f05ea05e9077702f605e50775077405e407680773077207650764076d076c0760075e02f205e105e0075c050004fb075a0506075704f804f705da04f604f305d704f204ec04eb04ea04e904e704e607550754075304e204e104e0074f074e04df04de05d2074905d002a902a8074607450740073e074407430738073605ce02a40733073102a305cb027c027b073c073b02580256072f072e05c505c4072d072c05c305c2072a05c905bf05be05c8027905bb05ba0276024c024a0249024802470246024505b8072404d204cf04cd071d04d705b905b304bf04bc07170716071405b005ae07120711071004b5070c070b0709070705a7070304b0070006ff01ec01e504ac06fc04a604a504af049701c0059c049201d006fe04ab04a906f3048e06fd04a706f106f0048c048b048a06ec048706e906e8048506e4048404830482048106de06dd06dc048006d906d8019806d406d306d206d106cf06ce047a0479049c06eb06ea046b0469046804780589045b047504740473045606c50453045205830451045006cb046e046d015406c0058006be044c044b06bc06bb0448044706b8044106b5043f043e057a043d043a0439017304620170045f045e045d0458016205860455057d044a0449042c0114042904280427010e04250424042304350434041e0433043204160415041400d8041f040103f900bc00c3040003ff00b706b100b403fb03fa03f8056e03f306b006ae03f2056d06a303f003ef03ee03ed061c0698069603e506a706a606a506a403f10564068c0689056206880686008505610682068103e403e303e2009e009d0569069f069e03ec0079055d0678067703e0055b055a03df0094069c06710081008003da03d903d703d6066f03db03d303d2065a001d001b001903cd) (by decide +kernel) (by decide +kernel))
def z96 : Cubes := (q112xInput.drop 0)
theorem z96Ok : Cover pMidEight .post 13 z96 :=
  (q112xDone.slice (offset:=0) (m:=13) (by decide +kernel)).apply (z83Ok.routeTo (v:=(q112xLeft.drop 0)) (code:=0x03c703c103bf060803b803ad060303a60381037e0600037b05fd) (by decide +kernel) (by decide +kernel)) (z83Ok.routeTo (v:=(q112xRight.drop 0)) (code:=0x054305400535052e052b0527052406020382037f037d037c0379) (by decide +kernel) (by decide +kernel))
def z97 : Cubes := (q121xInput.drop 425)
theorem z97Ok : Cover pMidEight .post 87 z97 :=
  (q121xDone.slice (offset:=425) (m:=87) (by decide +kernel)).apply (z83Ok.routeTo (v:=(q121xLeft.drop 425)) (code:=0x01ed01e601df01cf05a305a205a001cc01c901c501c401c201b7059a01af059701a5019401930592018c018b01840590058f058d01740171016e016b01660164015c01580150014d01490146013f013c013b0138013601340621012f0120011e010f010a0108010500f700f600ed00ec00eb00e400dc00da00d900c800c700be00ba00ab00a900a7009c00970093061a008b008a0616007b007a005900580054004a00490048003e001e00040003) (by decide +kernel) (by decide +kernel)) (z83Ok.routeTo (v:=(q121xRight.drop 425)) (code:=0x05a801e801e704aa04a104a0049f062404ae0496049504ad049104a801b204880596059305a1047b018d062304760472046f046c046404610622045c045a045704540584044f058e014a057c044404430442013a0440058b043c043b0121014e042b0426042204210431041a0430041200ee0411040d00db040b0419041703fd03f700b00620061f061e03e903e6061d069b069a061806840683069506940673055f067d067c0668066c05520551) (by decide +kernel) (by decide +kernel))
def z98 : Cubes := (q122xInput.drop 0)
theorem z98Ok : Cover pMidEight .post 142 z98 :=
  (q122xDone.slice (offset:=0) (m:=142) (by decide +kernel)).apply (z83Ok.routeTo (v:=(q122xLeft.drop 0)) (code:=0x03cb03c6053b03c403c303c203c003be03bd07a207a103bc03bb0609060703b303b203b1079e03b003af03ae03ab03aa060403a903a803a7060103a303a203a0039f039e039503940383038005ff05fe064b064a06490648036d064703680646064506440360035f035c035b035a03530352064303450640033f0333063f063e063d079003130312030f030e078307760300076b02ec02e602e402e302df02dd02db02da063c05dd02d606380637063602d302ce02cb02ca02c702c602b80631062e02b502ac062d02980297029302920291028e028d028c028b0288027f062c023d0233022e022d05b702280226062706260625022302220220021c021b021602130212020e020b020805af020005ad05ac01f805a901f505a605a5) (by decide +kernel) (by decide +kernel)) (z83Ok.routeTo (v:=(q122xRight.drop 0)) (code:=0x05490542053f053a053905410536060c053e053d053c060b060a0532052c03ba05310530052f03b4060605280605079d052603ac079c064e0525079f064f03a1064d064c039d039c038f038e038d038c038b038a038903880375037403730372037103700523051f0522051e051d051805f705170508051605f40339033803370336033b0327032603250324033a0319030d031802f002ef05040503050202de04fe04fd04fa04f9063a063904f504f404f002cf050104e804fc04e50634063304dc02b602ae02ad02a202a102a0029f029e029d029c029b029a0299028102800244024304d604d504d305b605b5062804c904c804c70224022104c404c3021a04c204d4020f04bb05b104b805b404b704b605ab04b405aa04b204b1) (by decide +kernel) (by decide +kernel))
def z99 : Cubes := z84.append 141 z85
theorem z99Ok : Cover pMidEight .post 317 z99 :=
  z84Ok.append z85Ok
def z100 : Cubes := z86.append 176 z87
theorem z100Ok : Cover pMidEight .post 352 z100 :=
  z86Ok.append z87Ok
def z101 : Cubes := z88.append 176 z89
theorem z101Ok : Cover pMidEight .post 348 z101 :=
  z88Ok.append z89Ok
def z102 : Cubes := z90.append 64 z91
theorem z102Ok : Cover pMidEight .post 240 z102 :=
  z90Ok.append z91Ok
def z103 : Cubes := z92.append 175 z93
theorem z103Ok : Cover pMidEight .post 244 z103 :=
  z92Ok.append z93Ok
def z104 : Cubes := z94.append 294 z95
theorem z104Ok : Cover pMidEight .post 667 z104 :=
  z94Ok.append z95Ok
def z105 : Cubes := z96.append 13 z97
theorem z105Ok : Cover pMidEight .post 100 z105 :=
  z96Ok.append z97Ok
def z106 : Cubes := z99.append 317 z100
theorem z106Ok : Cover pMidEight .post 669 z106 :=
  z99Ok.append z100Ok
def z107 : Cubes := z101.append 348 z102
theorem z107Ok : Cover pMidEight .post 588 z107 :=
  z101Ok.append z102Ok
def z108 : Cubes := z103.append 244 z104
theorem z108Ok : Cover pMidEight .post 911 z108 :=
  z103Ok.append z104Ok
def z109 : Cubes := z105.append 100 z98
theorem z109Ok : Cover pMidEight .post 242 z109 :=
  z105Ok.append z98Ok
def z110 : Cubes := z106.append 669 z107
theorem z110Ok : Cover pMidEight .post 1257 z110 :=
  z106Ok.append z107Ok
def z111 : Cubes := z108.append 911 z109
theorem z111Ok : Cover pMidEight .post 1153 z111 :=
  z108Ok.append z109Ok
def z112 : Cubes := z110.append 1257 z111
theorem z112Ok : Cover pMidEight .post 2410 z112 :=
  z110Ok.append z111Ok
def z113 : Cubes := (q18xInput.drop 172)
theorem z113Ok : Cover pMidEight .post 4 z113 :=
  (q18xDone.slice (a:=172) (m:=4) (by decide +kernel)).cover
def z114 : Cubes := q19xInput
theorem z114Ok : Cover pMidEight .post 176 z114 :=
  q19xDone.cover
def z115 : Cubes := q20xInput
theorem z115Ok : Cover pMidEight .post 176 z115 :=
  q20xDone.cover
def z116 : Cubes := q21xInput
theorem z116Ok : Cover pMidEight .post 176 z116 :=
  q21xDone.cover
def z117 : Cubes := q22xInput
theorem z117Ok : Cover pMidEight .post 176 z117 :=
  q22xDone.cover
def z118 : Cubes := q23xInput
theorem z118Ok : Cover pMidEight .post 176 z118 :=
  q23xDone.cover
def z119 : Cubes := q24xInput
theorem z119Ok : Cover pMidEight .post 176 z119 :=
  q24xDone.cover
def z120 : Cubes := q25xInput
theorem z120Ok : Cover pMidEight .post 176 z120 :=
  q25xDone.cover
def z121 : Cubes := (q26xInput.drop 0)
theorem z121Ok : Cover pMidEight .post 68 z121 :=
  (q26xDone.slice (a:=0) (m:=68) (by decide +kernel)).cover
def z122 : Cubes := (q70xInput.drop 175)
theorem z122Ok : Cover pMidEight .post 1 z122 :=
  (q70xDone.slice (a:=175) (m:=1) (by decide +kernel)).cover
def z123 : Cubes := q71xInput
theorem z123Ok : Cover pMidEight .post 176 z123 :=
  q71xDone.cover
def z124 : Cubes := q72xInput
theorem z124Ok : Cover pMidEight .post 176 z124 :=
  q72xDone.cover
def z125 : Cubes := (q73xInput.drop 0)
theorem z125Ok : Cover pMidEight .post 40 z125 :=
  (q73xDone.slice (a:=0) (m:=40) (by decide +kernel)).cover
def z126 : Cubes := (q99xInput.drop 294)
theorem z126Ok : Cover pMidEight .post 218 z126 :=
  (q99xDone.slice (offset:=294) (m:=218) (by decide +kernel)).apply (z112Ok.routeTo (v:=(q99xLeft.drop 294)) (code:=0x0161015f015c0159076f076d0152014f07680766014b08ad014808ac0764013d013b047304710626046f0761075f046e075d075b046c0759046a013504670466013304630461061e0756045f012d012b045b045a08a304570612045604550122060e045108a0011d044e0119044d044c0115044a011307510110010d0448010a060706050447060406030101044600fe00fb060000f600f300f00443044000ec043d043c043a074d04360433043000e500e2042c00dc042a042900d9074c00d505f9074500d1089a00ce042800cb074300c9089800c600c400c100bf05f600bc0426042500b900b40740073b041c041908970417041500b100af00ad07370894073400a90892072e072c072a05e50726071f088f071b00a2009d0713009a0410009500930091040e008f008c008a040d040c040b0084088d007e007a05d300770074088a006e006c00690064040a070f04080407070d04050404070a07080707088803fd0887005a0705070300520050004d004b004900470045004400420040003e003d003b0038003700340885002b00270026002400220020001e001c00190017001500130011000f000d000b000600020000) (by decide +kernel) (by decide +kernel)) (z112Ok.routeTo (v:=(q99xRight.drop 294)) (code:=0x01620160015d015a0158015701530150014e0767014c014a014901440765013e013c0487062f0139076201370760075e015b075c075a076e075801360468076a015604640757013007690755012e014d045c075201250613012408a207630143014208a1013f011e089f011a0118060a0116044b011401120111010e0449010b010901070750010501040102089e00ff00fc00f800f700f400f1074f044100ed043e089c074e00e904370434089b00e600e300de00dd042b00db00da00d800d600d3074600d200d000cf074400cc089900ca00c800c700c500c200c000be00bd074200bb00ba00b50741073c0739041a00b30896089500b200b000ae0738073605e700aa0893072f072d072b00a7072707200890071c00a3009e0714009b0411009600940092040f0090008d008b0089008800870085088e007f007b007900780075088b006f006d006a006507350891070e07230718070c0715070b07090712088c03fe0889007007060704005300510068004c004a00480046006700430041003f0066003c0039006300620886002c00280061002500230021001f001d001a00180016001400120010000e000c000700030001) (by decide +kernel) (by decide +kernel))
def z127 : Cubes := (q100xInput.drop 0)
theorem z127Ok : Cover pMidEight .post 468 z127 :=
  (q100xDone.slice (offset:=0) (m:=468) (by decide +kernel)).apply (z112Ok.routeTo (v:=(q100xLeft.drop 0)) (code:=0x05960595059403f50592059003f203ef058e03eb03e9058a03e605860585057f057d057a05780575057305710570056e056c056b0966056a09640963096209600568095e095c03cc03ca03c803c503c303c103bf03bd03b903b703b505650563055f03b003ad055c06fa055a0559095a09580557095609540555095309510950055003a503a106f7094b094a0948039d039b06f606f50391038f0946038d038b03880378037706f0087c0374036e036a06ef036706ee036403620360054c035e05490546035b05450936054305400356053e053d0353053c06e208660865034a086303470344033e033c092c032a03280326032403220320031e031c031a06d806d606d409260924085608540851084d08490311030f030d030b030706d106cf092106cb06ca08420840083e083c083a0838030102fd02fb02f902f702f5083402f30537053602ef052f052e091c052b052a02eb0528091a0919052609170523051d0912051c051b02e00519091102db0910082502d6082306c002d00821081f081d0818081702c802c202c002be02bc02ba02b806b806b606b502ae02ac02a902a702a502a302a1029f029d029b029902970295090406b2090206b108ff08fd06af06ad0811080f080d080b0807028e028b02890287028502830281027f027d06a906a706a506a306a10279069d080107ff07fd07fb07f907f707f507f307f107ef02720270026e026c026a07ec0265026307e90699025f025d05180515025a0512050e050d050b0694050707e607e405040503050207e104ff08f104fe04fc04fb04f90251024e04f504f308ee08ed0248024504f2024207df04f008ea07dd023d04ee08e704ec023704e907d707d307d1067807ce07cc07ca022907c902220220021c021b021902170216021402120210020e0208020502030201067201ff01fe01fc01fa01f901f701f601f401f201f001ee066c01eb01e901e701e501e301e101df01de01dc01da01d804df04de04dc07c504d804d404cd01d304c901cf04c601cc04c401c904c308d408d3066404c101c201bf04be07c107bf07be065e04bc07b907b708cd07b507b304ba01b307b0065707ae04b801af07ab07a904b707a607a401a904b507a1079f079901a20798019f019d019a08c7019708c607960193064b04af04ac04a504a204a00794049d07930792049a018b049701880185049108bf078e048f063c048c017e048a078a0489063704850178078704840483078201720481077e048008b7077b016e047d0777062d047a016708b208b104790771047708ae0476) (by decide +kernel) (by decide +kernel)) (z112Ok.routeTo (v:=(q100xRight.drop 0)) (code:=0x059703f803f703f6059303f403f303f003ed03ec03ea058b03e705870969058003e0057b057909680967057203da03d9056d06fd03d6096503d503d403d30961095f03d2095d03cd03cb03c903c603c403c203c003be03ba03b803b606fc03b2056003d103ae055d03d0055b095b03cf0959095703a80955055603ce095203a7094d03a603a2039f094c039e094903c7039c03bc03bb039203900947038e038c038903b403b3037609450375036f036b036903680366036503630361054d035f054a0547035c0937035909350541035706eb06e9035409300350034c092f034b086403480345033f033d085f032b03290327032503230321031f031d031b06d906d706d509270925085708550852084e084a03120310030e030c030806d206d006cd06cc030308430841083f083d083b0839030202fe02fc02fa02f802f6083502f4053802f202f00530091d02ed052c083302ec083202e908310830082f0524051e0913082802e402e106c202dd02dc02d9082602d7090e02d302d102cf0820081e081902ca02c902c302c102bf02bd02bb02b9090806b7090702af02ad02aa02a802a602a402a202a0029e029c029a02980296090506b309030901090008fe08fc06ae08120810080e080c080806ac028c028a02880286028402820280027e06aa06a806a606a406a2027a069e0802080007fe07fc07fa07f807f607f407f207f002730271026f026d026b02670266026407ea02620260025e02e5051602e20697050f0827082402d8082202d407e507e3081c07e20816090908f208f004fd025502530252024f04f608ef024b024a0249024607e0024302400684023f07de023e07dc023b067f023804ea023507d407d2022e022c07cd07cb022a022302940221021d028d021a027c027b021502130211020f020902060204020206730200067001fd01fb026901f8026801f501f301f101ef066d01ec01ea01e801e601e401e201e0025c01dd01db01d904e007c704dd07c607c404d504ce01d404ca01d004c701cd066701ca07c301c701c601c507c201c301c0066001bd07c001bc01bb07bb07ba07b801b507b607b407b201b407b101b107af07ad01b007ac07aa07a807a707a501aa04b601a807a0079a01a301a101a0019e019b01990198019507970194019204b00649079504a304a1018f049e018e018d049b018c04980189018604920182078f078d0181048d017f078c078b0789017b04860179078807860783017401730632077f077d0170077c016f047e0778016b0774016801660773077208af047807700629) (by decide +kernel) (by decide +kernel))
def z128 : Cubes := (q112xInput.drop 13)
theorem z128Ok : Cover pMidEight .post 262 z128 :=
  (q112xDone.slice (offset:=13) (m:=262) (by decide +kernel)).apply (z112Ok.routeTo (v:=(q112xLeft.drop 13)) (code:=0x03aa03a9094f094e03a306f206ec03580933035206e6086a035106e3034f034e034d0349034206dc0923092006c702ee06c602ea091b091802e8091602df02da02d502d202cd02cc02cb081b081a06ba02c602c502c406b40261025902580696025708f608f5025608f302540250024d024c068702470244024108eb068508e9023c08e60239023608e4023308e20230067b067a022f08df022d08dd08db02280225022401ed01d7066b08d708d608d501d201ce01cb01c80666066501c401c108d101be0661065f01ba065d01b9065c01b6065a08ce01b208cc01ae01ab01a708c8079c079b019c019608c408c20190064606450643018a06410640018708c1018408c00183063d08be018008bd017d0639017c017a063608ba01770176017508b908b8017108b6016d016c08b5016a08b301690163015e01510147013a06270138062401340623013206220131061f012f061c012c061a08a7012a06190129012808a40615061401230121060f0120011f011c011b0117010f0609010c0608010801060103010000fd00f200ee00eb05fe00ea00e800e700e000df00d705f800cd05f700c300b805f505f405f305f005ee00ac05e90733073205e605e300a0009f05e105df009705dd008e008605d905d40076006b0060005f05cb05c805c505c305c105bf05bb05b905b705b605b405b205b005ae005c05ab05a805a305a2004f05a1004e003a00090008) (by decide +kernel) (by decide +kernel)) (z112Ok.routeTo (v:=(q112xRight.drop 13)) (code:=0x03ab06f80552055106fb038a054409340542093206e7053b086906e406e106e006df06ea092d032c0928092205320531052d06c50529052706c40525053506c1090f090d0915091406bd0521052006bb090b090a06b902ab069805140513051008f7050a05060692068e04fa04f804f704f405110686069508ec04f1050c04ef08e804ed08e5067e04eb08e304e8067c08e1068d068b04e708de04e608dc068107d007cf066e04e404e104d604d304d004cb04c804c504e304c204e2066308d204c008d004bf04db08cf04bd08d804da065b04bb04d9065804b90655065008c904b404b304b20662065904aa04a604b1049f049c04ae0642049904ad063f0496063e049508c504ab0490063b048e08bc048b063808bb048804a8063407850784048204a70631047f0630062e047c08b4047b062c062a0644063a0633062804700625047508a9046908a8046506200462061d0460061b045e047408a6045d061708a5045904580472061106100454060d0450044f060c060b08ab046d08aa046b060606210602061806160453044405ff043f05fd04380435042e042d074a043b043904270432074704240422041d041805ef05ec041304210420041f041b00a105e20412041605de041405dc00ab05e805d505d105e005cc040205d005c9040905c405c2040005bc05ba05b803ff05b505b305b105af05ac05cf040603fc03fb05ce05cd040305c703f903fa) (by decide +kernel) (by decide +kernel))
def z129 : Cubes := (q122xInput.drop 142)
theorem z129Ok : Cover pMidEight .post 257 z129 :=
  (q122xDone.slice (offset:=142) (m:=257) (by decide +kernel)).apply (z112Ok.routeTo (v:=(q122xLeft.drop 142)) (code:=0x03f103ee03e803e503e403e303e203e1070003df03de03dd03dc088403db06fe03d803d708830882088103b103af03ac06f9087f087e087d03a403a006f406f306f10944087b087a094308790942087808770941094008760875093f093e093d08740873093c093b0872093a09390871093806ed0870035d035a086e0355086d086b08680867034606de034308600341034006dd092b092a0929085e085d085c06db06da06d3085b085a0859085808530850084f084c084b0848084708460845084406c9091f0837083606c8091e02f1082e02e7082d082a02e6082902e302de06be02ce02c70815090608140813080a0809080608fb080508fa0804080306ab07ee07ed069b069a08f907eb07e807e708f8025b08f4068f0689068807db07da0680023a067d023402320231067706760675022b022702260674020d08da07c808d90671066f01d601d501d101b801b7065401ad06530652065101ac079e079d01a601a5064c01a4064a019108c307910790063508b0062b016501640155015401460145014101400127012600fa00f900f500ef00e400e100d405fb05fa00b700b605ed0731073000a80722072100a600a5071e071d00a4071a0719009c009900980083008200810080007d007c007300720071005e005d005b005900580057005600550054003600350033003200310030002f002e002d002a0029000a00050004) (by decide +kernel) (by decide +kernel)) (z112Ok.routeTo (v:=(q122xRight.drop 142)) (code:=0x0591058f058d0589058c0588058407020582057e0583057c0701058106ff0574056f057705760569056405620567055e05660558055405530561088003940393037903870386039a039903850384039803970381038003960395037f037e03830382037d037c03730372037b037a03710370036d036c054b0548054f086f053f054e06e5053a086c06e8093108610862092e033b033a03390338033703340333032d031903180336033503170316033203310330032f032e031503140313030a030903060305030406ce030002ff0534053906c30522051f082c082b051a053306bf090c06bc02b702b602b502b402b302b202b102b006b00293029202910290028f06a0027802770276069f069c027502740517050506930501068c05090508068306820691069007d907d80500068a067908e007d607d5021f0218021e020c020b020a020704cf04cc04e507bd07bc066a066904d70668065608cb04d204d107a307a2064f064e064d08ca04a904940493064804a4064707760775076c076b07810780077a077907540753089d0601044504520431042f074b044205fc0749074805f2073f042305eb073e073d07290728073a041e05e40725072405f10717071605ea05db05da05d805d705d60711071005d2040105ca05ad05aa05a905a705a605a505a405c605a005c0059f059e05be059d05bd059c059b059a001b05990598) (by decide +kernel) (by decide +kernel))
def z130 : Cubes := z113.append 4 z114
theorem z130Ok : Cover pMidEight .post 180 z130 :=
  z113Ok.append z114Ok
def z131 : Cubes := z115.append 176 z116
theorem z131Ok : Cover pMidEight .post 352 z131 :=
  z115Ok.append z116Ok
def z132 : Cubes := z117.append 176 z118
theorem z132Ok : Cover pMidEight .post 352 z132 :=
  z117Ok.append z118Ok
def z133 : Cubes := z119.append 176 z120
theorem z133Ok : Cover pMidEight .post 352 z133 :=
  z119Ok.append z120Ok
def z134 : Cubes := z121.append 68 z122
theorem z134Ok : Cover pMidEight .post 69 z134 :=
  z121Ok.append z122Ok
def z135 : Cubes := z123.append 176 z124
theorem z135Ok : Cover pMidEight .post 352 z135 :=
  z123Ok.append z124Ok
def z136 : Cubes := z125.append 40 z126
theorem z136Ok : Cover pMidEight .post 258 z136 :=
  z125Ok.append z126Ok
def z137 : Cubes := z127.append 468 z128
theorem z137Ok : Cover pMidEight .post 730 z137 :=
  z127Ok.append z128Ok
def z138 : Cubes := z130.append 180 z131
theorem z138Ok : Cover pMidEight .post 532 z138 :=
  z130Ok.append z131Ok
def z139 : Cubes := z132.append 352 z133
theorem z139Ok : Cover pMidEight .post 704 z139 :=
  z132Ok.append z133Ok
def z140 : Cubes := z134.append 69 z135
theorem z140Ok : Cover pMidEight .post 421 z140 :=
  z134Ok.append z135Ok
def z141 : Cubes := z136.append 258 z137
theorem z141Ok : Cover pMidEight .post 988 z141 :=
  z136Ok.append z137Ok
def z142 : Cubes := z138.append 532 z139
theorem z142Ok : Cover pMidEight .post 1236 z142 :=
  z138Ok.append z139Ok
def z143 : Cubes := z140.append 421 z141
theorem z143Ok : Cover pMidEight .post 1409 z143 :=
  z140Ok.append z141Ok
def z144 : Cubes := z142.append 1236 z143
theorem z144Ok : Cover pMidEight .post 2645 z144 :=
  z142Ok.append z143Ok
def z145 : Cubes := z144.append 2645 z129
theorem z145Ok : Cover pMidEight .post 2902 z145 :=
  z144Ok.append z129Ok
def z146 : Cubes := (q26xInput.drop 68)
theorem z146Ok : Cover pMidEight .post 108 z146 :=
  (q26xDone.slice (a:=68) (m:=108) (by decide +kernel)).cover
def z147 : Cubes := q27xInput
theorem z147Ok : Cover pMidEight .post 176 z147 :=
  q27xDone.cover
def z148 : Cubes := q28xInput
theorem z148Ok : Cover pMidEight .post 176 z148 :=
  q28xDone.cover
def z149 : Cubes := q29xInput
theorem z149Ok : Cover pMidEight .post 176 z149 :=
  q29xDone.cover
def z150 : Cubes := q30xInput
theorem z150Ok : Cover pMidEight .post 176 z150 :=
  q30xDone.cover
def z151 : Cubes := q31xInput
theorem z151Ok : Cover pMidEight .post 176 z151 :=
  q31xDone.cover
def z152 : Cubes := q32xInput
theorem z152Ok : Cover pMidEight .post 176 z152 :=
  q32xDone.cover
def z153 : Cubes := q33xInput
theorem z153Ok : Cover pMidEight .post 176 z153 :=
  q33xDone.cover
def z154 : Cubes := q34xInput
theorem z154Ok : Cover pMidEight .post 176 z154 :=
  q34xDone.cover
def z155 : Cubes := (q35xInput.drop 0)
theorem z155Ok : Cover pMidEight .post 161 z155 :=
  (q35xDone.slice (a:=0) (m:=161) (by decide +kernel)).cover
def z156 : Cubes := (q73xInput.drop 40)
theorem z156Ok : Cover pMidEight .post 136 z156 :=
  (q73xDone.slice (a:=40) (m:=136) (by decide +kernel)).cover
def z157 : Cubes := (q74xInput.drop 0)
theorem z157Ok : Cover pMidEight .post 158 z157 :=
  (q74xDone.slice (a:=0) (m:=158) (by decide +kernel)).cover
def z158 : Cubes := (q100xInput.drop 468)
theorem z158Ok : Cover pMidEight .post 44 z158 :=
  (q100xDone.slice (offset:=468) (m:=44) (by decide +kernel)).apply (z145Ok.routeTo (v:=(q100xLeft.drop 468)) (code:=0x0056005400520050004e004c004a00480046004400420040003e003c003a00380036003400320030002e002c002a00280026002400220020001e001c001a00180016001400120010000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z145Ok.routeTo (v:=(q100xRight.drop 468)) (code:=0x0057005500530051004f004d004b00490047004500430041003f003d003b00390037003500330031002f002d002b00290027002500230021001f001d001b00190017001500130011000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z159 : Cubes := (q101xInput.drop 0)
theorem z159Ok : Cover pMidEight .post 424 z159 :=
  (q101xDone.slice (offset:=0) (m:=424) (by decide +kernel)).apply (z145Ok.routeTo (v:=(q101xLeft.drop 0)) (code:=0x069f069a0698068c06880683068209400673066c066a04ed04eb066704db04d404d204d0066206590656065404bb04af04ad04ab04a904a70492048c048a0488064906470644063e091e063806330a5104780474046a04660462045a045504530451044f044d0441043d043b0b330b310b2f0b2d0b2b0b290b27043404320430042b0b250b230b210b1f0b1d042604240b1b0421062d062a06270623062108e506180616041a041806140a4504000b0d03fc03f803f003ed03eb03e503e203df03dc03d90b0a0b080b0603d503cc03ca03c70b010aff0afe0afc0afa03c003be03bc03b90af80a3f0af503b503b303af0af30af10aef03aa03a706060a3e05fe05f4039d089b03960393089003830a310a2e0a2b037b037703750370036e036803660364035b035903570ae10adf0350034c034a034803460add0adb0ad90ad703390337032b032903270325032303210ad20ad00ace031b031903140312030f030c083e05df030705d602fd082a05d1082102f50ac608190ac005cb02e302e102dd0aba02d10a0302cf02cb02c902c702c602c002be02bc0ab902b602b402b102b002ae02ad02ab02a902a7029f029e029c029a02980ab70ab60ab402930290028f028d028b0289028702850ab30281027f027e027c027b02790277027502730271026f026d026b0261025f025d025b025a0258025602540252025007e305b705b5024d02470aae0aa60aa409e202380232022a0225021d021a021802160214021207ac05a0059305920a9d09c50a9802050a9601fa01f701ee0a9401e901e40a9201df01da0a90056c056801cc01c201be01b701b301ac056101a601a0019e019901960194054a0548054501890543017e017a017601740170016b016905410a850164015e0159015701550535053109780a82052e0a7f0a7d0a7b0a75014b01420140013c013a013701350130012c0a6d01260121011f011d011b0119011701130111010a010500fb00fa00f800ef00ec00e900e600e300e100df00de00dc00da00d700d400cf00cd00cb00c900c700c500ba00b800b600b400b200b000ae00ac00aa00a800a600a400a200a0009a0518009400920090008e008c008a00880086008400820080007e007c007a00780076007400720070006e006c006a00680066006400620060005e005c005a0058) (by decide +kernel) (by decide +kernel)) (z145Ok.routeTo (v:=(q101xRight.drop 0)) (code:=0x06a005130699050b0b54050306860b500674066d066b04ee04ec066804dc04d504d304d10b4c065a0938065504bc04b004ae04ac04aa04a80493048d048b048906510b41064e04820481063909150a5204790475046b0467046304990456045404520450044e0442043e043c0b340b320b300b2e0b2c0b2a0b2804350433043104870b260b240b220b200b1e042704250b1c04220420062b0b1a0a4e06220b1506190617041b04190415040b04010b0e03fd03f903f103ee03ec03e603e303e003dd03da0b0b0b090b0703d603cd03cb03c80b020b000a400afd0afb03c103bf03bd03ba0af90af70af603b603b403b00af40af20af003ab03a8060708e205ff03a1039e039903970394038503840a320a2f0a2c037c037803760371036f036903670365035c035a03580ae20ae00351034d034b034903470ade0adc0ada0ad8033a0338032c032a03280326032403220ad30ad10acf031c031a031503130310030d0a260a22037d030402fe0a1d05d20a1603790ac70a100ac105cc02e402e202de0abb02d20a0402d002cc0356034e034502c102bf02bd0ad602b702b502b2033602af033502ac02aa02a802a00ab8029d029b02990ad50ad40ab5029402910320028e028c028a028802860acd028202800318027d0317027a02780276027402720270026e026c02620260025e025c030a0259025702550253025109ff09fd05b6024e02480aaf0aa70aa509e302390233022b0226021e021b021902170215021309fc05a1059409d50a9e09c60a9902060a9701fb01f801ef0a9501ea01e50a9301e001db0a91099e056901cd01c301d801b801b401ad056201a701a1019f019a01970195054b05490546018a0544017f017b017701750171016c016a01680a860165015f015a015801560536053209790a83052f0a800a7e0a7c0a76014c01430141013d013b013801360131012d0a6e012701220120011e011c011a011801140112010b010600fc011600f9010800ed00ea00e700e400e200e0010700dd00db010400d5010300ce00cc00ca0a5700c600bb00b900b700b500b300b100af00ad00ab00a900a700a500a300a1009b0519009500930091008f008d008b00890087008500830081007f007d007b00790077007500730071006f006d006b00690067006500630061005f005d005b0059) (by decide +kernel) (by decide +kernel))
def z160 : Cubes := (q112xInput.drop 275)
theorem z160Ok : Cover pMidEight .post 237 z160 :=
  (q112xDone.slice (offset:=275) (m:=237) (by decide +kernel)).apply (z145Ok.routeTo (v:=(q112xLeft.drop 275)) (code:=0x091d0b3f047f047e0a530918090f0b3a090e0470046f0a50046d046c0469046809060457043f042904230b170b1608e60b140b13040e040d040908e108e0040604050404040304020b1003fb08da03b203ae03ad03ac03a608a40a38089d089c038d0896038a0389038708920ae40a30088d037f037e031f031d0316030e030b083b08380aca0ac80831083008230a17081d0ac40a120ac20a0d0a0c0a0902e70abe0abc081202da081102ca026a026902680266026502640a0007e607da07d707d409ef09ee024307cb07c907c80aac0aaa0aa807bb0aa2023a023607b4023507b2022e022d07b007af022702220aa0021007a2079f09d3020e079d079c0798020c079409c90a9c09c4078909c1020a078407830a9a09ba0207077a020302020201020001f9077409b801f501f401f301f201f1076f01ec076d076b01d9075a09af01d507570756075301d2074e074a074901d10747074001ca01c8073d01c701c601c401bf01bb073301b60a8f0a8e01b001af0192098e072b018b0a8701870719018507140167016601600154015309800a810a7a0a790a780a77013401330a730a72012e012a0a6c01150a6a09560a690a670a650a6306c406c30a610a5f0a5e0a5c0a5a00d800d300d200d000c800bc0a55009c00980096) (by decide +kernel) (by decide +kernel)) (z145Ok.routeTo (v:=(q112xRight.drop 275)) (code:=0x064c064b091a0b3d063506340b3b06320631091c091b0636090c0b380914091304590458044008f808f2061f061e061d061b061a0b1906250a4c08e8062008df0a4308de08e40a4b0b1108dc03ef08c108b208b108b408ae061208a105f605f50a3c08a708940a3408a20a390ae50aeb05f7088b0ae30859084808490843084205f008390acb0ac905d905d8082405cf05e00ac5081b0ac30a0e05ce05da08140abf0abd0a0708200a15081007f907f807f507ec07eb07ea05c405c105c505b007e705ad05be07cc09ea05ab05aa0aad0aab0aa905b80aa309f807b509f407d209eb07c709e909e805a907c107ae0aa109da07a307ab05a309d2079e05a209df07960795058d0a9f058b09de059909bf09be05960a9b077d09dc07a6077909b907a009d609cf09ce0799077307720771079209c70790078d078a077f076a075b057609ae0758058309a809a1074f0768057f0748056a0766099807610760075d09b2073809a9073507510750056f056e074b099f0737055f072c071c0a880729055a07160715071b0a890161015d015c053f06f806f1052d052c0a84097b06f90a7406df06dc06da06d9013906ca052006c80a680a660a64051f051e0a620a6006b40a5d0a5b06b506a906a706a400f300d90a56009d06a10097) (by decide +kernel) (by decide +kernel))
def z161 : Cubes := (q113xInput.drop 0)
theorem z161Ok : Cover pMidEight .post 79 z161 :=
  (q113xDone.slice (offset:=0) (m:=79) (by decide +kernel)).apply (z145Ok.routeTo (v:=(q113xLeft.drop 0)) (code:=0x051505120511094d050f050e050d094b094a050c068d05090508094705070506050209420b520941050004fe04fc04fb04fa04f904f804f704f404f104f004ef0b4e0b4d04ea04e904e704e604e504e404e30b4b093d04e004df04de0b4704dd04da04d904d80b46093a04ce04cc04cb04ca093704c704c60934093304c509320b4304c204c104c0092c04ba04b804b704b604b4049f049d049004860485) (by decide +kernel) (by decide +kernel)) (z145Ok.routeTo (v:=(q113xRight.drop 0)) (code:=0x069c094e069606950694094c0692069106900693068e09480b550689068709490b530680067f067e067b068404fd0679067809440943068104f5067d067a04f6066f066e0676067504e8093e06660b4f06720671067004e10b490b48093c0669093f04e20b4a065e065d066509390657066406630b44093506530652093b0661066004c30930092f064f0b4504c409310b4204b504a0049e0491064d063f) (by decide +kernel) (by decide +kernel))
def z162 : Cubes := (q122xInput.drop 399)
theorem z162Ok : Cover pMidEight .post 113 z162 :=
  (q122xDone.slice (offset:=399) (m:=113) (by decide +kernel)).apply (z145Ok.routeTo (v:=(q122xLeft.drop 399)) (code:=0x0707015b097f097e0704097c070106ff06fe015206fa06f7097706f606f5015106f2097606f006ee015006ed014f06ec097206eb0971014d014a014906e5014806e4014706e301460145014406e1013f013e0132012f096c012b012901280125012401230110010f010e010d010c010906d306d206d006cf0969096801020101052406cb09610960095f095e06c9095d095c095b095a06c706c606c5095506bd06bc06bb06ba00ff00fe00fd06b600f700f600f500f400f200f100f000ee00eb00e800e500d600d100c400c300c200c100c000bf00be00bd0950009f06a2009e0099) (by decide +kernel) (by decide +kernel)) (z145Ok.routeTo (v:=(q122xRight.drop 399)) (code:=0x071707100540053d053c0703053a070005370530070606fc053e06fb097a06f40705053b06f3070206ef097d0975097405390538097306ea06e9014e097006e806e706e6052b096f06fd0534053306e2052a096e06e0096d06dd06db096b06d806d7096a06d50a7106de0a700a6f06d606d4052906d1052806ce05270a6b05260525096706cd09660965052305220964096306cc09620959095809570521095409530952051d06b906b80100095106b106b006af06ae06ad06ac06c206c106c006bf06be06b706ab06b306aa0a5906a80a5806a606b206a5051c051b094f051a06a3) (by decide +kernel) (by decide +kernel))
def z163 : Cubes := q123xInput
theorem z163Ok : Cover pMidEight .post 512 z163 :=
  q123xDone.apply (z145Ok.routeTo (v:=q123xLeft) (code:=0x09110910047d047c047b047a04770476047304720b390471046e090909080465046409070905090409030b370902090109000b3608ff0a4f044308fe08fd08fc0b3508fb08fa042c08f7042a08f608f508f408f308f108ee041f041e08eb041d08ea0b1808e70a480a4704160414041304110410040f040c0a44040a040804070a4203ff03fe0b0f03f708db03e403e103de03db08d90a4108d808d70b0508d603c908d508d408d308d208d108d008ca08c908c808c708c603bb08c503b808c408c308bc08bb08ba08b908b808b708b608b308b008af03a903a503a408ac03a308ab0a3d08aa08a608a50a3b0a3a08a00a37089f0aea0ae9089e0ae803a0039f039c039a03980395089a0a3603920391038f038e08970a35038c038b089303880386088f0382088e03800a2a037a037403730372088a08890888035d0887088608850882088108800a29087f034f087e087d087c087b087a08790878087708760875086c086b086a0869086808670866086508640863086208610860085f08570856085508540853085208510850084f084e08470846084508440a280311084103090acc0840083c083708350a20083408320306030503020301082e030002ff0a1f02fc082b02fa02f908270a1b02f802f708260a1a02f6082202f402f3081f02f202f1081c02f002ef0a1302ed02ec0a0f081702eb0a0a02e902e8081302e60a0602e502e002df02dc02d902d802d602d502d402d302ce02cd02c2080f080e080c080b02b3080a08090808080708060805080007ff07fe07fd07fc02920a0207f407f307f207f107f007ef07ee07ed07e902630a0107e507e4024f0ab1024c07e1024b07dd09fa07dc07d8024a09f7024909f607d609f309f207d30246024507d109ed024407ce09ec07cd07c60242024107c007bf07be07bd09e5024009e407b8023f023d023c07b6023b0237023402310230022f022c022902280224022302210220021f021c07aa07a9021107a509db09d707a1020f09d1020d09d009cd09cc079709c80793020b079109c3078c09c2078b0785020909bd09bc0208077e077c077b02040777077601ff01fd01fc01f601f001ed01eb076c01e801e701e301e201e101de01dd01dc09b301d7076507640763075f075e01d609b1075c09ad01d409ac09ab09a709a6075209a409a301d309a2074c099c01d0099b099901cf074301ce0742074101cb073e099701c901c5073a099401c101c001bd01bc099101ba073401b901b5073101b201ae072f01ab098f01aa01a901a501a401a301a2019d019c019b01980193098d098c072a07280989072507220a8a0987019101900721018f071f018e018d018c0188018609840184071301830182070f098201810180070e017d017c070b0179070a017801730172016f016e016d098101630162) (by decide +kernel) (by decide +kernel)) (z145Ok.routeTo (v:=q123xRight) (code:=0x09200648091709160646064506410640091f063b063a090d0b3e0b3c0912090b090a04610460044c045f044b045e044a045d0449045c0448045b04470446043a04450439044404380437042f0436042e08f9042d0428063008f00629062f08ed0626062e08e90a4a0a49062c0417061508ef0628041208ec06240a46041c0a4d08e308dd0b12061c03fa03f603ea03e903e803e703f503f403f303f203d803d703d403d303d203d103d003cf03ce0b0c0b0408cf08ce0b0303c603c503c403c303c208c208cd08c008cc08bf08cb08be03b708b508bd03b1060d060c060a0aee060506040603061308a90602060105fd05fc05fb06110aed061005f8060f060e05f3060b039b08ad060906080ae705f203900ae6089905f103a208a80600089508a305fa0a3305f90aec0a2d089808910381088c036d0363036203610360035f035e036c036b036a03550354035303440343034203410340033f033e033d033c033b08840874088308720871035203340333033203310330032f032e032d0873085e0870085d086f085c086e085b086d085a084d084c0858084b084a031e05ec05e805e705e605e305e205ef05de05dd05ee05ed05d705eb05ea05e90303082f05d5082d05d4083f0a2705e505e402fb0a1c082905d30a25083d08250a1905d0083a0a240a23081e0a1405e10a21081a083605dc0a110a0b083302ea05db081605cd0308082c0a1e08280a1802db02d70a0502ee081808150a0802c502c402c302c802bb02ba02a602a502a402a302a202a1080d02b9080402b80297029607fb080307fa080207f7080107f6029502830284026705c805bd05bc05ca05c90ab207e20ab007e005b405b305c707db05c609f905b205b107e805c305c207d509f505af05c007d005bf09f105ae05ac07c507c405bb05ba07c305a809fe09e605b905a707b707df09fb07de023e07d909e107cf09f007b307ca07b109e007c209e707bc07ba07b907ad059b059809dd07a8059505a605a507a405a409d40591079b0590058f059f059e09cb058e059d059c078f058c059a07880786058909bb05970588058707a709d909d8077801fe0775079a09ca0770078e058a076e09b7078709c001e6078207810780058609b609b5057c057b05850584076205790578057709b0075905750755057405730769058209a5057005810580099d056b057e099a057d074605670566076709b4057a073f09960995073c07390993075409aa057207360571099209900563073209a0074d01b1056d07300a8d01a8072e0a8c05600745074405650564073b072d055e055d055c055905580724055605530988055205510550054f071e054c0547071d098b055b071a09850727098a0726055707120711098307230a8b0555070d0554070c070905420720054e054d098607080718) (by decide +kernel) (by decide +kernel))
def z164 : Cubes := (q124xInput.drop 0)
theorem z164Ok : Cover pMidEight .post 42 z164 :=
  (q124xDone.slice (offset:=0) (m:=42) (by decide +kernel)).apply (z145Ok.routeTo (v:=(q124xLeft.drop 0)) (code:=0x0517051605140510050a050509450504050104ff04f304f204d604cf04c8092e092d04bf04be04bd04b9049c092b049b049a092a09290928048f09270926092509240923092209210484048304800b4009190a54) (by decide +kernel) (by decide +kernel)) (z145Ok.routeTo (v:=(q124xRight.drop 0)) (code:=0x069e069d069b0697068f068b068a0946067c06850b51067704d7065c04c9065f0650065b04cd0658093604b304a604b204b104a404a304a5049804a2049704a1049604950494048e06430642063d063c064a0637) (by decide +kernel) (by decide +kernel))
def z165 : Cubes := z146.append 108 z147
theorem z165Ok : Cover pMidEight .post 284 z165 :=
  z146Ok.append z147Ok
def z166 : Cubes := z148.append 176 z149
theorem z166Ok : Cover pMidEight .post 352 z166 :=
  z148Ok.append z149Ok
def z167 : Cubes := z150.append 176 z151
theorem z167Ok : Cover pMidEight .post 352 z167 :=
  z150Ok.append z151Ok
def z168 : Cubes := z152.append 176 z153
theorem z168Ok : Cover pMidEight .post 352 z168 :=
  z152Ok.append z153Ok
def z169 : Cubes := z154.append 176 z155
theorem z169Ok : Cover pMidEight .post 337 z169 :=
  z154Ok.append z155Ok
def z170 : Cubes := z156.append 136 z157
theorem z170Ok : Cover pMidEight .post 294 z170 :=
  z156Ok.append z157Ok
def z171 : Cubes := z158.append 44 z159
theorem z171Ok : Cover pMidEight .post 468 z171 :=
  z158Ok.append z159Ok
def z172 : Cubes := z160.append 237 z161
theorem z172Ok : Cover pMidEight .post 316 z172 :=
  z160Ok.append z161Ok
def z173 : Cubes := z162.append 113 z163
theorem z173Ok : Cover pMidEight .post 625 z173 :=
  z162Ok.append z163Ok
def z174 : Cubes := z165.append 284 z166
theorem z174Ok : Cover pMidEight .post 636 z174 :=
  z165Ok.append z166Ok
def z175 : Cubes := z167.append 352 z168
theorem z175Ok : Cover pMidEight .post 704 z175 :=
  z167Ok.append z168Ok
def z176 : Cubes := z169.append 337 z170
theorem z176Ok : Cover pMidEight .post 631 z176 :=
  z169Ok.append z170Ok
def z177 : Cubes := z171.append 468 z172
theorem z177Ok : Cover pMidEight .post 784 z177 :=
  z171Ok.append z172Ok
def z178 : Cubes := z173.append 625 z164
theorem z178Ok : Cover pMidEight .post 667 z178 :=
  z173Ok.append z164Ok
def z179 : Cubes := z174.append 636 z175
theorem z179Ok : Cover pMidEight .post 1340 z179 :=
  z174Ok.append z175Ok
def z180 : Cubes := z176.append 631 z177
theorem z180Ok : Cover pMidEight .post 1415 z180 :=
  z176Ok.append z177Ok
def z181 : Cubes := z179.append 1340 z180
theorem z181Ok : Cover pMidEight .post 2755 z181 :=
  z179Ok.append z180Ok
def z182 : Cubes := z181.append 2755 z178
theorem z182Ok : Cover pMidEight .post 3422 z182 :=
  z181Ok.append z178Ok
def z183 : Cubes := (q35xInput.drop 161)
theorem z183Ok : Cover pMidEight .post 15 z183 :=
  (q35xDone.slice (a:=161) (m:=15) (by decide +kernel)).cover
def z184 : Cubes := q36xInput
theorem z184Ok : Cover pMidEight .post 176 z184 :=
  q36xDone.cover
def z185 : Cubes := q37xInput
theorem z185Ok : Cover pMidEight .post 176 z185 :=
  q37xDone.cover
def z186 : Cubes := q38xInput
theorem z186Ok : Cover pMidEight .post 176 z186 :=
  q38xDone.cover
def z187 : Cubes := q39xInput
theorem z187Ok : Cover pMidEight .post 176 z187 :=
  q39xDone.cover
def z188 : Cubes := q40xInput
theorem z188Ok : Cover pMidEight .post 176 z188 :=
  q40xDone.cover
def z189 : Cubes := q41xInput
theorem z189Ok : Cover pMidEight .post 176 z189 :=
  q41xDone.cover
def z190 : Cubes := q42xInput
theorem z190Ok : Cover pMidEight .post 176 z190 :=
  q42xDone.cover
def z191 : Cubes := q43xInput
theorem z191Ok : Cover pMidEight .post 176 z191 :=
  q43xDone.cover
def z192 : Cubes := q44xInput
theorem z192Ok : Cover pMidEight .post 176 z192 :=
  q44xDone.cover
def z193 : Cubes := (q45xInput.drop 0)
theorem z193Ok : Cover pMidEight .post 112 z193 :=
  (q45xDone.slice (a:=0) (m:=112) (by decide +kernel)).cover
def z194 : Cubes := (q74xInput.drop 158)
theorem z194Ok : Cover pMidEight .post 18 z194 :=
  (q74xDone.slice (a:=158) (m:=18) (by decide +kernel)).cover
def z195 : Cubes := q75xInput
theorem z195Ok : Cover pMidEight .post 176 z195 :=
  q75xDone.cover
def z196 : Cubes := (q76xInput.drop 0)
theorem z196Ok : Cover pMidEight .post 102 z196 :=
  (q76xDone.slice (a:=0) (m:=102) (by decide +kernel)).cover
def z197 : Cubes := (q101xInput.drop 424)
theorem z197Ok : Cover pMidEight .post 88 z197 :=
  (q101xDone.slice (offset:=424) (m:=88) (by decide +kernel)).apply (z182Ok.routeTo (v:=(q101xLeft.drop 424)) (code:=0x00ec00ea00e800e300e100df00dd00d500d300cf00ce00c600c407de00ae07d700ab00a6009e009c009a00980094008c008a07cd008700850083007f007d0077068d00750074007300720070006f006e006d006b006a006900660065006300620060005e005d005c005a0057005500530050004e0049004800470046003e003b003900380037003600310026001f001e001a00180016001400120010000e000d000b000a000800070005000300010000) (by decide +kernel) (by decide +kernel)) (z182Ok.routeTo (v:=(q101xRight.drop 424)) (code:=0x00ed00eb00e900e400e200e000de00d600d400d007ea00c700c500bc00af00ad00ac00a7009f009d009b00990095008d008b00890088008600840080007e00780105007600e700dc00db00d200d100cd00cc006c00c300c2006707e1006400bd0061005f07c800b3005b0058005600540051004f004a00a007be07bd003f003c008f008e07b607b500320027007a0079001b00190017001500130011003d003a000c003000090022000600040002000f) (by decide +kernel) (by decide +kernel))
def z198 : Cubes := (q102xInput.drop 0)
theorem z198Ok : Cover pMidEight .post 508 z198 :=
  (q102xDone.slice (offset:=0) (m:=508) (by decide +kernel)).apply (z182Ok.routeTo (v:=(q102xLeft.drop 0)) (code:=0x07b107b00d5d07a807a40683079d0abf0d5a07980abb07940ab90791078f0d590ab70ab30d570d5607870aaf0780077f077e0d540aa90aa70aa60d52066c0aa40aa30667066506620660065d065b0659077407700a9f0a9e0a9a0a9709780a91064c0637062f062d0628076a06250a8a0d4f0a840a820a810a7f06200d4c061d0a7c06120610060e0604060206000d4505fa05f805f305f105e805e2075b07580a7407540a70074f0d32095f074b05d9095e0d2c05d605d40d290d280a680a66095c0a64095b0d250d23095a05bf05b505b305a205a0059e059405920591058f05880585057b05790572074807430cff0734056c07310cfd0a580cf80cf30cf1055f05500548053f053d053b053905350531052705250523051b05190515050d050b0509050004fd0cc40a470a460902071e0ca80ca70a3e0a3b0c9e04e80c9d08fb04e304db04d904d704d504d004c804c204c004be04bc04ba04b204aa04a804a6049a049804960494048904870481047a046e046c046a0465045f071d070f070d0c5a070a0c580c560c5508d10c4908cc0c3f0c3a08ca0a260c350a220c3208c808c70c2f043d042f042d04280426042404230421041f041d04180416040704050403040103ff03fd03f103e503e303d003ce03cc03ca03c803c603c403c203be03b303b103af03ad03a703940393038c0388070306fc08850bf60bee0a0b0beb0be90be8088208810bda0372087c035f035d035b035903570354034d034703430341033f033b033903330332032e032c032a03280326032403220320031e03170315030f030b030903080303030102ff02fd02fb02f602f402f202f002e702e502dc02da02d802d602d402ce02cc02ca02bf06ef06ee06e70bcd0bc30bc00bba09e90bb50baf02b7086c086b086902af02a702a5029f02970293028f028e028c0b9a0b9806d306d206d00b8e06ca02870284085d09bc027e085a026f0266026402580b5c06c30b5706bd08510b3b0b37024f02480b360845023f023a02350230022e0225022209ac021c021a0218021406b60840083f06b20211083c09a70b1a0833020d020b0209020701f701f5099e01ec01de01dc01da01d701d501d2082301ce01cc01c501c301c101bd01bb01b801b601b401b20af806a6069f069e01b00af00aeb0ae90995099309910adb0ad90ad7019f019d019b019901970196019401920812098c080e018f018d018b0189018701850181017d017b0179080d0176017201680166015d015b0159015701550153014d014b014901470800014401420140013e01380136013401320130012e012c012a01280126012401220120011e011c011a01180116011406940ac5069107ff0690098807fd07fb010e07f8010a0108010600ff00fd00fc00fa00f800f400f200f000ee) (by decide +kernel) (by decide +kernel)) (z182Ok.routeTo (v:=(q102xRight.drop 0)) (code:=0x07b2068c068807a90ac20684079e0ac00680067f0abc0795067b0aba0790067c067a06760d58067506740ab0078106730aae0671066f0aa8066e0d53066d066a06690668066606630661065e065c065a077507710aa006560a9b06550651064f064d06380630062e06290a8e06260a9206500a900a83064e0a800621061f061e061706130611060f0605060306010d4605fb05f905f405f205e905e305e10a7505dd07550a710a6e0d330a6d074c05da05d80d2d05d705d50d2a05d10a690a6705cc0a6505cb0d260d2405c505c005b605b405a305a1059f0595059305eb059005890586057c057a05730749093c0d000735056d0732056a0a5905650a4f0cf20560055105490540053e053c053a05360532052805260524051c051a0516050e050c050a050105710cf90a550a5204f50cae0ca9055c0a3f08fe08fd04e908fc04e504e404dc04da04d804d604d104c904c304c104bf04bd04bb04b304ab04a904a7049b049904970495048a04880482047b046f046d046b046604600c640c5c0a2e08d3070b045c0c57045b045a0c4a0c410c400c3b0c390a270a230c3404520451045008c6043e0430042e04290427042504a304220420041e041904170408040604040402040003fe03f2048603e403d103cf03cd03cb03c903c703c503c303bf03b403b203b003ae03a80395045e038d03890c0906fd03810bf70bef0a0c0bec0bea0a0a0be60be50bdb037303700360035e035c035a03580355034e0348034403420340033c033a087a0879032f032d032b03290327032503230321031f031803160310030c0878087703040302030002fe02fc02f702f502f302f102e802e602dd02db02d902d702d502cf02cd02cb02c00bf9087406e80be20bc40bc10bbb09fc0bd00bb002b802b303670ba8036102a802a602a002980294029002c9028d0b9b0b9906d40b950b910b8f0b8902880285028009bd027f0b6a02700267026502590b5d0b5b0b580b530b4e084b0b380250024909af02410240023b02360231022f0226022309ad021d021b021902150b2f0b2b0b3a06b302440b2709a80b1b0834020e020c020a020801f801f601f401ed01df01dd01db01d801d601d301d001cf01cd01c601c401c201be01bc01b901b701b501b30af906a706a006ac0206099d0aec0aea0add099409920adc0ada0ad801d9019e019c019a019801d40195019308130810080f0190018e018c018a018801860182098b017c017a01780177017301b10167015e015c015a015801560154014e014c014a01480146014501430141013f01390137013501330131012f012d012b01290127012501230121011f011d011b0119011701150ac7098a0ac4098901130ac3098707fc07fa07f9010b01090107010000fe07f300fb00f900f500f300f100ef) (by decide +kernel) (by decide +kernel))
def z199 : Cubes := (q113xInput.drop 79)
theorem z199Ok : Cover pMidEight .post 433 z199 :=
  (q113xDone.slice (offset:=79) (m:=433) (by decide +kernel)).apply (z182Ok.routeTo (v:=(q113xLeft.drop 79)) (code:=0x045704560a2a08cb04550c360c3304540453044f044e044d044c044a044904480c2e044404430440043f08c1043b043a0439043808c0043108bf042a041b041a0c250c2408bc08bb040d08ba0c220c2108b7040903f803f603f408b608b503f003ef03ee0c1f0c1d0c1b08af08ad08ac08aa08a90c180c160c1508a703de03dd03dc03d903d803d703d60c140c120c100c0e0c0c089e03c103c003bd03bc03b903b8089d089c08990898089708960c0a0891088f03ac03ab03aa03a903a503a403a303a2039f039e039b039a039903980397039603910390038f038e038403820c080c070c060c0508860bfd0bfb0bfa0bf80bf20bf00be70a080be30380037f037e037d0be10be00bdf037903780377037603750bdc03740bd8036f036e036c036b036a087b0369036803660364036303620350034a033e0330031c031b031303120311030602f902ed02ec02e302e102df02d302d202c40bcf0bce0bcc0bcb08730bca0bc90bc608710bc50bc209f00bbd0bbc0bb80bb70bb6086f0bb30bb202bd02bc02bb02ba02b502b402b202b10baa0ba702ae02ad02ac02ab02aa02a9086402a402a3029e029d029b029a0299029106dc06d80b9d0b9c0b930b920b900b8d0b8c0b870b8608610b840b820b810b80028a02890b7c02860b7b0283028202810b730b710b700b6f0279027802770276027402730272027108560855026c026b026a02690268026202610260025f025e025d025c0b5e06be0b560b500b4f085202570b4a0b490b480b470b460b45084f02550254084d0b3e0b3c0253084a0b39024d024b024a02460245024302420846023d023c09ae0239023808440b3202330232022c022b02290228022702240220021f021e02160b300b2c02130b29083d0b24083a09a90b210b2009a60b1e08370b160b140b120b100210083608350b0c0b0b020f06ab0b0a09a309a20b08020402030b060b050202082d0b040b030b0201fe01fc01fb01fa01f901f301f201f101f00aff0afd01ea01e801e701e601e501e401e301e201e101cb01bf01ba0af50af40af20af10aef0aee0aed0ae8099a0999099809960ae40ae30ae20ae1069a01af01ae01ad01ac01aa01a9081f081e081d081c081b081908180817081601a701a601a50ace0acc0aca0ac8018401830180017f017e0164016201600ac601120111010c010200a1002c002900280024) (by decide +kernel) (by decide +kernel)) (z182Ok.routeTo (v:=(q113xRight.drop 79)) (code:=0x0c430c420c3e07110c3d0c3708c9045d0c590c310c300c4c0c4b08cd0c460c450c440c2a0c2908c20c280c270c2d04470c2c0c2b04330432042c042b043504340c2608bd0410040f040e0c2308b908b8040b040a03f903f703f508be04150414041304120c200c1e0c1c08b008ae03ea08ab0c1a0c190c1708a803e903df08b408b308b208b103ec03eb08a00c130c110c0f0c0d089f03db03da03d503d403d303d208a608a508a408a308a208a10c0b0892089003bb03ba03b703b6089b089a08950894089303b5088e088d088c088b088a088903a103a0039d039c0385038306ff06fe0706070507040bfe0bfc06f807020701070006f70be406f60c040c030c020c010c000bff06f9087f0bdd08840bf50bf40bf30bf10bed0bd50bd4036d0bd30bd20bd1037c0bde0bd9087d0bd70bd60351034b03530331033803370336033503340307031a030e030d087602e202e002eb02ea02c506e906e606f406f306f206f106f00bc706e406e306ed06ec06eb06ea0bb906e106e00bb406df06de02be086e0bb10bc802b60bad0bab0bbf0bbe06e208670ba40ba308650ba10ba00b9f02b90bae086a0ba908680ba60ba5029206dd06d90b9e06d70b9406d106cf06db06da0b8806c906c80b850b8306c706c6028b08600b7d0b970b96085e0b760b750b740b720b8a06cc08590b670b660b65027508570b630b620b610b6008540b5f085f0b780b770263085c0b6e085b0b6b0b690b6806c406bf06c5085306bc06bb0b4c0b4b06ba0b5a0b5906c206c106c0084e0b410b400b3f0b3d0b550b520b51024e024c0847024706b908500b4d09b5023e0b340b3302560b440b430b4202340842022d08410251084908480b35022102370843021706b706b406af0b3106b8083b0b2308390b220b2e0b2d06b50b180b170b150b130b110b0f0b0e0b0d06ae06ad0b2a06b109aa0b280b260b25082f0b07082e099f0b1f0b1d0b1c08380b1901ff01fd08290828082708320831020508300b000afe01eb01e908240afc02010200082c082b082a01ef01c001e006a206a10afb0afa06aa06a906a8099b0ae70ae60ae5069b0af70af606a506a406a308210820069606950af3069c0ad60ad50ad40ad30ad2081a0ae00adf0ade0822069906980acf0acd0acb0ac901a401a301a201a101a0016501630161069307fe068e010d010300a2002d07b407b30025) (by decide +kernel) (by decide +kernel))
def z200 : Cubes := (q114xInput.drop 0)
theorem z200Ok : Cover pMidEight .post 307 z200 :=
  (q114xDone.slice (offset:=0) (m:=307) (by decide +kernel)).apply (z182Ok.routeTo (v:=(q114xLeft.drop 0)) (code:=0x068609850682067e09830982067906780981097a063b097706340632062a097406230d50097309720d4d061c061b0618096f096e096d096c096b0d4705f50d410d3f0d3d05ed05ec09680d3a05e505e4096505e00d390d38096305dc0d370d3609610d34096005d305d205d005cf05cd05c905c805c20d220958095705ad05a905a70956095509540d200d1e0d1c0d1a0d180d1605990597059609510d140d120950094e094c094a058d058b058a094709460d0e0d0c0d0b094309410582057e057d093f0d090577057505740d070d060d040d030d0109370570056e0935056b0cfe0567056605640cf605630562055e055d055b055a05590557092d0cef054b092b092a0ced0cec0ceb0cea09250924092309220ce50ce4052d052c052a091f091e0ce10cdf0cdd091c0cdb0cda0cd90cd805210520051d091609150cd50cd30cd209120cd00cce0ccc05180517051305110510050f090f0a4a0cca090c05040503090a050204fe0cc30cc20cc10cbf0cbe0cbd09070cbc0cbb0cba0cb80cb604f904f809050cb304f704f60cb209030cb00caf04f40ca404f309000ca10a3d04f204f004ef04ec04eb04ea04e704e604e204e104e004df04de04dd08f908f804cb0c9908f608f504b904b70c970c950c940c9308f208f108f00c8f0c8e0c8d04a204a108ee04a0049f0c8b0c890c870c850c830c810c7f0c7e08e808e704920490048f08e608e508e408e30c790c770c750c730c710c6f0c6d0c6b0485048404830480047f0c6a0c690c670c660479047804760475047408db08da0471047008d708d604680467046304610c5f0a310c5d0a300c540c530c520c510c4e0c4d08cf0c480c47) (by decide +kernel) (by decide +kernel)) (z182Ok.routeTo (v:=(q114xRight.drop 0)) (code:=0x07a5079f07a007970792078a078e078d07840772063c0d5106350633062b076c07680767076607630d4e0d4b0d4a0d49060b060a0609060806070d48096a0d420d400d3e05ee09690d3c0d3b05e60967075c096407570756075f09620753075207510d35075d095d0d2b0a730a720d270d2f0d2e05c3095905b005af05ae05aa05a805a605a505a40d210d1f0d1d0d1b0d190d17059a0598095309520d150d130d11094f094d094b058e058c094909480d100d0f0d0d0945094409420583057f09400d0a093e05780576093d0d08073f0d05073d0d02074a074707460745093b07410cfb0cfa09310cf70cf50cf409330cfc0a560a53092e0558054e054d054c05450544092909280927092605330ce90ce80ce70ce6092105380537053409200ce30ce20ce00cde091d0cdc091b091a0919052b0529091809170cd70cd60cd4091409130cd10ccf0ccd051f051e05140512091109100ccb090e090d0cc90505090b0cc8050804ff072c072b072a0cc00729072807270726072507240cb90cb70cb50cb40720071f0cc70cc6072e0cc50909072d0ca60ca50ca309010ca20ca00c9f090607210cb10cad0cac0cab0caa08fa0c9c0a3c0a390c9b0c9a04ce04cd04cc08f704c604c504d304d20c980c9608f408f304af0c920c910c9008ef04ae04b804b504b404b104b00c8c0c8a0c880c860c840c820c8008ea08e90c7d049e049d08ed08ec08eb0c7c0c7b0c7a0c780c760c740c720c700c6e0c6c0491048e048d048c048b08de08dd0c6808dc047e047d047c08e208e108e008df08d908d80c650a35047304720464046207120c5e07100c5b070907080c61071a0718071707160c600714) (by decide +kernel) (by decide +kernel))
def z201 : Cubes := (q124xInput.drop 42)
theorem z201Ok : Cover pMidEight .post 375 z201 :=
  (q124xDone.slice (offset:=42) (m:=375) (by decide +kernel)).apply (z182Ok.routeTo (v:=(q124xLeft.drop 42)) (code:=0x068b0986068a068907aa06870d5c06850d5b098406810ac10799067d0abd0ab80ab60ab506770ab40ab20ab106720d5506700aac0aab0aaa097f066b065f097e0aa20aa1097d06580657097b0a9d0a9c0a960a950a940653065206460645064406430642063e063d097606360975062c0a8f0627062406220a8c0a8b0a880a870a860a850a7e061a061906160a79061405ff0a780a770d440d4305f70a7605ef05e705df05de0a6f0d310d300a6c0a6b05ce05ca05c605c105ba05b905b805b70a630a6205ab059b0a61058405800a5f093a09390a5e0a5d0a5c0a5b0a5a0936056f0934093205680a54056109300cf0092f05560552054a092c0cee0a4d0543052f052e05220a4b05060a4809080a450a4404fa09040a410a400a3a04f104ed04ca04c404b604a504a404930a370a34046908d50a3208d40a2f08d208d00c500c4f0459045808ce0a290a240a210a200a1f0445044204410a1e043c04370436040c03fa03f303ed03e203e103e00a1a0a190a18039203870386088808870a140a130a110880037a0a060a040a030a020a0103710a0009ff09fd0365034f03490345033d0319030502f802e902de02d102d002c302c202c10875087209f709f609f409ec09eb09e809e509e409e309e209de09dd09dc09db09da09d909d809d709d502a202a1029c0296029509d209d109cf086209ca09c909c709c409c30b7a0b7909c009be09bb09ba027d027c0b6d0b6c027a026e026d09b9025b025a09b709b209b1025209b0022a0212083e09a409a001ee01ca01c901c801c7099701ab01a8019108110175017401710170016f016e016d016c016b016a015f015201510150014f013d013c013b013a0110010f010100f700f600e600e500da00d900d800d700cb00ca00c900c800c100c000bf00be00bb00ba00b900b800b700b600b500b400b200b000aa00a900a800a500a400a30097009600930092009100900082007c007b006800590052004d004c004b004500440043004200410040003500340033002e002b002a0023001d001c) (by decide +kernel) (by decide +kernel)) (z182Ok.routeTo (v:=(q124xRight.drop 42)) (code:=0x07af07ae07ad07ac07ab07a707a607a307a207a1079c079b079a0abe07960793078c078b0789078809800783078607850aad077d077c077b07820aa50664077a0779077807770776097c07730979076f0a990a98076e06540a93064b064a06490648064706410640063f063a06390631076b0769076d0a8d076507640a89097107620761076009700a7d0a7b0a7a0615060605fe05fd060d060c05fc05f605f005ea075a075907500966075e074e074d0a6a05db05c705c405be05bd05bc05bb05b205b105ac059d059c058705810a600740073e0938073c073b07380737073607330744074205690a570a510a50073a07390a4e0553054f05550554054705460542054105300a4c05070a4907300723072204fb072f0a430a4208ff04fc04ee04cf04c704d404ad04ac049c0a380a36047707190a330713070e070c0707071c071b0c630c6207150a2b0c380a250a2d0a2c04460a280c3c08c3044b08c508c4041103fc03fb041c03e803e703e60a1d0a1c0a1b03a6038b038a06fb06fa0a150a170a160a09037b0a070a050a120a100a0f08830a0e0a0d09fe087e0352034c03460356031d030a02fa031402e402ef02ee02c802c702c606f506e509f909f809f509ee09ed09ea09e709e609fb09fa09e109e009df09f309f209f1087009ef09d60bac086d02b008660ba209d409d309d006cb09cc09cb09c809c609c506d606d509c109bf09ce09cd0b8b086306ce06cd027b0b7f0b7e09c20b64085809b809b409b30b5409b6084c06b009ab09a509a10b09082601d108250b01099c0697069d09900ad108150814098f098e080c080b0ad0098d080808070169080a0809080608050804080308020801068f0692010407f707f607f507f407f207f107f007ef07ee07ed07ec07eb07e907e807e707e607e507e407e307e207e007df07dd07dc07d900b107db07da07d807d607d507d407d307d207d107d007cf07ce07cc07cb0081007107ca07c907c707c607c507c407c307c207c107c007bf07bc07bb07ba07b907b807b7002f00210020) (by decide +kernel) (by decide +kernel))
def z202 : Cubes := z183.append 15 z184
theorem z202Ok : Cover pMidEight .post 191 z202 :=
  z183Ok.append z184Ok
def z203 : Cubes := z185.append 176 z186
theorem z203Ok : Cover pMidEight .post 352 z203 :=
  z185Ok.append z186Ok
def z204 : Cubes := z187.append 176 z188
theorem z204Ok : Cover pMidEight .post 352 z204 :=
  z187Ok.append z188Ok
def z205 : Cubes := z189.append 176 z190
theorem z205Ok : Cover pMidEight .post 352 z205 :=
  z189Ok.append z190Ok
def z206 : Cubes := z191.append 176 z192
theorem z206Ok : Cover pMidEight .post 352 z206 :=
  z191Ok.append z192Ok
def z207 : Cubes := z193.append 112 z194
theorem z207Ok : Cover pMidEight .post 130 z207 :=
  z193Ok.append z194Ok
def z208 : Cubes := z195.append 176 z196
theorem z208Ok : Cover pMidEight .post 278 z208 :=
  z195Ok.append z196Ok
def z209 : Cubes := z197.append 88 z198
theorem z209Ok : Cover pMidEight .post 596 z209 :=
  z197Ok.append z198Ok
def z210 : Cubes := z199.append 433 z200
theorem z210Ok : Cover pMidEight .post 740 z210 :=
  z199Ok.append z200Ok
def z211 : Cubes := z202.append 191 z203
theorem z211Ok : Cover pMidEight .post 543 z211 :=
  z202Ok.append z203Ok
def z212 : Cubes := z204.append 352 z205
theorem z212Ok : Cover pMidEight .post 704 z212 :=
  z204Ok.append z205Ok
def z213 : Cubes := z206.append 352 z207
theorem z213Ok : Cover pMidEight .post 482 z213 :=
  z206Ok.append z207Ok
def z214 : Cubes := z208.append 278 z209
theorem z214Ok : Cover pMidEight .post 874 z214 :=
  z208Ok.append z209Ok
def z215 : Cubes := z210.append 740 z201
theorem z215Ok : Cover pMidEight .post 1115 z215 :=
  z210Ok.append z201Ok
def z216 : Cubes := z211.append 543 z212
theorem z216Ok : Cover pMidEight .post 1247 z216 :=
  z211Ok.append z212Ok
def z217 : Cubes := z213.append 482 z214
theorem z217Ok : Cover pMidEight .post 1356 z217 :=
  z213Ok.append z214Ok
def z218 : Cubes := z216.append 1247 z217
theorem z218Ok : Cover pMidEight .post 2603 z218 :=
  z216Ok.append z217Ok
def z219 : Cubes := z218.append 2603 z215
theorem z219Ok : Cover pMidEight .post 3718 z219 :=
  z218Ok.append z215Ok
def z220 : Cubes := (q45xInput.drop 112)
theorem z220Ok : Cover pMidEight .post 64 z220 :=
  (q45xDone.slice (a:=112) (m:=64) (by decide +kernel)).cover
def z221 : Cubes := q46xInput
theorem z221Ok : Cover pMidEight .post 176 z221 :=
  q46xDone.cover
def z222 : Cubes := q47xInput
theorem z222Ok : Cover pMidEight .post 176 z222 :=
  q47xDone.cover
def z223 : Cubes := q48xInput
theorem z223Ok : Cover pMidEight .post 176 z223 :=
  q48xDone.cover
def z224 : Cubes := q49xInput
theorem z224Ok : Cover pMidEight .post 176 z224 :=
  q49xDone.cover
def z225 : Cubes := q50xInput
theorem z225Ok : Cover pMidEight .post 176 z225 :=
  q50xDone.cover
def z226 : Cubes := q51xInput
theorem z226Ok : Cover pMidEight .post 176 z226 :=
  q51xDone.cover
def z227 : Cubes := q52xInput
theorem z227Ok : Cover pMidEight .post 176 z227 :=
  q52xDone.cover
def z228 : Cubes := (q53xInput.drop 0)
theorem z228Ok : Cover pMidEight .post 66 z228 :=
  (q53xDone.slice (a:=0) (m:=66) (by decide +kernel)).cover
def z229 : Cubes := (q76xInput.drop 102)
theorem z229Ok : Cover pMidEight .post 74 z229 :=
  (q76xDone.slice (a:=102) (m:=74) (by decide +kernel)).cover
def z230 : Cubes := q77xInput
theorem z230Ok : Cover pMidEight .post 176 z230 :=
  q77xDone.cover
def z231 : Cubes := (q78xInput.drop 0)
theorem z231Ok : Cover pMidEight .post 17 z231 :=
  (q78xDone.slice (a:=0) (m:=17) (by decide +kernel)).cover
def z232 : Cubes := (q102xInput.drop 508)
theorem z232Ok : Cover pMidEight .post 4 z232 :=
  (q102xDone.slice (offset:=508) (m:=4) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q102xLeft.drop 508)) (code:=0x0006000400020000) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q102xRight.drop 508)) (code:=0x0007000500030001) (by decide +kernel) (by decide +kernel))
def z233 : Cubes := q103xInput
theorem z233Ok : Cover pMidEight .post 512 z233 :=
  q103xDone.apply (z219Ok.routeTo (v:=q103xLeft) (code:=0x08dc030002fe02fd02fb02f902f802f602f402f302f102ef02ee02ec02ea02e702e502e402e202e008da02de02dc02db02d902d702d602d402d202cf02cd02cc02ca02c802c602c502c302c102c002be02bc02bb02b906f406f106ef0aff06ec0afe0afd0afc06e80afa0af90af806e60af50af30af10af00d880aee0d850aec0d840ae90ae80ae70d810d7f0d7d0ae10adf02b70d7a0adb0d7902b30ad702b00ad30ad102a802a602a402a1029e029c029502930291028f0ad006de06dd06dc0acc0d750d740ac60ac40ac10abf08bf0ab10aad0aab08ba0aa6028602840281027c027a08b608b502760271026e026c026a0268026602630260025d0259025406d00a9e06cc06ca06c906c60a9c0a9b0a9a0a9808ab0a960a940a930a910a8f0a8c0a8a0a8906c50252024f024d0d6e0a860a840a830d6d0a800a7f0a7d0a7b0a7608a20a74024c08a10a6c0a6b0a690a67024708a0089c02420240023e023c023a0a6402380236023402330231022d022b0226089002220220021c021a0218021602140211020e020c020a0208020602040202020001fe01fc06c306c106be06bc0a600a5e06bb0a5b0a590a580a560a540a5106b906b801fa01f80a4b0a490a470a450a4301f7087a01f401f201f006b70a3b0a39086e01ed01eb01e901e301e101df0d5d0d5901dd01db01d901d701d501d30d560d5401cb01c901c7085a0d520d50085701c301c001bc01ba01b801b601b401b201b001ae01ac01aa01a801a601a401a201a0019e019c084d01990197019501930191018f018d018b018901870185084901820180017e017c017a01780176017401720170016e0845016b01690167016501630161015f015d015b0159015701550153015106b506b406b3014f06b206b1014c0148014501430d4b0141013c01380d4901350d470d4501330130012e012c01290d430d410127012501230121011d011b0d3f0d3d0119011701150113010f010d0d3b0d390d370d35010b0d33010801070103010100ff00fd0d310d2e00fa00f600f400f200f00d2b0d2900ee00eb081600e700e500e300e1081300de00dc00da00d800d400d200d000ce00cc081000c900c700c400c200bf00bd00bb00b800b400b306af00b000ae00ad00ac00a900a700a600a400a200a0009f009e009d009c009a0098009700960094009200910090008e008c0d22008a00890088008700850083008100800d21007f0d200d1e007e007c007a00790d1d0d1b0d1a0d1800740072006f006d006c0d170d150069006800660064006200610d140a2e0d120a2c0d110060005e005d005b00590057005600550053004d004a004800460040003e003c003a003800360034003200310030002e002c002a002900270025002307da0020001e001b001900180016001400120010000e000a0008) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=q103xRight) (code:=0x08fa030102ff08f902fc02fa039602f702f5038f02f202f0038a02ed02eb02e802e608f402e302e108f102df02dd038702da02d8038202d502d302d002ce037b02cb02c902c7037602c402c2037102bf02bd036e02ba0b020b0106f00b0008d70d8f0d8e0d8d06e90afb0d8b0d8a0af70af60af40af20d890aef0d870d860aed0aeb0aea0d8308cf0d820d800d7e0ae20ae002b80d7b0adc0ad802b408ca02b10ad40ad202a902a702a502a2029f029d02960294029202900d7606df0acf0ace0acd0aca0ac90ac70ac50ac20ac00d720ab20aae08bb02890aa7028702850282027d027b0aa2027802770272026f026d026b0269026702640261025e025a02550ac30abe06cd06d60d7006c70ab30d6f0ab00a990a970aac0a950aaa0a920a900a8d0a8b0aa50a8802830250024e0aa40a870a850aa30a820a810aa10a7e0a7c0a7708a30a7502700aa00a6d08b20a6a0a6802650246089d025f0241023f025b0258089302570237023502560232022e022c0227022502530221021d021b0219021702150212020f020d020b0209020702050203020101ff01fd06c4088d088c088a0a610a5f0a5d0a5c0a5a0d670a570a550a520d660d6501fb01f90a4c0a4a0a480a460a44087c087b01f501f301f101ef0a3c0a3a0a3801ee01ec01ea01e401e201e00d5e0d5a01de01dc01da01d801d601d40d570d5501cc01ca01c801c60d530d5101c501c401c101bd01bb01b901b701b501b301b101af01ad01ab01a901a701a501a301a1019f019d019b019a01980196019401920190018e018c018a01880186018401830181017f017d017b01790177017501730171016f016d016c016a01680166016401620160015e015c015a01580156015401520a340d4f0d4e0150014e014d08370149014601440d4c0142013d01390d4a01360d480d4608250131012f012d012a0d440d420128012601240122011e011c0d400d3e011a0118011601140110010e0d3c0d3a0d380d36010c010a0109082001040102010000fe0d320d2f00fb00f700f500f300f10d2c0d2a00ef00ec00ea00e800e600e400e200e000df00dd00db00d900d500d300d100cf00cd00cb00ca00c800c500c300c000be00bc00b900b5014b014700b100af0140013a00aa00a8013400a500a300a10132012b0d230802009b00990120011f0095009301120111008f008d0d34008b07f80106010500860084008200fc0d3007f50d2d0d1f00f9007d007b00f80d280d1c0d270d19007500730070006e00e90d260d16006a00d700670065006300d60d250d240d130a2d0a2b00c6005f00c1005c005a005800ba00b70054004e00b6004900470041003f003d003b003900370035003307e007df002f002d002b07dd00280026002407db0021001f001c001a07d70017001500130011000f000b0009) (by decide +kernel) (by decide +kernel))
def z234 : Cubes := q104xInput
theorem z234Ok : Cover pMidEight .post 512 z234 :=
  q104xDone.apply (z219Ok.routeTo (v:=q104xLeft) (code:=0x055d0ca20ca10c9e0e120c9c0c980e0f09aa0552054f0c9205480541053a05380c900e0a05350c8b0c890c860c84052d0c7e0c7c0c790c77052605230c720c700c6d0c6b051e051c099e0c670c650e020c610517099b05140c5f0c5d0510050d050a05070738073607330732072f0c59072b0c55072a0c5207290dfe07280dfc0c4b0c4a0c450dfa0c430c420c3f0df70c3c050204ff0c39098c09890c350c31098804f304f104f0098704eb04e904e804e604e404df04de04dc04da0c300c2e09830c2d04d904d704d50981097f0c280c260c240c230c210c1f04d204d004cf04cd04cb097c097a0df10c1e0c1c0c190c170c150c140c120c1004c904c704c604c404c209770df00c0f0c0d0c0b0c0a0c080c060c050c030c0104c004be04bd09740bfe0bfc0def0bfa0bf804ba04b804b604b504b40bf60bf50bf30bf10bf00bee0dee04b1097104ae09700ded0beb04ad0be904aa096d04a704a507210be80be6071a0de90be30be10de50de30bdf07160bdc07140bda0de004a204a00bcf0bcd0dde0ddd049c0bc70dd9049909570491048f0bc40bc2048c04830481047f047d047b047904730471046f0bc00955046c046a04680466046404620460045e0950094e045a0bba0bb80dd50bb50bb30458045604540452094a0bb10baf09450bad0bab0ba80ba60ba40ba20ba00b9e044b044904470445044309430dd00b9d0b9b0b990b970b950b930b91043f043d043b043904370435093b0b8f0b8d0b8b0b890b870b850dcd0b840b8204330431042f042d042b0429093909370b7e0b7c0b7a0b780b760b740b720426042404220934041f0dcb0b700b6e0dc90b6c041b04190416041404120410070f0b6a070d07070b6807060b650b640b630b6207040b5a0dc20b530dc00dbd0dbb0b4b0b4904080b48040504000b4403fa03f603f303f103ef03ed03eb03e903e603e403e203e003de03db03d6091e03d103cf0db703cd03cb03c803c603c303c1091a09180db4091303b603b403b103af090e090c0b3d090a0b3b09080db203aa03a803a603a203a0039d039b09020db108fe0b3608fb0b340daf0397039403920390038d038b08f70b310dad0dac0daa038803850383037e037c0379037703740372036f07000b2f06fe0b2e0b2c06fb0b2a06fa0da70da60b260da506f90b2406f70b2306f60da40da30b1f0b1c0b1b0da00b180d9e08e60b160d9d0d9b0d990d980d970b120b0e0b0c0d9508e1036a0b0903670d9308df03630b060b04036108de035b0359035603550354035303520350034f034e034d034b034a034803470345034403420341033f033e033c033a03390337033503340332033008dd032e032c032b032903270326032403230321031f031e031c031b031903170315031403120310030f030d030b030903070b0303050302) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=q104xRight) (code:=0x055e055b0e150c9f05590c9d0c990e10055605530550054e05490542053b05390c910c8f05360c8c0c8a0c870c85052e0c7f0c7d0c7a0c78052705240c730c710c6e0c6c051f051d051a099c0c660c630c620518051605150e010c5e0511050e050b0508073b0e1607340ca009b00c5a0c580c560c540c530c510c4f0dfd05570c4c0c970c460c440df90c930c4005040c3d0503054d0c3a054c04fa0c360c3204f5054004f2053709a8098504ea053404e704e504e009a304dd04db0c880c2f0df50c83052c04d804d609a209800c7b0c270c250c760c220c2004d304d1052504ce04cc09a1097b0df20c740c1d0c6f0c180c160c6a0c130c1104ca04c8052004c504c3097809760c680c0e0c0c0c640c090c070c600c040c0204c104bf051909750bff0bfd0e000bfb0bf904bb04b904b7051305120bf70c5c0bf40bf20c5b0bef0bed04b204b004af0509096f0bec05060bea04ab04a904a804a607220deb0be7071b0be50be40be20de60de40be00bde0bdd07150bdb0bd604a304a10bd00bce0bcc0bcb049d0bc80bc6049a049304920490048e0bc3048d048404820480047e047c047a0474047204700bc109560954046b04690467046504630952045f0951094f045b0bbb0bb90bb70bb60bb40459045704550453044d0dd40bb00dd30bae0bac0ba90ba70ba50ba30ba10b9f044c044a04480446044409440dd10dcf0b9c0b9a0b980b960b940b920440043e043c043a04380436093c0b900b8e0b8c0b8a0b880b860dce0dcc0b83043404320430042e042c042a042809380b7f0b7d0b7b0b790b770b750b730427042504230421042009330b710b6f0dca0b6d041c041a041704150413041107100b6b092f07080b690b670b660dc60dc50dc40b610b5b040e0b540b520dbe0b4f0b4c0b4a04090407040604010b4503fb03f703f403f203f003ee03ec03ea03e703e503e303e103df03dc03d7091f091d03d00b42091c091b03c903c703c403c20db509190b400b3f03b703b503b203b0090f090d0b3e0db30b3c0b3a0b3903ab03a903a703a303a1039e039c09030b3808ff0b370db00b350b330398039503930391038e038c08f80b320dae0b300dab038903860384037f037d037a037803750373037007050b6008ee0b5e0b2d0b2b0b570b290dc10b280b270b510b250dbf06f80dba0b220db90b210b200b1d040a0da10b470d9f04040b170b150d9c0d9a0b130b430d9609220b0d0b0b036b03f90b0a03680d94036403f50d920b0503620360035c035a03da03d503d203ce03cc035103ca03c503c0034c03bc034903ba034603b9034303b8034003b3033d033b03ae0338033603ac03330331090b032f032d0909032a03280907032509040322032003a5031d03a4031a03180316039f03130311039a030e030c030a030808fd03060303) (by decide +kernel) (by decide +kernel))
def z235 : Cubes := (q105xInput.drop 0)
theorem z235Ok : Cover pMidEight .post 243 z235 :=
  (q105xDone.slice (offset:=0) (m:=243) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q105xLeft.drop 0)) (code:=0x07d506ad07d306ab07d006a807ca06a207c407c207be07bc07ba069a07b807b0069007ac07a907a807a60e7a068c0689068607a307a0079e0e77079b06830680067d0797079407930e74078e078c06770675066d066c066a06680666066406620660065e07850780065c077e077c0e6e0e6a06560a0c0e680652064c064a06480646064406410a09063c0a070e670639063706350a030632077a07790e6407760775077307700e600e5e062b0e5a06250621061f061d061b0618061506130e570e550e520d03060b060609f8060105ff076c076b0e4d076505fd07610e4c075e0cfd075d0e4a0e440e43075a075809ed05f70cf805f40e420cf70e3f05ee05ec05eb05e905e70e3e05e005de05dc09e50e3d0cf10e3905d605d40e380cef0ced05d005ce05cd09df0ce905c905c705c60ce705c409dd05c1075607520e34074d0ce30cdf074b0e320e300e2e05bf05bc074809cf0cda0cd80cd705b20e2c05af05ad0e2b05a305a1059f059d059b05920e280e2609c20590058c058a05880ccf0ccd0ccb0cc90cc70cc50586058209c10cc40cc20cc10cbf0cbd0cbb057f057d057b057909bb0cb90cb70cb50cb30cb105770575057309ba057009b90cb00caf0cad0cac056d056b056909b805660cab0ca90564056209b6055f074307410ca70ca50e190e17) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q105xRight.drop 0)) (code:=0x07d606ae07d406ac07d106a907cb06a306a007c30e8107bd07bb069b07b90693069107ad07aa0e7c07a70e7b068d068a06870e7907a1079f0e78079c06840681067e07980a1f0e760e75078f078d067b067a066e0679066b06690667066506630661065f07860a14065d077f077d0e6f0e6b0657065506540653064d064b06490647064506420640063d063b0a06063a0638063606340633077b0e660e650e630631077407710e610e5f062c062a062606220620061e061c0619061606140e580e560e530d04060c0607060406020600076e0a010e5b0766062e0762062d075f0cfe0cfc0e590e450cfa075b075905f905f80cf9062305f30e410e4005ef05ed061705ea05e80e5409e805df05dd09e609e40e3b0e3a05d705d509e10e370cee05d105cf060309e00cea05ca05c805fe0ce805c505c305c2075707530ce5074e0ce40ce00cde0cdd0e310e2f05c005bd09d405b60cdb0cd90e2d05b305b105b005ae05aa05a405a205a0059e059c05930e290e2709c30591058d058b05890e230cce0ccc0cca0cc80cc60587058305810e220cc30e210cc00cbe0cbc0580057e057c057a09bc0cba0cb80cb60cb40cb205780576057405720571056f0e200e1f0cae0e1e056e056c056a0568056709b70caa056505630561056009b507420ca80ca60e1a0e18) (by decide +kernel) (by decide +kernel))
def z236 : Cubes := (q114xInput.drop 307)
theorem z236Ok : Cover pMidEight .post 205 z236 :=
  (q114xDone.slice (offset:=307) (m:=205) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q114xLeft.drop 307)) (code:=0x0670066f0e710e700e6d0e6c0a0d0650064f062f0e620629062805fc09f405fb0e470e4605f605f509eb05f205f10e3305be05bb05ba09d305b905b805b705b509c605a905a80e1d0e1c0ca40e1b055c0e140e13055809ab0e0d05540c96055105470e08050f050c099709960c4e0c4d0dfb0c47099205050501050004fe098b04fb04f904f8097d04b304ac096c0dea096b096904a40de70de209610bd90de1095f095c0ddf0bd5095b049f09580dda0496049504940dd60953041e041d041809300dc80dc7092d092a09280926040f0b590b580925040d040c040b03ff0db803fd03fc03f803d8091403ad09050381038008f008ed08eb08e80b1e0da208e7036d08e3036c03650d9002e902d108d908d808d508d408d308cd0ade0add02b502af02ad02ac02ab02aa0d7702a00298029708c808c708c408c30abc0abb08c2028e028d0d7108b008af08ad08ac08aa0d6b0d690d68023b02280223088e0886088508840878087708760874087208700d620d610d600d5f0d5c0d5b08660865086408430842083e083c083b083a08330832082a0817080e0077) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q114xRight.drop 307)) (code:=0x0e730e72078b078a078307820e690a0f0a0e0a02076f0a0009ff076307600e4b0769076809ec0e490e4809f109ef074f0749075109dc075009db09da09d209d809c709c909c8073e073c0745074409b20740073f09ad09ac0e0e09af073a0e110e0c0e090999099807350dff07310730072e072d072c09900c490c4809930991098a0c3e0df809840973096e0724071f071c07260967072307200962071e071d0960095d071807170de8095909630ddb095a0bd20bd10dd704610935093109320713070c0709070e092b09290927092e07120711092c09230b5d0b5c09240dbc0b4e0b4d0b4603d9091503bb090608f308f207030da906ff08e906fd06fc0da808e408ea08e20b140d91030408db06ee06f506eb06ea06f206e706e506e408d108ce0d7c0ae60ae50ae40d7808cc0ad60ad506e106e306d708c506db06da06d908c108c00d7306ce06d306c806d106cf0d6c0a710a7008960d6a088f06c20889088808870883088208810875087308710d640d630a400a3f0a3e0a3d086f086d086c084406b6083f083d0841084008390838082f081c06b00078) (by decide +kernel) (by decide +kernel))
def z237 : Cubes := (q115xInput.drop 0)
theorem z237Ok : Cover pMidEight .post 16 z237 :=
  (q115xDone.slice (offset:=0) (m:=16) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q115xLeft.drop 0)) (code:=0x06a606a5069f069e0e830e8206980d0e069506940e7e0e7d06920a2506730672) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q115xRight.drop 0)) (code:=0x0a2a07ce0e850e8407c607c50e8007b50e7f0a2607b407b307b207b10d0a0a1a) (by decide +kernel) (by decide +kernel))
def z238 : Cubes := (q124xInput.drop 417)
theorem z238Ok : Cover pMidEight .post 95 z238 :=
  (q124xDone.slice (offset:=417) (m:=95) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q124xLeft.drop 417)) (code:=0x022a02290891021f021e021302100a630a620a4e0a4d0a420a41087901f601e801e701e601e50869086101d201d101d001cf01ce01cd085b0859085801c201bf01be085208510850084f084c0848084708460836014a08310830013f013e013b082b01370827082608230822081e081d0819081800ed0812081100b200ab080908080804080307ff07fe07fb07fa07f907f607f407f007ef0076007107ea006b07e9005200510050004f004c004b004500440043004207dc001d000d000c) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q124xRight.drop 417)) (code:=0x023d089b089908950a650892022406c006bf088b06bd0a5306ba0a500a4f0880087f087e087d086b086a086808670a370a360a350d5808630862085e0860085f0856085d0855085c08540853084e084b084a0a330a3208350a310a300d4d082e0834082d082c0829082808240821081f081b081a0a2f08150814080f080d080c080b080a0807080608050801080007fd07fc07f707f207f107f307ee07ec07ed07eb07e807e70d100d0f07e407e307e607e507e207e107de002207d907d8) (by decide +kernel) (by decide +kernel))
def z239 : Cubes := (q125xInput.drop 0)
theorem z239Ok : Cover pMidEight .post 272 z239 :=
  (q125xDone.slice (offset:=0) (m:=272) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q125xLeft.drop 0)) (code:=0x06aa06a706a40a2907c806a10a28069d069c0699069706960d0d068f068e0a23068b068806850d0b0a200682067f067c0a1d0a1b0d09067806760d08067406710a180a170d060a15065b0a13065a0a12065906580651064e0a080a050a0406300d0509fd0e5d0e5c0627062409fa0e5109f90e500d020d010e4f09f70e4e0d0009f60cff09f50cfb09f209ee05fa05f009e909e70cf60cf50cf40cf30cf20e3c09e30cf00e360cec0ceb09de0e350ce60ce109d709d609d509ce09cd09cb05b40cd60cd505ac05ab05a70cd40e2a09c40cd30e250e240cd20cd10cd009c009bf09be09bd09b3055a0c9b0c9a05550c940e0b09a90e070c8e0c8d0e0609a709a609a509a40e050e040c820c810c8009a0099f0e030c75099d0c69099a0c5709940c500c41098d04fd04fc0c3304f704f609860c2c0c2b0df409820c2a0c290df30c1b0c1a0c0009720dec096a09660965095e049e049b04980497048b048a0489048804870bbf0bbe0bbd0bbc094d094c0bb2094b09490948094709460baa0dd209420941093a09360b810b800b5f0dc30403040203fe09200b410db60917091609120911091008fc08f608f508ef08ec036908e00366035f035e035d0358035708d60d8c02b602b208cb02ae02a3029a029908c60ac80ab70ab6028c08bd028b028a02880280027f027e08b702790275027402730262025c0a9f08b108ae08a9025108a4024b024a0249024802450244024308980a660897023908940230022f) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q125xRight.drop 0)) (code:=0x07d207cf07cd07cc07c907c707bf07c107c00a2707b707b607ae07af0d0c07a507ab0a240a2207a4079d07a20a210a1e0799079a079007960a1c07950d070a190792079107840781078907880a1607870a110a100a0b0a0a0643063f063e0772076d09fe0778077709fc09fb061a061206110610060f060e060d060a060906080605076a0767075c09f309f0076409ea05e105db05e605e505e405e305e205da05d905d805d305d209e205cc05cb07540ce2074a07550cdc074c09d909cc09ca0747074609d109d009c505a605a50594059a05990598059705960595058f058e058505840ca309b409ae073d09b10c95054b054a0546054505440543053f053e053d053c0533053205310530052f052b052a0529052805220521051b073909950737098f098e0c380c370c340df60c3b04f404ef04ee04ed04ec04e304e204e1097e04d4097904bc07270719072509680bd809640bd70bd40bd30ddc0bca0bc90dd80bc5048604850478047704760475046e046d04510450044f044e045d045c044204410940093f093e093d070b070a0b560b550b5003dd092103e803d403d303bf03be03bd090109000399070207010b1a0b1908e50b110b100b0f0b080b0706ed06f308d20ada0ad908d00ae3029b08c906e206e00acb06d80ab50ab408bc0aaf0abd0aba0ab90ab808be08b808b90aa90aa808b408b306d506d406d206cb0a9d0a8e08a808a708a608a50a7a0a790a780a730a72089a0a6f0a6e089f089e) (by decide +kernel) (by decide +kernel))
def z240 : Cubes := z220.append 64 z221
theorem z240Ok : Cover pMidEight .post 240 z240 :=
  z220Ok.append z221Ok
def z241 : Cubes := z222.append 176 z223
theorem z241Ok : Cover pMidEight .post 352 z241 :=
  z222Ok.append z223Ok
def z242 : Cubes := z224.append 176 z225
theorem z242Ok : Cover pMidEight .post 352 z242 :=
  z224Ok.append z225Ok
def z243 : Cubes := z226.append 176 z227
theorem z243Ok : Cover pMidEight .post 352 z243 :=
  z226Ok.append z227Ok
def z244 : Cubes := z228.append 66 z229
theorem z244Ok : Cover pMidEight .post 140 z244 :=
  z228Ok.append z229Ok
def z245 : Cubes := z230.append 176 z231
theorem z245Ok : Cover pMidEight .post 193 z245 :=
  z230Ok.append z231Ok
def z246 : Cubes := z232.append 4 z233
theorem z246Ok : Cover pMidEight .post 516 z246 :=
  z232Ok.append z233Ok
def z247 : Cubes := z234.append 512 z235
theorem z247Ok : Cover pMidEight .post 755 z247 :=
  z234Ok.append z235Ok
def z248 : Cubes := z236.append 205 z237
theorem z248Ok : Cover pMidEight .post 221 z248 :=
  z236Ok.append z237Ok
def z249 : Cubes := z238.append 95 z239
theorem z249Ok : Cover pMidEight .post 367 z249 :=
  z238Ok.append z239Ok
def z250 : Cubes := z240.append 240 z241
theorem z250Ok : Cover pMidEight .post 592 z250 :=
  z240Ok.append z241Ok
def z251 : Cubes := z242.append 352 z243
theorem z251Ok : Cover pMidEight .post 704 z251 :=
  z242Ok.append z243Ok
def z252 : Cubes := z244.append 140 z245
theorem z252Ok : Cover pMidEight .post 333 z252 :=
  z244Ok.append z245Ok
def z253 : Cubes := z246.append 516 z247
theorem z253Ok : Cover pMidEight .post 1271 z253 :=
  z246Ok.append z247Ok
def z254 : Cubes := z248.append 221 z249
theorem z254Ok : Cover pMidEight .post 588 z254 :=
  z248Ok.append z249Ok
def z255 : Cubes := z250.append 592 z251
theorem z255Ok : Cover pMidEight .post 1296 z255 :=
  z250Ok.append z251Ok
def z256 : Cubes := z252.append 333 z253
theorem z256Ok : Cover pMidEight .post 1604 z256 :=
  z252Ok.append z253Ok
def z257 : Cubes := z255.append 1296 z256
theorem z257Ok : Cover pMidEight .post 2900 z257 :=
  z255Ok.append z256Ok
def z258 : Cubes := z257.append 2900 z254
theorem z258Ok : Cover pMidEight .post 3488 z258 :=
  z257Ok.append z254Ok
def z259 : Cubes := (q53xInput.drop 66)
theorem z259Ok : Cover pMidEight .post 110 z259 :=
  (q53xDone.slice (a:=66) (m:=110) (by decide +kernel)).cover
def z260 : Cubes := q54xInput
theorem z260Ok : Cover pMidEight .post 176 z260 :=
  q54xDone.cover
def z261 : Cubes := q55xInput
theorem z261Ok : Cover pMidEight .post 176 z261 :=
  q55xDone.cover
def z262 : Cubes := q56xInput
theorem z262Ok : Cover pMidEight .post 176 z262 :=
  q56xDone.cover
def z263 : Cubes := (q57xInput.drop 0)
theorem z263Ok : Cover pMidEight .post 157 z263 :=
  (q57xDone.slice (a:=0) (m:=157) (by decide +kernel)).cover
def z264 : Cubes := (q78xInput.drop 17)
theorem z264Ok : Cover pMidEight .post 159 z264 :=
  (q78xDone.slice (a:=17) (m:=159) (by decide +kernel)).cover
def z265 : Cubes := (q79xInput.drop 0)
theorem z265Ok : Cover pMidEight .post 56 z265 :=
  (q79xDone.slice (a:=0) (m:=56) (by decide +kernel)).cover
def z266 : Cubes := (q105xInput.drop 243)
theorem z266Ok : Cover pMidEight .post 269 z266 :=
  (q105xDone.slice (offset:=243) (m:=269) (by decide +kernel)).apply (z258Ok.routeTo (v:=(q105xLeft.drop 243)) (code:=0x01e301e10571056d0b820cb30cb10caf0b7e0cac0ca707ea07e907e801db01d907e307e201d401d101cf01cc01ca01c801c601c401c101bf01bc01b701b2056b0ca30c9f0c9e0c9c0c9a0c990c970c960b780b760c920c9001ae0b740c8b01aa01a801a601a401a301a0019e019c019b0199019601940191018f018d018b0188018601840181017d017b0178017601740c87055c0c85055a0c830c810c7f0c7d016d0b670b650b63016b016901670c790c770c75016501630161015d015b015907550754015501530151074b07490748014f014c014a01480740014501420140013e013b072f072e013701350133072b01300728012d012b012701250123072701200726011d011b0119011701140111010f010d05560c65010801060c610103010000fd00fa00f700f400ef00ed00e800e600e400e200df00dd0c5500da00d806da06d900d400d206d200cf00cb00c906ce00c200bf00bd00ba00b800b600b305530c52055200ae00ad0c5100ab00a900a800a700a500a300a200a1009f009e009c009a009900970096009300910090008e008c008b008600850083007e007d007b0075007400720c3b0071006f006d006b00630061005f005e005c005a00570055005300520051004f004e004c067b004a0048004600440043004200410040003f003d003b003a00380036003500330031002e06660664002b002900260024001a0017001400120010000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z258Ok.routeTo (v:=(q105xRight.drop 243)) (code:=0x01e401e20572056e0b830cb40cb20cb00cae0cad0ca801df01de01dd01dc01da01d701d601d501d201d001cd01cb01c901c701c501c201c001bd01b801b305700cb50cab0ca60c9d0c9b0ca50c980ca40c950b770c930c9101ce0c8e0c8c01c301a901a701bb01ba01b9019f019d01b601b501b4019501920190018e018c0189018701850182017e017c0179017701750c88055d0c86055b0c840c820c800c7e016e0b680b660b64016c016a01680c7a0c780c76016601640162015e015c015a0794018a01560154015201830180017f0150014d014b0149017a014601430141013f013c013a013901380136013401320131012f012e012c01280126012401220121011f011e011c011a0118011501120110010e010c0c66010901070c620104010100fe00fb00f800f500f000ee00e900e700e500e300e000de0b5600db00d906db00d600d500d306d300d000cc00ca00c700c300c000be00bb00b900b700b4010a0c6300b100af01020b5700ac00aa00fc06c100a600a400f606b800a000f1009d009b00ea009806ab0094009200e1008f008d00dc008700d70084007f00d1007c007600c800730c3c00c400bc006e006c00b50062006000b2005d005b00580056005406bc06bb005006b7004d06b1004b004900470045067706a306740673069c003e003c0670003900370c3300340032002f06670665002c002a00270025001b0018001500130011000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z267 : Cubes := (q106xInput.drop 0)
theorem z267Ok : Cover pMidEight .post 379 z267 :=
  (q106xDone.slice (offset:=0) (m:=379) (by decide +kernel)).apply (z258Ok.routeTo (v:=(q106xLeft.drop 0)) (code:=0x065b065906570652054e064d054b064a05470c2f054206420640063e063d0c2d0c2b053e053a0538053205300636063506330631062f0c280c25062d062b0c23052b0525052305210624061e051c0519051505130511050e050c0509050705050503061804fa04f304e60610060d06070c1f04d904d704d504d304d104cb04c504c304c204bd05fd0c1d05fb0c1b04ba04b104ad049f049a0d710490048d05f305ec0d6c048604840478047504730471046f0d660d64046d046b0d6104680463046005e205de0c0f0c0c04590457044b044904470d550d530d510d500d4e04350d4d0d4b043404320d490430042e042c0429042705d205c804250d3e041904170d39040e040c040a0d360d340d3204050403040103fe03fc03fa0d3003f703f50d2e03f203ee03eb03e803e503e105c505c105be05bb0bfa0d2803db03d703d203d00d2603ca03c80d250d230d200d1e03c10d1c0d1a03bb0d170d1503b803b60d1303b303ad03ab05b00d110d0f0be90be70be30d0b0bdf0d0a0d0803930391038f0d070389038703850d050d030380037e037c0d020d00037b03790cfe037603740372036f036d0cfd036c0bdc0368036703650360035f0359035605a4059f059d0bd10bcd0bc90cf30bc60cf10bc5034c034603440cee0339033703350cec0cea0ce80ce60ce40ce20ce0032a0cde0955032709490cda03220320031e031803160314030e030b030703030cd80bb70bb30cd60bb10baf02fb02f202f00bad0cd20cd00cce0bab02e202de02da02d302d102ce02cc05850ba20cc60b9d0cc30b9c02c802c602c30cc002bc02b602b402b002ad02aa02a802a1029f029e0b9b0294029202900285028302820280027e027d027b027902780276027405770b920cbb0b8e0b8c0b8b026f0b880267026502630261025d025b025902560254024f024c024a024802440242023f023d023a0237023502320230022c022a0226022402220220021e021c021a0217021502130211020d020b020902070203020101fd01fb01f701f501f301f101ef01ed01eb01e901e701e5) (by decide +kernel) (by decide +kernel)) (z258Ok.routeTo (v:=(q106xRight.drop 0)) (code:=0x065c065a06580653054f064e054c064b05480c3005430d9b0641063f06430c2e0c2c053f053b0539053305310b480b4706340b4506300c2a0c26062e062c0c24052c0526052405220625061f051d051a051605140512050f050d050a0508050605040b3904fb04f404e70b32061506080c2004f504d804f204d404d204ed04c604c404e804be05fe0c1e04e30c1c04bb04b204ae04a0049b0d720491048e05f405ed0d6d04870485047904760474047204700d670d65046e046c0d6204690464046105eb05df0c100c0d045a047d0477044a04480d680d540d520d630d6004670d5f0d4c046504330d4a0431042f045f042a042805d305c904260d3f041a04180d3a040f040d040b0d370d350d3304060404040203ff03fd03fb0d3103f803f60d2f03f303ef03ec03e903e603e205c605c205bf05bc0bfb0bf103dc03d803d303d10d2703cb03c90bef0d240d210d1f03c20d1d0d1b03bc0d180d1603b903b70d1403b403ae03ac05b10d2a0bf40bea0bf20be40d0c0bf00bde0d0903c7039203900d2203c6038803860d060d0403c0037f037d0d190d0103be037a0cff03ba037503730370036e0d1203b20cfc036903af0366036103a8035a035705a505a0059e0bd20bce0cf50cf40bc70cf20cf0034d034703450cef033a033803360ced0ceb0ce90ce70ce50ce30ce1032b0cdf036a032803640cdb03230321031f031903170315030f030c030803040cd90bb80bb40cd70cd50bb002fc02f302f10cd40cd30cd10ccf0ccd02e302df02db02d402d202cf02cd05860ba30cc70bae0cc40cc202ef02c702ec0cc102ea02b702b502b102ae02ab02a902a202a008720cca02dd029302910286028402d50281027f02d0027c027a02cb0277027505780b930cbc0b8f0b8d0cb902700b890268026602640262025e025c025a025702550250024d024b0249024502430240023e023b0238023602330231022d022b0227022502230221021f021d021b0218021602140212020e020c020a02080204020201fe01fc01f801f601f401f201f001ee01ec01ea01e801e6) (by decide +kernel) (by decide +kernel))
def z268 : Cubes := (q115xInput.drop 16)
theorem z268Ok : Cover pMidEight .post 443 z268 :=
  (q115xDone.slice (offset:=16) (m:=443) (by decide +kernel)).apply (z258Ok.routeTo (v:=(q115xLeft.drop 16)) (code:=0x0b530654055105500b500d9f0b4f054a05490d9d0d9c05450b4d05410540053d053c0d990b490d980d97053605350534052e052d052a0529052805270d930b420d9205200b3d0d8f051f051e05180517050b0d8b05020b360b340d890501050004ff04fe04fd04fc04f704f604ef04ee04ea04e90d870d8604e50b2e0b2c0d830d820d7e04e004df04dc04db04da04d60b290b280b2704c704c004bf0b210d7c0b200d7b0d7a0d770b1b0b1a04b504b404b30d7404b004af04ac04ab0b160b1504a40d6f0d6b0480047f047a0af60af50af20af1046604620aea0ae90d5d0ae80c110ae30ae20d5b0ae0045b0ada0d580ad60454045304520ad30ad20ad10ac9042d042b0ab80ab20ab10aaf0aae0d420aa70d41042304210d3c041d0d3b041c04140a9c03f00a6a03e703e403e30a660a620a600a590bf503e00d2903dd03d903d60a5403d403b003a703a60a2c0a2a0a230a220a1b0d0e0a1a03a20a11039f039e039d039903970a0a036b0362035d035c035b09b00bd809af0cf809ab0bd409a60bd309a40bcf0cf603510343033f0993098d098803320330097e032d032603250cdc031c031a03130312031103100309092c03060305092b0bbe092809260923030202fe02fd02f802f402eb090b08ff02e602e50ccb02e102e002dc02d902d708cb02d608c708c60cc808ba0ba408a80cc502c402c202bf02b802b20895088e02a50889029d029b0299029702960295028e028d028b028a028902880835082e08290822081a0cbd0cba02730272026d026b026a0260025f0253025202470241023c0234022f022902190805020501ff0cb608010ca901be0ca207dc0b7a07d60ca007cb0c8d01a5079f0c8a019a079a0198019707950c7b0766076507610c72075f075c0c6f07560c6d0c6b0752075007460744073e0c690147073a073801440735013d07340c67072d072c072a07290129011601130720071a07150c5f0c5e07120c5c070f070b0c5a07090707070106ff06fc06fb06f706f506f306f10c5906f006ec06ea0c5706e906e706e306e106e00c5406df06de06d706d606d506d400cd06cc06c706c606c50c4f06c20c4d06bd06b906b506b30c4a0c4906ae06ac06aa06a90c4706a806a106a00c450c43069d0088069806970c410c40069606930080068f068d068c068b068a068700790077068406830c3d06820c390c370c35067906760671066f066d066b066a06630c31002d) (by decide +kernel) (by decide +kernel)) (z258Ok.routeTo (v:=(q115xRight.drop 16)) (code:=0x065606550b520b5106510650064c0b4e0d9e06490648064606450b4c0d9a0b4b0b4a063c063b063a063906370b460d960d950d940b440c290c270b43062a062906280b41062306220d9106210b3c0d8e0510061b061a06190d8c0b38061706160b350d8a0b330d8804f904f804f104f004ec04eb06140613060f060e0b31060c060b0d7f04e40b2d0b2b0d8104dd0b2a04d004cf04ce04c804c10b22060606050604060106000d7d05fc05f90d790b1c0d760c1a04b60b190b170d7504aa04a904a805ef0aff0afc0d6a047e0af90af80af40af30aef0aec05e905e805e705e60aeb05e105e00d5e05dd0ae10d5c0d5a0adf0ad90ad80ad7045104500ad40d4f0abd0aba0ab905d005cf0d4505cd0d430ab00d460c050aaa0d3d0d400c000aa40aa204130a7b0a700a6f0a690a6705c705c00a650d2d0a610a5f0d2c0a5a0a5b0a570a560a550a350a300a2f05b505b405af05ae0d100a250a240a1f0d0d0a180a160be20a120a170a0e09d209c609bc09bb09b805a305a205a10cf90cfb05a705a60bd909ae0cfa09aa09a009990997034f03400991033303310334032e0329095a0cdd09460945031b09390937092f09300bc1092e092d059905980597059505930bb9091809170bb20913091202f6090902e708e90ccc02e408da08dd08d208cc0ba908cf058f058e0cc9058808c5058408a008ae08a1089e02b902b302c002a702a60894086f086e086c029c029a0298028f083e028c083d083c083b0583057d057a0cbf0cbe0816081b082608170b90080d080c080808070cb80cb702580251024e024608060239022e022802060200080305740caa07e105670568056c05660ca107db0c940c8f07a707a6079c079b079e0c8907960c7c076e076d0c740c7307600c710c7007570c6e0c6c0753075107470745074a0c6a073c073b073907370736073f073d0c680733073207310730012a072407250557071e07190c640c6007130c5d0710070c0c5b070a0708070207000704070306f806f606f406f206fa06f906ed06eb0c5806ef06ee06e406e20c5606e806e606e506d80c5306dd06dc00ce055406cb06c900b00c5006c30c4e06be06ba06b606b40c4c0c4b06af06ad009506b20c4806b006a706a60c4606a506a40089069f069e0c440c42069b069a00810690068e0c3f069506940692007a0078068906880c3e06860c3a0c380c36067a0678067506720c34066c066e06690c320030) (by decide +kernel) (by decide +kernel))
def z269 : Cubes := (q125xInput.drop 272)
theorem z269Ok : Cover pMidEight .post 240 z269 :=
  (q125xDone.slice (offset:=272) (m:=240) (by decide +kernel)).apply (z258Ok.routeTo (v:=(q125xLeft.drop 272)) (code:=0x08a608a508a308a202ca089d089c02c902c502c102be02bb02ba089602ac0891088f088808870886087f087e087d0879087808770874087308710870086d086808670866086308620861085d085c085b08570856085508510850084c084b084a08490848084708460845084408410840083f08370836028708330b9808310b96082d0b95082808270824082308210820081f081c0b94081908180815081308120810080f0271080a026e026c0269020f01f90b8608020b8507ff07fe07fb07fa0b810b7f07f807f607f407f107ef07ec01e007eb07e707e501d801d307df0b7d07de07dd0b7b07d807d707d307d207d107ce07cd07ca07c607c507c407bf07be07bd07ba07b907b807b501b101b001af07b007af07ab07aa01ad01ac07a507a401ab07a107a0079d01a201a1079801930b7207920791078c078b078a078507840783077f077e077c077b0173017201710b6e0b6d0b6c07770776077507710170016f0b620b610b60076907680767076407630762075d01600758015f0158074c0157014e0741072307210b5b0b5a071c010b0b590b5807170105071400ff070e00f900f300f200ec00eb00c600c500c10b5506ca06c406bf0b54008a008200700069006800670066006500640059002800210020001f001e001d001c00190016) (by decide +kernel) (by decide +kernel)) (z258Ok.routeTo (v:=(q125xRight.drop 272)) (code:=0x08b608b508b308b208af08ab08aa0b9e08a40899089f089b089a0897089802bd089002af08930892088d088c02a4088b088a02a308760875088508840883088208810880087c087b087a0860085f085e086b086a086908650864084f084e084d085a085908580854085308520b9a08430842083a08390838058205810580057f057e057c0834057b08320b990830082f0b97082c0579082b082a08250b910814081e081d080b0b8a08090811080e021001fa05760575057308040b8707fd07fc056f080007f907f70b840b8007f007f507f307f207ee07ed07e407e607e005650564056a056907da07d907d507d40b790b7c0563056207c907c807c707d007cf07cc07c307c207c107c007b407b307b207bc07bb07b707b607a907a807b10b7507ae07ad07ac0b7307a307a207990797079305610560078f078e078d055f0790055e0789078807870786077a077907780b710b700b6f078207810780077d0770076f0b6b0b6a0b69077407730772076c076b076a075e075b075a0759074f074e074d07430742055905580b5f0b5e0722071f0b5d0b5c071d071b071807160711070d0706070506fe06fd06d106d006cf055506cd06c806c006a206990691068506810680006a067e067f067d067c06680662065f0661065e06600023065d0022) (by decide +kernel) (by decide +kernel))
def z270 : Cubes := (q126xInput.drop 0)
theorem z270Ok : Cover pMidEight .post 413 z270 :=
  (q126xDone.slice (offset:=0) (m:=413) (by decide +kernel)).apply (z258Ok.routeTo (v:=(q126xLeft.drop 0)) (code:=0x054d054605440537052f0b3e0d900b3b0d8d051b0b3a0b370b2f0d850c210d8004e204e104de0b260b250b240b230b1f0b1e0d7804b904b804b70b180c180b140b130b120b110b100d730b0f0b0e0b0d0b0c0b0b04920b0a0b09048f0b080b070b050b04048c0d700b010b000d6e048b048a04890afd0c14048804830afb0afa0d690af70aee0aed0ae50c120ae4045e0d590add045d045c0adc0c0a045804560455044f0443044204410ad00d570acf043d0ace0acd0aca04370ac80ac70ac50ac40ac30ac20abf0abe0abc0abb0ab70d480ab60ab50c090ab40d470d440aac0c070aab0c030aa90c0104240aa6042204200bfe041b04160aa10aa00a9f0a9e0a9d0d380a970a960a950a910a900a8f0a8d0a8c0a880a870a860a830a820a7e0a7d0a7c0a7a0a790a780a740a730a720a710a6d0a6c0a6b03ea0a680a630bfc0a5e0a5d0bf70bf60d2b03df0bf303de03da0a530a520a5103c30a4e0a4b0a4a03bf0a490a460a450a440a400a3f0a3c0a390a380a370a360a340a3303b10a310bed03a90a2e0a2d0a2b0a270a260a210a200a1e0be60be50a1d0a1c03a403a30a1503a10be00a0f03980a0d038b038a0a0b0a090a080a070a050a040a0309ff09fe09fd09fc0bdd09f609f509f4037809f109f009ef09eb09ea09e609e509e409e109e009df09dc09db09da09d609d509d409cf09ce09cd09cc09cb09ca09c709c509c109c009bf09be09bd0bdb09b7035e09b409b303550bda09b209b10bd609ad09a909a809a509a10bca099c099b03540bc80353035209960995034e034b033e0992033c0990098f098e098c098b098709860bc409820981097a09790977097609740970096f096b096a0969096709660960095f095e095d095c095b09570956095309520951094d094c094b094809470942093e093d093c031d093b09380bc30bc2093309320931030a0bc0092a09290bbd0bba0920091e091d091c091b091a09190301091402ff02fa02f702f50910090f090c090a0908090709050903090208fc08fb08f80bac08f708f008ef0baa08ec08eb08ea08e608e508e308e208df08de08dc08db08d708d408d308d108d008ce02d808c908c808c208c108bd08bc08b908b808b408b108b00ba10ba008ad08ac08a90b9f08a7) (by decide +kernel) (by decide +kernel)) (z258Ok.routeTo (v:=(q126xRight.drop 0)) (code:=0x064f0647064406380632062706260b400b3f0620061d061c061206110c220b30060a06090d8404cd04cc04ca04c90603060205ff05f804bc05fa0b1d0c1904a704a604a504a304a204a1049e049d049c049904980497049604950494049305f705f605f505ee05f205f105f00b060b030b020c170c160c1505ea0afe04820481047c047b0af0046a05e505e405e305dc05db05da0ae70c130ae60c0b0ade0adb0c0e0ad5044e044d044c0446044504440440043f043e0d56043c043b043a0acc0acb043904380ac604360ac10ac005d905d805d705d605d505d405d105ce05cc05cb05ca0c040ab30aa80aad0c080c060c020bff0aa50aa3041f041e04120411041004150409040804070a9b0a9a0a9904000a980a940a930a9203f90a8e0a8b0a8a0a8903f40a850a840a810a800a7f03f10a770a760a7503ed0a6e05c405c305bd05ba05b90a640bfd0bf90bf80a5c0a5803d503cf03ce03cd03cc0a500a4f03c503c40a4d0a4c03bd0a480a470a430a420a410a3e0a3d0a3b0a3a03b50a320bee03aa05b805b705b605b305b20bec05ad05ac05ab0beb0a290a2803a50a190be80a140be103a00a13039c039b0a10039a039603950394038e038d038c0a0c0384038303820a060a020a010a000381037709f309f209fb09fa09f909f809f7037109e309e209ee09ed09ec09e909e809e709de09dd09d909d809d709d309d109d009c409c309c209c909c809ba09b9036309b609b5035805aa05a905a80bd7059a059c059b09a709ac0bd50bd00cf709a30bcc09a20bcb099f099e099d099a099803500994034a0349034803420341033d033b098509840983098a0989032f097809750980097f097d097c097b032c0968097309720971096e096d096c096509640963096209610950094f094e09590958095409410940093f0324094a09440943093609350934093a030d05960592059105940bbf092709250924092209210bbc0bbb091f0bb60bb509160915030002ee02ed02f9091102e902e80906090e090d08fe08fd09040901090008fa08f908ee08ed08f608f508f408f308f208f108e108e008e808e708e408d608d508d908d80ba808cd08ca0590058d058c0ba7058b058a058905870ba608c408c308c008bf08be08bb0ba508b7) (by decide +kernel) (by decide +kernel))
def z271 : Cubes := z259.append 110 z260
theorem z271Ok : Cover pMidEight .post 286 z271 :=
  z259Ok.append z260Ok
def z272 : Cubes := z261.append 176 z262
theorem z272Ok : Cover pMidEight .post 352 z272 :=
  z261Ok.append z262Ok
def z273 : Cubes := z263.append 157 z264
theorem z273Ok : Cover pMidEight .post 316 z273 :=
  z263Ok.append z264Ok
def z274 : Cubes := z265.append 56 z266
theorem z274Ok : Cover pMidEight .post 325 z274 :=
  z265Ok.append z266Ok
def z275 : Cubes := z267.append 379 z268
theorem z275Ok : Cover pMidEight .post 822 z275 :=
  z267Ok.append z268Ok
def z276 : Cubes := z269.append 240 z270
theorem z276Ok : Cover pMidEight .post 653 z276 :=
  z269Ok.append z270Ok
def z277 : Cubes := z271.append 286 z272
theorem z277Ok : Cover pMidEight .post 638 z277 :=
  z271Ok.append z272Ok
def z278 : Cubes := z273.append 316 z274
theorem z278Ok : Cover pMidEight .post 641 z278 :=
  z273Ok.append z274Ok
def z279 : Cubes := z275.append 822 z276
theorem z279Ok : Cover pMidEight .post 1475 z279 :=
  z275Ok.append z276Ok
def z280 : Cubes := z277.append 638 z278
theorem z280Ok : Cover pMidEight .post 1279 z280 :=
  z277Ok.append z278Ok
def z281 : Cubes := z280.append 1279 z279
theorem z281Ok : Cover pMidEight .post 2754 z281 :=
  z280Ok.append z279Ok
def z282 : Cubes := (q57xInput.drop 157)
theorem z282Ok : Cover pMidEight .post 19 z282 :=
  (q57xDone.slice (a:=157) (m:=19) (by decide +kernel)).cover
def z283 : Cubes := q58xInput
theorem z283Ok : Cover pMidEight .post 176 z283 :=
  q58xDone.cover
def z284 : Cubes := q59xInput
theorem z284Ok : Cover pMidEight .post 176 z284 :=
  q59xDone.cover
def z285 : Cubes := (q60xInput.drop 0)
theorem z285Ok : Cover pMidEight .post 33 z285 :=
  (q60xDone.slice (a:=0) (m:=33) (by decide +kernel)).cover
def z286 : Cubes := (q79xInput.drop 56)
theorem z286Ok : Cover pMidEight .post 120 z286 :=
  (q79xDone.slice (a:=56) (m:=120) (by decide +kernel)).cover
def z287 : Cubes := (q80xInput.drop 0)
theorem z287Ok : Cover pMidEight .post 107 z287 :=
  (q80xDone.slice (a:=0) (m:=107) (by decide +kernel)).cover
def z288 : Cubes := (q106xInput.drop 379)
theorem z288Ok : Cover pMidEight .post 133 z288 :=
  (q106xDone.slice (offset:=379) (m:=133) (by decide +kernel)).apply (z281Ok.routeTo (v:=(q106xLeft.drop 379)) (code:=0x06c306c106bf046106bc045f06ba06b8045b06b606b4045704510450044f00bb00b900b500b100ae00ad06ad00aa00a600a406ab0441043e00a106a8009d06a606a406a10436069e069b069a0431069806950693042e0691068e042b068908430841008a00880085007b0077041d0075007200710070006f006d006c006b0418006900670066041500640061068304130060005e005c0682005b00590058005606810680005500530050067f0408067d0406004e004b067c04020048004600430040003e083603fd03fc03fa003d003c003a003800320031002f002d002a0028002400230021001f001d001c001b001800170016001300120010000d0009000600040003000200010000) (by decide +kernel) (by decide +kernel)) (z281Ok.routeTo (v:=(q106xRight.drop 379)) (code:=0x06c406c206c006be06bd046006bb06b9045c06b706b50458045200be00bd00bc00ba00b6044a00af044606ae044200a700a506ac06aa043f00a206a9009e06a706a506a20848069f069c08470432069906960846042f0692068f042c068a08440842008b008900b4007c007804450076007300a9041a0440006e00a300a0043d006a009c0416043a0065006206a004140435005f005d069d040d005a0097005706970694040a005400510690067e068d0407004f004c0687067a0049004700440041003f083e041f083503fb00870086003b0039007e007d0030002e002b0029002503f803f70020001e03f603f5001903f403f3001403f20011000e000a00070005001a0015000f0008) (by decide +kernel) (by decide +kernel))
def z289 : Cubes := (q107xInput.drop 0)
theorem z289Ok : Cover pMidEight .post 294 z289 :=
  (q107xDone.slice (offset:=0) (m:=294) (by decide +kernel)).apply (z281Ok.routeTo (v:=(q107xLeft.drop 0)) (code:=0x03f00319031703e503e203e1083303dd03db082f0675067403d8067203d40304030203d202fd02fa066e03cc03c803c4066802ef02ed02eb02e702da03bc03ba066103b7065c081b065902c402c2065503ae03ac06530652080d02bf0651064f02b602ac03a90809080302a702a302a1029d0296039e03980ab10286028202800276039203910275026c02650263025c025a0250024e038d0a870a8402450241023e023c0232037f022d022b0220021e021902140212020f037c05f205ef01ed05ea05e801e401e101db01d801d501d003720371037001b501ae01a801a003620361035f058309890580076409790974097301960191018e018b0574018801860184056407440181017f0561017d017b0176035008f908f008ed0548072708ea0546054305400173017001690165016203480716015c015b050f050d070c0509050405020501015801540152014c014901480146014501430141013f013e013c013a0343070904e704e6013401320131012d012b012a01280126012401220120011e011c011a01180116011401120110010d0339033708a804d604d40895070006fd06fa04c104c004bf04bc010204ba00fe00f800f600f100ed00e900e5033303310887087a087704ad087106f804a706f506f3086a0869086706f006ee06ec08660864049c049a06ea0495049306e806e706e506e206e0048d048806de048606dc048400e004810480047e00df00de06da00dc06d9047700da00d60476047500d200d000ce00cb00c800c603270324047100c500c406d2046b00c306cf06cd0852046806cb046606c906c7) (by decide +kernel) (by decide +kernel)) (z281Ok.routeTo (v:=(q107xRight.drop 0)) (code:=0x03f1031a031803e603e303e40834067603dc083003100ac103d9082e03d50305030303d302fe02fb082a066d03cd03c502ff02f802ee02ec02e802db066303bb066203b80abd081c02d702c502c3081503af03ad02d502d2080e02c00657065002b702ad03aa080a080402a802a402a2029e0297039f03990295029c029902810277064206360292026d02660264025d027b0251024f062a0a88062602460242023f023d02330618022e022c0221021f021a021502130210037d021b021601ee05eb01e701e5020c020301d901fe01d105e205e105df01b601af01a901a103630599036005a6098a05a20765097a059f076201a3019f019b019a018a01890187018501830937018201800562017e017c01770351054a08f108ee0549072808eb0175054405410174017101780166016303490717052005180547050e0726050a05420503053f04fd016f0153014d014a0164014701610144014201400160013d013b034408be013901380135013304e1012e012c04e001290127012501230121011f011d011b01190117011501130111010e033f033808a904d7089c0896070804c706fb010b010a010901060103010000ff00f9010f00f200ee00ea00e60334088b0888087b08780701087206fe089106fc06f4088e088d086806f906ef06ed04be086504bd049b06eb0101049406e904b906e604b706e100f700f306df00f006dd00ef00ec048200eb00e800e700e4047900e3047800db00e200d700d500d400d300d100cf00cc00c900c7032803250472046e046c06d30854046a06d006ce0853046906cc046706ca06c8) (by decide +kernel) (by decide +kernel))
def z290 : Cubes := (q115xInput.drop 459)
theorem z290Ok : Cover pMidEight .post 53 z290 :=
  (q115xDone.slice (offset:=459) (m:=53) (by decide +kernel)).apply (z281Ok.routeTo (v:=(q115xLeft.drop 459)) (code:=0x06c606c504630462045d04560455084d00b7084c0320044e044b00b200b0044906b006af00ac08490444044300a806a3043804340098084506850684083f008c00830081041e007a0074041b041700630410040e040b0403083d0400083b08390837003700350033000b) (by decide +kernel) (by decide +kernel)) (z281Ok.routeTo (v:=(q115xRight.drop 459)) (code:=0x0851085004650464045e045a084f084e00b8032303220321031f031e00b3044d084b044c031d084a0448044700ab043c009f0437009a0688042a06860840042200840082031c031b0079041c0419006804120411040f0404067b0401083c083a083803f900360034000c) (by decide +kernel) (by decide +kernel))
def z291 : Cubes := q116xInput
theorem z291Ok : Cover pMidEight .post 512 z291 :=
  q116xDone.apply (z281Ok.routeTo (v:=q116xLeft) (code:=0x06110610022902280a690a680a67060f060e060d022402230222060b0a620a610217060a0a600a5f0a5c06050a5b020e020d060406030208060102060205020001ff0a570a560a550a5407af0a530a520a510a500a4907a801fd01fc01fb01fa0a470a430a420a4105f90a4005f805f705f601f201f10a3c0a3b0a3a05ee05ed0a390a3805ec01eb0a320a310a3001e80a2f0a2e0a2d01e20a280a270a2601de05e601dd01dc05e4079e01d701d601d301d20a1e0a1d0a1c07970a1b05db05da05d901cd01cc05d505d40a150a1405d305d201c905d10a0f0a0e05ce0a0d05cd05cc01c60a090a080a070a0601c20a020a0101c101c005c705c601bd01bc01b901b801b705c409fc09fb05c309fa09f909f809f709f005bf09ef05bc01b401b305b809e909e809e709e609e509e409e305b205b105b009dd09dc09db09d909d809d709d609d505ab05aa05a905a809cb09ca09c905a509c809c705a4077f09c309c009bf09be01b101b0077e09bd09bc01ac01ab09b809b701aa01a601a5059d01a2019e019d019c059b09b509b4077509ae0773077009ad09ac09a9059509a809a3059305920590058f09a1058e058d058c058b058a099909970996099505890588076609920991098d098c098b098809870986098209810582097d097c097b057f0763057e09780970096f096e01980197057a075e096d0193019205770575018d018c096a09690968096609610960095f0570056f095e095a095909580957095509540569094e056805670566094909480947094609430942093f093e093c093b05650748093a093905630936017a017903530935074109340933055e073d092e092a09290928092709260922055c0921091d055a05590556091b091a05550737055305520915054f054e0913054d0910090f090e090a0909054b09080907090609020901090008fc08fb08fa08f708f608f5072e072d072c08ef072b072a072908e9016e016d016c08e808e508e408e3053b08e008df072208d908d808d6053908d5071f08d408d308d208d108ce0530052c052b0528015e052707150526052507130522015d0711051d051c0519051705160515070e0512070d050c050b08cc0508015108cb04fc08c904fb08c608c508c404f808c208bf04f508bd04f404f108ba04ef08b804ee04ec08b7013704e504e3012f08b508b408b308b108b004dd08aa04dc08a608a508a308a208a1089f089e089d04d5089a089904d304d004cf04ce04cd06ff0890088f04c604c304c200fd00fc00f5088c04b504b40886032c0883088204b2087f087e087d087c04b004af0876087304aa04a904a806f706f6086d086c086b06f206f104a104a0049f049d0497049206e406e3048b048a0489047f047d08600474085f085e085c0470085906d606d50856046d06d10855) (by decide +kernel) (by decide +kernel)) (z281Ok.routeTo (v:=q116xRight) (code:=0x0a720a71022f0a700a6f0a6e0a6d0a6c0a6b0a6a022702260225060c0a6607b5021c0a650a640a63060906080a5e0211060706060a5d060207b3020a02090204060005ff037b037a0a5a0a590a5805fe037603750a4e07ad05fd0a4c0a4b0a4a05fc05fb05fa0a460a450a4401f701f601f501f901f805f505f405f305f105f00a3f0a3e0a3d01ef0a370a360a3501ea0a340a3305e901e90a2c0a2b0a2a05e70a2901e001df0a250a2401da05e501d405e30a230a220a210a200a1f0a1a05dc0a1901cf01ce05d80a1805d705d60a170a1601cb01ca0a130a120a110a1005d005cf01c80a0c0a0b0a0a05c905cb0a050a0401c401c30a03079101bf01be0a0001bb01ba09ff036f036e09fe09fd036c036b036a09f609f509f409f109f309f209ee09ed05bb05ba05b909ec09eb09ea05b705b605b509e205b405b309e109e009df05af05ae09de05ad05ac09da09d409d309d209ce09cd09cc09d109d009cf09c609c509c401b205a709c205a309c105a105a009bb09ba01ad059e09b9077d01a701a4059c09b6036803660365036909b30364077609b009af09b2077709b1059609ab09aa09a709a609a509a40199059109a209a0099f099e099d099c099b099a076909980768099409930587098f098e058409900586058509850984098305810980097f097e097709760975057d057c057b09720971057905780760075d0576096c035e035d035a096b096705730965096409630962095d056d095c095b056c056b095609520951056a0953094d094c0950094f094b094a0945094409410940074b074a093d0749074709380560055f0359035403580357035603550352034f0932073f09310930092f092d092c092b0925092409230920073b091f091e05580557091c0554091909180550091609170736055109120911054c091407340733090d090c090b09050904090308ff08fe08fd07310730072f08f808f408f308f208ec053e053d053c034e034d034c034b034a08e708e6034708e208e108de08dd08dc08db072108da072008d7053608cf053508d0052f052e052d053305320531052a015f052907140524052305210712051f051e0710051b070f0514051308cd051004fe0346034503420341070b08ca034008c808c708c304f904f608c004f708c108bc08bb04f304f008b904eb04ea04e804e2033c033b033a04de070708b2033608ac070308ab08af08ae08ad08a404db04da08a704d904d808a0089b04d20898089704d10893089204cc04c904c80105010400fb03350332032f032e032d04b6088a03300885088404b30889088104b1088008790875087404ae04ac04ab0870086f086e04a604a504a404a304a2049e0498049908630862048c048f048e04870485032b03290861032a03260473085d085b085a0858046f06d40857) (by decide +kernel) (by decide +kernel))
def z292 : Cubes := (q117xInput.drop 0)
theorem z292Ok : Cover pMidEight .post 94 z292 :=
  (q117xDone.slice (offset:=0) (m:=94) (by decide +kernel)).apply (z281Ok.routeTo (v:=(q117xLeft.drop 0)) (code:=0x0313030a0309030806710307030602f9066b02f402f302f202f102f002ea066402e502e402d602c602c10aba0ab902bb02ae06480ab602ab064307f60ab207f30291028f0aac0aab027e0279027806320aa70aa60aa50aa40271026802670a9f0a9e0a9d0260025f025e0a990a98062d062c0a940a930257025302520a8f06290a8e0a8d0a8c0a8b0628024c0627024b024a06250a810a80062206210a7f061c023b061b061a02370235023407c20a760a7507be023106140a730612) (by decide +kernel) (by decide +kernel)) (z281Ok.routeTo (v:=(q117xRight.drop 0)) (code:=0x0677030d067303d703d6082d082c02fc03cb0825082402f602f5066608210820081e081d065e02c903b30abc0abb0ab802b003a80ab703a603a303a00ab50ab40ab00aaf0aae0aad0638027c06370390038f0aaa0aa90aa80631026a02690aa20aa10aa002620261062e0a9c0a9b0a9a0a970a960a9502590255062b038c038b038a03890a920a910a900a8a0a89024d0a8502480a830a82062406230620061f061e061d0a7e02390236061903840a7c0a7b037e0a7a0a790a780613) (by decide +kernel) (by decide +kernel))
def z293 : Cubes := (q126xInput.drop 413)
theorem z293Ok : Cover pMidEight .post 99 z293 :=
  (q126xDone.slice (offset:=413) (m:=99) (by decide +kernel)).apply (z281Ok.routeTo (v:=(q126xLeft.drop 413)) (code:=0x0780077b059a0598077207710597076e076d076a0767075f075a07590190018f075707560754057207520751074f074e074c07450742055d073c0739073807320172016801670724053a071d071b071a07190718015a01590157015601550150014f014b04fa04ed0136013004df08b60704070204ca010c0108010700fa00f4049000e100dd047a00d900d800ca06d700c200c100c000bf06b1009b009900960095042900940093009200910090008f008e008d0080007f0052004d004a0045004200270022) (by decide +kernel) (by decide +kernel)) (z281Ok.routeTo (v:=(q126xRight.drop 413)) (code:=0x0782077c03670774077a077907780594076f076c076b0761075c075b01950194035c035b0758075507530571056e0750074d074607430740073e073a055b07350545016b016a07250723071e05380537071c0534051a0511050705060505050004ff014e070a04f204e904e4033e033d07050706089404cb04c504c404bb04b804960491048306db047c047b00cd06d8045906b30454045306b2043b043904330430068c068b042d04280427042604250424042304210420040c0409040503ff03fe002c0026) (by decide +kernel) (by decide +kernel))
def z294 : Cubes := (q127xInput.drop 0)
theorem z294Ok : Cover pMidEight .post 192 z294 :=
  (q127xDone.slice (offset:=0) (m:=192) (by decide +kernel)).apply (z281Ok.routeTo (v:=(q127xLeft.drop 0)) (code:=0x0679067803eb03ea031603150314031203110832030e0831030b0670082b03010abf0300066f08270826066a066902f70667082308220abe081f02e902e602e102e002dd02dc0660065f065d02d902d8081a0818081702d1065802cd02cc065602c802c70816081308120811081002be02bd02bc064e064d080c064c064b064a02af0649080b080608050802080102a6080007ff07fe07fd07fc07fb0298064507fa064407f807f707f507f40ab30293029007ee0640063f07ed028b028a028907ec07eb07ea0285028407e9027f07e807e7027a07e6063507e507e4063407df07de07dd07dc0aa307db02720270026f026e07d607d507d4062f0258025407d307d107d007cf024407cc07cb024007c9023807c8061707c707c607c50a7d0a7707bf06150a7407bd07bc07b807b707b6022a021807b20207020107b107b007ae07a907a70a4807a607a507a301f301ec01e307a1079f079d05e0079a0799079807940793079205ca05c8078f078c078b05c205c105be05bd0786078407830781) (by decide +kernel) (by decide +kernel)) (z281Ok.routeTo (v:=(q127xRight.drop 0)) (code:=0x03ef03ee03ed03ec03e903e803e703e003df03de030f03da030c03d103d003cf03ce0ac008290828066c03ca03c903c703c603c303c203c103c003bf066502e302e202df02de03be03bd03b903b603b5065b0819065a02d402d302d002cf02ce02cb02ca03b403b203b103b00814065403ab080f02ba02b902b802b502b402b302b202b103a703a503a40808080702aa02a9064702a5064602a0029f029b029a03a203a1039d039c039b039a07f9029407f207f107f007ef0641028e028d028c063e063d063c02880287063b0283063a0639027d03970396039503940393038e07e307e207e1063307e00274027307da07d9063007d807d7026b025b025603880a8607d20249024707ce07cd024307ca023a038603850383038203810387038007c407c307c1061607c007bb07ba07b90230021d07b4020b02020379037803770a4f0a4d07ac07ab07aa07a401f401f001e607a207a00374037305de079c079b0795079605dd01c701c5079005c5036d078e078d078a07890788078705c00785) (by decide +kernel) (by decide +kernel))
def z295 : Cubes := z282.append 19 z283
theorem z295Ok : Cover pMidEight .post 195 z295 :=
  z282Ok.append z283Ok
def z296 : Cubes := z284.append 176 z285
theorem z296Ok : Cover pMidEight .post 209 z296 :=
  z284Ok.append z285Ok
def z297 : Cubes := z286.append 120 z287
theorem z297Ok : Cover pMidEight .post 227 z297 :=
  z286Ok.append z287Ok
def z298 : Cubes := z288.append 133 z289
theorem z298Ok : Cover pMidEight .post 427 z298 :=
  z288Ok.append z289Ok
def z299 : Cubes := z290.append 53 z291
theorem z299Ok : Cover pMidEight .post 565 z299 :=
  z290Ok.append z291Ok
def z300 : Cubes := z292.append 94 z293
theorem z300Ok : Cover pMidEight .post 193 z300 :=
  z292Ok.append z293Ok
def z301 : Cubes := z295.append 195 z296
theorem z301Ok : Cover pMidEight .post 404 z301 :=
  z295Ok.append z296Ok
def z302 : Cubes := z297.append 227 z298
theorem z302Ok : Cover pMidEight .post 654 z302 :=
  z297Ok.append z298Ok
def z303 : Cubes := z299.append 565 z300
theorem z303Ok : Cover pMidEight .post 758 z303 :=
  z299Ok.append z300Ok
def z304 : Cubes := z301.append 404 z302
theorem z304Ok : Cover pMidEight .post 1058 z304 :=
  z301Ok.append z302Ok
def z305 : Cubes := z303.append 758 z294
theorem z305Ok : Cover pMidEight .post 950 z305 :=
  z303Ok.append z294Ok
def z306 : Cubes := z304.append 1058 z305
theorem z306Ok : Cover pMidEight .post 2008 z306 :=
  z304Ok.append z305Ok
def z307 : Cubes := (q60xInput.drop 33)
theorem z307Ok : Cover pMidEight .post 143 z307 :=
  (q60xDone.slice (a:=33) (m:=143) (by decide +kernel)).cover
def z308 : Cubes := (q61xInput.drop 0)
theorem z308Ok : Cover pMidEight .post 136 z308 :=
  (q61xDone.slice (a:=0) (m:=136) (by decide +kernel)).cover
def z309 : Cubes := (q80xInput.drop 107)
theorem z309Ok : Cover pMidEight .post 69 z309 :=
  (q80xDone.slice (a:=107) (m:=69) (by decide +kernel)).cover
def z310 : Cubes := q81xInput
theorem z310Ok : Cover pMidEight .post 176 z310 :=
  q81xDone.cover
def z311 : Cubes := (q82xInput.drop 0)
theorem z311Ok : Cover pMidEight .post 60 z311 :=
  (q82xDone.slice (a:=0) (m:=60) (by decide +kernel)).cover
def z312 : Cubes := (q93xInput.drop 0)
theorem z312Ok : Cover pMidEight .post 2 z312 :=
  (q93xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z313 : Cubes := (q107xInput.drop 294)
theorem z313Ok : Cover pMidEight .post 218 z313 :=
  (q107xDone.slice (offset:=294) (m:=218) (by decide +kernel)).apply (z306Ok.routeTo (v:=(q107xLeft.drop 294)) (code:=0x070a055500b100ad00ab00a9055307060704054f054d054b070207010548070006ff0542053e053a053605320530052e00a700a300a101c00398052905240521051f051c06fa051805120510050a050404fe04f3009b01bc01bb01ba01b804f101b706f404ef04ee01b604ec04ea04e906f304e704e504e404e206f104df04de06ee04db04d904d504d304cf06eb06e904c406e70096009400920091008f01b504c204be04bd04b904b704b304b004ae008c008a008801b0035704a706de04a304a0049d0499049506da03450344034300830081007f007c01ab01aa048a048901a8048804860485048304820480047e047c047a0478047504730470046e06d706d606d406d203140311007600750074030d0072006f006d006b0460045f045d045906ce044f06cc02ea00680064006201a201a0019e02e802e406c5043a06c206bf005e019801970054005200510050004f06bb06ba06b9042a06b80428042606b7004700460195004401940041003f003d003c003900380036003400320030002f002e002c0026002500230021001f001d001c001900180015001400110010000d000b00080006000500040003000200010000) (by decide +kernel) (by decide +kernel)) (z306Ok.routeTo (v:=(q107xRight.drop 294)) (code:=0x070b055600b500ae00b300aa0554070705510550054e054c0703054a0549054705440543053f053b0537053306fd052f00a800a400a2052d052c052a052505220520051d051a06f9051306f8050b050504ff04f4009c01bf01bd052801b905260389052304f006fb04ed051e04eb051b04e8051904e6051704e3051106f0050f06ef050904da050304d404fd06f706ea04f206e8009a0099009300980090037004c304bf06e504ba04b804b404b104af008d008b0089035804a904a804a604a404a1049e049a049606db008700860085008400820080007d01ac01af06df04a501a904a20487049f0484049c04810498047d0494047904910474048e046f06d906d806d506d3007e007b007a00790078007300770070006e006c046106d0045e045a06cf045006cd006a00690065006301a301a1044b0448044006c6043b06c306c0005f019900560055005302b602b102ac06c806c706c4043906c10438042706be0048005901960045004300420040003e028b003a06b500370035003302840281027e002d0027003b0024002200200031027a001a02790016027800120277000e000c00090007001e001b00170013000f000a) (by decide +kernel) (by decide +kernel))
def z314 : Cubes := (q108xInput.drop 0)
theorem z314Ok : Cover pMidEight .post 371 z314 :=
  (q108xDone.slice (offset:=0) (m:=371) (by decide +kernel)).apply (z306Ok.routeTo (v:=(q108xLeft.drop 0)) (code:=0x027502730271026f026d026a026702660264026302610191018e025f018b025b025801890187025502530181024a024907cf017002430241023f023c07cc016907cb06b20239023606b006ae015e023407c9022d01570155022c022a07c10224022207bf06aa015006a906a7014c014a022007bd021c06a5021a07ba06a307b7014507b50404014202180213021107b007ae07ab013c07a901390134020f020d020b020907a502070205020407a407a207a1069e013203f4079f069d012f03f1079d079b012d012b079a0798012a0128079707960126012501220202079507910790078e011e03ea078c03e9078a011b0119011601fb01f907860784069607800693077c01120779077607740692010f03e20770010c068f010801f301f101ee01ea076c076a068c068b076706890765076306880761075f075e075c010103dd0687075b0685068300fe00fd03db06820680067f067d00fc03da00f9067c067a00f800f606790759067700f300f203d800f000ed00eb01e70675067307580670066e0756066c066b06690754066707520665066300e5075000e30661065f03cf00de01e4074d074b0746074406590656074106540651064e064806440641063d00d8063a063900d6063700d103c501d8063306310738062f062d0737062b07360734062a06280627062606250623062207320620061e0731061c061b061906170616061403c2061306120610060f060e060c03bf060a06080607072e0603060200cc060005fe00c703ba00c5072b05fc072905fb05f90727072505f605f405f205f005ee05ec05ea05e805e605e305e105de05da072205d500bc01d301d105d3071f05cb071c071905c705c505c305c005bd05ba05b705b405b105ae05ab05a805a505a0059c0598059400b801ca0592071501c50591059001c3058e07130711058c058a058905870586058405830710070f0580057f057d057c057b057a05780577070d0575057305720570056f056d056c056a056905670565056305620560070c055b0557) (by decide +kernel) (by decide +kernel)) (z306Ok.routeTo (v:=(q108xRight.drop 0)) (code:=0x0276027402720270026e026b0268026c0265026902620193018f0260018c025c0259018a0188025a02540185024b041c07d00171024802420419024407ce016a07cd06b3023a041306b106af015f023507ca022e015801560232022b07c2015d022307c006ab015106ad06a80154014b022107be021d06a6021b014906a407b8014607b60144014302190214021207b106a207ac013d07aa013a01350402020e0400020a07b20210020603f907af07a307ad069f0140013f07a0079e013b012e07a8079c0138012c06a107990137012903fb069c01270133012303ef069a079203ec078f011f03eb078d011d078b011c011a011701fc01fa0787078507810115077f077d0113077a077703e40772011003e30690010d076e010903e701f201f501eb0695076b068d0694077e0766077b07640762077807600775075d01110100077306860691068400ff010e03dc07710681076f067e010b00fb00fa068e067b010a00f7075a03e1067800f4010500f1010400ee00ec01e80676067406720671066f0757066d0755066a03d3066807530666066400e6066200e4074f066000e000df01e5074e074c07470745065a06570742073f0652064f064906450642063e00d9063b073c00d7073b00d2074a01d90634074306300658062e0655062c0740073503cc06290653073306500624064d0621064a061f03ca061d0647061a06180643061503c8073006400611063f063c060d00da073d0609063806060636072d00d4060105ff00c800c600d0072c05fd072a072805fa05f8072605f705f505f305f105ef05ed05eb05e905e705e405e205df05db05d705d600bd01d401d205d405d005cc071d071a05c805c605c405c105be05bb05b805b505b205af05ac05a905a605a107160599059500b901cc05d2072001c605cf05cd01c405ca071b071205c9058b071805880717058505c2058205bf058105bc057e05b9070e05b6057905b3057605b0057405ad057105aa056e05a7056b05a40568059f0564059b05610597055c0593) (by decide +kernel) (by decide +kernel))
def z315 : Cubes := (q117xInput.drop 94)
theorem z315Ok : Cover pMidEight .post 153 z315 :=
  (q117xDone.slice (offset:=94) (m:=153) (by decide +kernel)).apply (z306Ok.routeTo (v:=(q117xLeft.drop 94)) (code:=0x019007d7018607d607d507d4018401830182017e017d041e024d017901780177017601730172016e016d016c016b01650164016301610160015b015a015207bc07bb0148014707b407b303fe0141013e013603fc01310130012401ff01210120011803e803e60783078201140106076d00f500ef03d400e103ce01e0074801dd0632073a073903c303c000ce00cd00cb00ca00c900c303b903b803b7072300c100bf00be05d1072100bb00ba00b700b403b203b1071403a600b003a300af03a100ac039c00a600a506fc038f038b00a0009f009e009d038606ec037f0379037803730372037106e206e006dc034103310330032c032b030f0071030c03080304030102fe02ee02ec02e702e002dd06c902cb02c906bc005a02be02ba029a02980296029402920290028e004b02850282027f) (by decide +kernel) (by decide +kernel)) (z306Ok.routeTo (v:=(q117xRight.drop 94)) (code:=0x01920257041f02520251025007d307d207d10180017f024f024e017b017a0246024501750174016f023e041704160168016701660412041107c807c70409021f021e040507b902160215040103ff03fd07a707a603f803f703f00203079407930789078801f601f801f703e5010701f403d903d703d500e201e301e6074901df01dc01db01da03c403c103be00cf03bd03bc03bb00c401d701d601d5072400c200c003b601d001cf03b503b403b300b601cb01c801c703a70709070803a503a403a2039f039a039901be0393038d038a038c06f606f5038706ed0383037d037c0377037606e606e306e106dd01ad03360335032f032e0312030e06d1030903070305030002ef02ed02e902e502df06ca02cc02ca06bd02c702c202bd029b02990297029502930291028f06b6028602830280) (by decide +kernel) (by decide +kernel))
def z316 : Cubes := (q127xInput.drop 192)
theorem z316Ok : Cover pMidEight .post 262 z316 :=
  (q127xDone.slice (offset:=192) (m:=262) (by decide +kernel)).apply (z306Ok.routeTo (v:=(q127xLeft.drop 192)) (code:=0x0421018d042006b4017c041b041a0418041504140162041007c607c507c4040f040e040d040c06ac040a07c30153040804070406040303fa06a003f303f201fe069b069903ed069703e003df068a07680103010203d603d2075103d103d0065d065c065b064c064b073e064603c703c600d306350605060405e005d905d8071e05ce059e059d059603b0058d056603ab03aa03a9055a0559055800b2070505520541054005390538053106fe039d039b0527050e050d050c050205010500039504f804f704f6039204f50390038e04dd04dc038804d204d104d004c904c804c704c604c503810380037e037a0097009504c104c004b604b506e4036e036b04ac03680366036403630361035f035d035a0359008e04ab04aa03540353049704900350048f034e034c034b03490347048b03460342033e047b033c033a033704720471046d0332046c032d032903280467046603220321031f031e031c0464031a031803170315031303100463030b0462030a04580457030202ff02fc0454045302f802f602f402f302f102f004510067006606cb044a0449006104430442044102e302e102de02db043d043c02d702d502d302d102cf02ce02cd0060005d005c005b019b043202c30058005702c002bf02bc02bb02b802b702b2042d02af02ad02aa02a902a702a402a302a102a0029f029e0429029c004e004d004c004a004902880287002b002a00290028) (by decide +kernel) (by decide +kernel)) (z306Ok.routeTo (v:=(q127xRight.drop 192)) (code:=0x025e025d0256024c041d02470240023d023b02380237023302310230022f015c015902290228022702260225040b014f014e014d0217020c020803f603f50201020001fd03ee069801f001ef01ed01ec076903de01e900ea00e900e800e701e201e1065e00dd03cd00dc03cb03c900db00d501de072f060b05e505dd05dc01ce01cd05a305a2059a01c9058f03af03ae03ad03ac055f055e055d03a801c201c105460545053d053c0535053403a0039e052b051605150514050805070506039704fc04fb04fa039604f90394039106f204e104e004d804d704d604ce04cd04cc04cb04ca038503840382037b0375037401b401b304bc04bb036f04b2036d04ad036c036a03690367036503600362035e035c035b01b201b103560355049b0352049304920351034f034d034a048d048c034801ae0340047f033f033d033b047704760339033803340333046b032a046a04690327032603250468032403230320031d0465031b0319031601a701a601a501a4045c045b0306030302fd0456045502fb02fa02f902f702f5045202f202eb044e044d044c019f019d044704460445044402e602e202dc043f043e02da02d902d802d602d402d202d0043702c804360435019c04340433019a02c602c502c4043102c1043002b9042f02b502b402b302b0042e02ae02ab042c02a802a602a502a2042b029d042504240423028d028c028a02890422027d027c027b) (by decide +kernel) (by decide +kernel))
def z317 : Cubes := z307.append 143 z308
theorem z317Ok : Cover pMidEight .post 279 z317 :=
  z307Ok.append z308Ok
def z318 : Cubes := z309.append 69 z310
theorem z318Ok : Cover pMidEight .post 245 z318 :=
  z309Ok.append z310Ok
def z319 : Cubes := z311.append 60 z312
theorem z319Ok : Cover pMidEight .post 62 z319 :=
  z311Ok.append z312Ok
def z320 : Cubes := z313.append 218 z314
theorem z320Ok : Cover pMidEight .post 589 z320 :=
  z313Ok.append z314Ok
def z321 : Cubes := z315.append 153 z316
theorem z321Ok : Cover pMidEight .post 415 z321 :=
  z315Ok.append z316Ok
def z322 : Cubes := z317.append 279 z318
theorem z322Ok : Cover pMidEight .post 524 z322 :=
  z317Ok.append z318Ok
def z323 : Cubes := z319.append 62 z320
theorem z323Ok : Cover pMidEight .post 651 z323 :=
  z319Ok.append z320Ok
def z324 : Cubes := z322.append 524 z323
theorem z324Ok : Cover pMidEight .post 1175 z324 :=
  z322Ok.append z323Ok
def z325 : Cubes := z324.append 1175 z321
theorem z325Ok : Cover pMidEight .post 1590 z325 :=
  z324Ok.append z321Ok
def z326 : Cubes := (q61xInput.drop 136)
theorem z326Ok : Cover pMidEight .post 40 z326 :=
  (q61xDone.slice (a:=136) (m:=40) (by decide +kernel)).cover
def z327 : Cubes := (q62xInput.drop 0)
theorem z327Ok : Cover pMidEight .post 106 z327 :=
  (q62xDone.slice (a:=0) (m:=106) (by decide +kernel)).cover
def z328 : Cubes := (q82xInput.drop 60)
theorem z328Ok : Cover pMidEight .post 116 z328 :=
  (q82xDone.slice (a:=60) (m:=116) (by decide +kernel)).cover
def z329 : Cubes := q83xInput
theorem z329Ok : Cover pMidEight .post 176 z329 :=
  q83xDone.cover
def z330 : Cubes := (q84xInput.drop 0)
theorem z330Ok : Cover pMidEight .post 61 z330 :=
  (q84xDone.slice (a:=0) (m:=61) (by decide +kernel)).cover
def z331 : Cubes := (q93xInput.drop 2)
theorem z331Ok : Cover pMidEight .post 2 z331 :=
  (q93xDone.slice (a:=2) (m:=2) (by decide +kernel)).cover
def z332 : Cubes := (q108xInput.drop 371)
theorem z332Ok : Cover pMidEight .post 141 z332 :=
  (q108xDone.slice (offset:=371) (m:=141) (by decide +kernel)).apply (z325Ok.routeTo (v:=(q108xLeft.drop 371)) (code:=0x0080007d0161015f06060602060003b603b305fd03b101590157015205fc04ef04ed05fa00750070006f014f014c04e105f70069014704dc05f505f300640144014004d505eb05e904d2005d005a013a013805e605e405e205e00055013404cb05db05d805d404c6005005ce05cc05cb05c905c805c605c504c304bd00480046012b05bc05ba05b6012905ab05a505a4059e02ba02b902b8003f003e003d003b059c059a0595058d04b2029902970034057f057d057b0576056d056b056704a804a50556003001200554011d055305500549053a0538049a0536002c002a011a00280532053000230020001f001c001a0258025602550253001302490117001200110010000f000e000d000c000b000a00070004000300010248) (by decide +kernel) (by decide +kernel)) (z325Ok.routeTo (v:=(q108xRight.drop 371)) (code:=0x0081007e0162016004f1060306010083008203c6007f015b015801530605060404ee05fb0079007100770150014d05f905f8006a014804dd05f605f40065014a014605f005f205ea04d30063005b013b013905e705e505e305e10056013505dd05dc05d905d504c7005105da05cd05d705ca05d305c705d105c404c5004f0047012c05bd05bb04bc012a04bb05a604ba059f004500440043004200410040003c05aa05a70596058e04b3003a003700350580057e057c0577056e056c056805610558055700310121056a05690566056505600555053904a40537002d002b011b026b0533053100240021025f001d025b0498049702620261002600250118001e001b024f0019024e024d0018024c001700080005001400020000) (by decide +kernel) (by decide +kernel))
def z333 : Cubes := (q109xInput.drop 0)
theorem z333Ok : Cover pMidEight .post 99 z333 :=
  (q109xDone.slice (offset:=0) (m:=99) (by decide +kernel)).apply (z325Ok.routeTo (v:=(q109xLeft.drop 0)) (code:=0x0246024202410240023e023c023a0238022f022e02240114020c020a0108020201fb010001f001ee01eb01e9052c052a01e801e605290527052500fb01e0052301de01dc052100f400f001da01d601d4051d01d301d10518051600e5051400d901bb062801b4051201b201a9062001a801a600cf00cb00c201a3019f050f050d00bd019b0195050b00b5050601910190018d018a018800a800a400a10183050004fe009a0097017c04fc008e017501740172016d016b04f8060e008a00870167016406090607) (by decide +kernel) (by decide +kernel)) (z325Ok.routeTo (v:=(q109xRight.drop 0)) (code:=0x0247024502440243023f023d023b02390230023702250217020f020b010d020301fc010101f801ef01f401ea052e052b01f101e7052d0528052600fc01e1052401df01dd052200f500f101db01d701d5051e01d901d2051c051700eb051500da01bc062901b5051301ba01aa062701b301a700d000cc00c301a401a00510050e00be019c0196050c00b60507019a019801940192018900b300a500b00184050104ff009b0098017d0612008f017b017801730176016c04fb060f0092008801680165060a0608) (by decide +kernel) (by decide +kernel))
def z334 : Cubes := (q117xInput.drop 247)
theorem z334Ok : Cover pMidEight .post 265 z334 :=
  (q117xDone.slice (offset:=247) (m:=265) (by decide +kernel)).apply (z325Ok.routeTo (v:=(q117xLeft.drop 247)) (code:=0x01020483048200fd00f701e2063100f600f2047e00ef00ee00ec047c047b062d01c701c600e900e800e700e100e001c3047301be00de00dc00db01b600d80625046a046901ab061f046500d300d200cd061c00c800c700c500c400c100bf045500b900b7044b044a00b200b1044804470446044506190441043e043d043c05050504043900ad00ac0436043504340433042e042d00a6042c00a3042a06140613042504230420041e0099041b04fd04fa0415041300960410040f040e040b009100900409040804070610040203ff03fe060c03fc03fb03f403f303ef03ee03e803e70085008403db03d704f503d203d003ce04f303c203be03bc03ba05fe03b003af03a703a603a103a0039903980076007400730072006e04e3037e037b0377006b036803650361006800660350034e034b05f1034a03490342034105ed05ec032100610060005f031d031a05de030a0058030805d205cf0053005202f802f502f402f102dd02dc02da05bf02d602d5004e004d004a004905b805b505b205b105ae05ad02ca02c905a805a205a1059d02bc02bb02b602b4059905970592059102a3058c058b058602a205850584029f0581029e04b4029a05790575057205710292029104ac0033028b0563055f055c055b02860285028305520551054d054c027c05480547027a0543054205410278053d0277053c027304a1002f0270026d026a02670535026504990263025d025a0257) (by decide +kernel) (by decide +kernel)) (z325Ok.routeTo (v:=(q117xRight.drop 247)) (code:=0x010301ed01ec048100fa01e30632048000f306300520051f047d01d001cf01ca01c901c80479051b047700e300e201c501c101c0062b00dd047001b7046d062601b101b001ad06220621046704660463061d00ca00c900c6045f045a00c00457045000b8044d044c00b40449018f018e018c018b018701860444061a044304420440043f043b043a0618061704380437043204310430042f042b0503017f06150427042604220421041d017a01770419041804160417041204140411040d040a04f901710170016f016a061104050404060d0401040003fa03f903f603f503ed03ec03dd03dc0169060b03d803d503d303cf015d03c403c103bf03bb05ff0156015503ad03ac03a903a8039f039e038603830381038204e5014e0380037f037a036a014903670364035100670145013d014301420141034f0348034705ef05ee05e8031f00620320013c031c05df030b0309013705d605d002f9005401330131012f012e05c305c205c105c002d905be02d802d7004c004b05b905b705b405b305af05b005ac02cb05a905a302bf05a002be02bd01270125059b05980594059302a40590058f058a058905880587058302a102a00582029d057a0578057405730570056f0290028c012305640562055e055d055a05590284011f011e054f054e027d054b054a0546027b0545054402790540053f053e0276053b0271011c026f026c02690268026605340264025e025c0259) (by decide +kernel) (by decide +kernel))
def z335 : Cubes := (q118xInput.drop 0)
theorem z335Ok : Cover pMidEight .post 11 z335 :=
  (q118xDone.slice (offset:=0) (m:=11) (by decide +kernel)).apply (z325Ok.routeTo (v:=(q118xLeft.drop 0)) (code:=0x021d021b021a011501120110010b010a020001060104) (by decide +kernel) (by decide +kernel)) (z325Ok.routeTo (v:=(q118xRight.drop 0)) (code:=0x021e021c0495021901130490010c048a020104880105) (by decide +kernel) (by decide +kernel))
def z336 : Cubes := (q127xInput.drop 454)
theorem z336Ok : Cover pMidEight .post 58 z336 :=
  (q127xDone.slice (offset:=454) (m:=58) (by decide +kernel)).apply (z325Ok.routeTo (v:=(q127xLeft.drop 454)) (code:=0x02de04c402db04bf04be02d402d202d002ce02cc02c802c502c302c202c002b702b302b002af02ae02ad02aa02a902a602a504b604b5003902980036029404b104b004ae028f028d028a0288028704a904a60032028004a2027e049e049d049c049b002e00290027002202510016001500090006) (by decide +kernel) (by decide +kernel)) (z325Ok.routeTo (v:=(q127xRight.drop 454)) (code:=0x02e002df04c204c104c0012d02d302d102cf02cd012802c702c602c402c10126012402b504b902b202b102ac02ab02a802a704b804b7029c029b003802960295029304af04ad028e0122028904ab04aa04a70282028104a3027f0275027404a0049f0272026e02600119025402520250024b024a) (by decide +kernel) (by decide +kernel))
def z337 : Cubes := (q128xInput.drop 0)
theorem z337Ok : Cover pMidEight .post 221 z337 :=
  (q128xDone.slice (offset:=0) (m:=221) (by decide +kernel)).apply (z325Ok.routeTo (v:=(q128xLeft.drop 0)) (code:=0x023502330231022c022a0228022602210220049601160215049404930111021004920491010e048f048e048d048c048b052f010704890635063401f90487048606330485048400ff00fe00f8047f00ea062f047a0478062e0476047500e40474062c047100df046f062a046e046c046b00d406240623046804620461061e0460045e045d045c045904580454045300ba0452061b0451044f044e050800ab00aa00a700a004290502061604280424041f009c041c041a040c0093040603fd03f103f003eb03ea03e603e503e303e203e103de04f6008603d903d603d103cb03ca03c803c703c504f203c303bd03b803b503b2007b007804f003ae03a303a2039d039c04ec039703920391039004eb038c038b04ea0388038704e704e6038404e4037c03790376037303720370036e036c04df04de006c036903630360035d035c035903570356035404da035204d804d7034d034603450340033f033a03390338033703320331032e032d032c032b032803270324032304d104d0031e005c03190316031503130311030f030d030c04cc0057030703050302030102ff02fd02fb02fa04c802f702f302f202ec02eb02ea02e902e602e502e202e1) (by decide +kernel) (by decide +kernel)) (z325Ok.routeTo (v:=(q128xRight.drop 0)) (code:=0x023602340232022d022b0229022702230222021f021802160214021302120211020e020d010f020902080207020602050204010901fe01ff01fd01fa01f601f701f501f301f201e501e400f901d800ed01ce01cd01cc01cb051a051900e601c401c2047201bf01bd01b901b800d700d600d501af01ae01ac0511046400d100ce01a501a201a1019e045b045600bc00bb019d019901970193050a050900af00ae00a900a20185018201810180009f009e009d017e017900950094016e040303f803f7008d03f2008c03e904f703e4008b03e003df0089016603da03d403cd03cc03c904f40163015e015c03c003b903b703b4007c007a015a015403ab03aa03a503a4039b039a0396039503940393038f038e038d038a038904e904e80385015104e2037d0378037503740371036f036d04e0036b006d014b03660362035f035e035b035a0358035504db035304d9013f013e034c04d603440343033e033d033c033b03360335033403330330032f032a03290326032504d4032204cf005e031b03180317031403120310030e04ce04cd00590136030603040303030002fe02fc04ca04c90132013002f602f002ef02ee02ed02e802e702e402e3) (by decide +kernel) (by decide +kernel))
def z338 : Cubes := z326.append 40 z327
theorem z338Ok : Cover pMidEight .post 146 z338 :=
  z326Ok.append z327Ok
def z339 : Cubes := z328.append 116 z329
theorem z339Ok : Cover pMidEight .post 292 z339 :=
  z328Ok.append z329Ok
def z340 : Cubes := z330.append 61 z331
theorem z340Ok : Cover pMidEight .post 63 z340 :=
  z330Ok.append z331Ok
def z341 : Cubes := z332.append 141 z333
theorem z341Ok : Cover pMidEight .post 240 z341 :=
  z332Ok.append z333Ok
def z342 : Cubes := z334.append 265 z335
theorem z342Ok : Cover pMidEight .post 276 z342 :=
  z334Ok.append z335Ok
def z343 : Cubes := z336.append 58 z337
theorem z343Ok : Cover pMidEight .post 279 z343 :=
  z336Ok.append z337Ok
def z344 : Cubes := z338.append 146 z339
theorem z344Ok : Cover pMidEight .post 438 z344 :=
  z338Ok.append z339Ok
def z345 : Cubes := z340.append 63 z341
theorem z345Ok : Cover pMidEight .post 303 z345 :=
  z340Ok.append z341Ok
def z346 : Cubes := z342.append 276 z343
theorem z346Ok : Cover pMidEight .post 555 z346 :=
  z342Ok.append z343Ok
def z347 : Cubes := z344.append 438 z345
theorem z347Ok : Cover pMidEight .post 741 z347 :=
  z344Ok.append z345Ok
def z348 : Cubes := z347.append 741 z346
theorem z348Ok : Cover pMidEight .post 1296 z348 :=
  z347Ok.append z346Ok
def z349 : Cubes := (q62xInput.drop 106)
theorem z349Ok : Cover pMidEight .post 70 z349 :=
  (q62xDone.slice (a:=106) (m:=70) (by decide +kernel)).cover
def z350 : Cubes := (q63xInput.drop 0)
theorem z350Ok : Cover pMidEight .post 30 z350 :=
  (q63xDone.slice (a:=0) (m:=30) (by decide +kernel)).cover
def z351 : Cubes := (q84xInput.drop 61)
theorem z351Ok : Cover pMidEight .post 115 z351 :=
  (q84xDone.slice (a:=61) (m:=115) (by decide +kernel)).cover
def z352 : Cubes := (q85xInput.drop 0)
theorem z352Ok : Cover pMidEight .post 138 z352 :=
  (q85xDone.slice (a:=0) (m:=138) (by decide +kernel)).cover
def z353 : Cubes := (q92xInput.drop 0)
theorem z353Ok : Cover pMidEight .post 3 z353 :=
  (q92xDone.slice (a:=0) (m:=3) (by decide +kernel)).cover
def z354 : Cubes := (q93xInput.drop 4)
theorem z354Ok : Cover pMidEight .post 8 z354 :=
  (q93xDone.slice (a:=4) (m:=8) (by decide +kernel)).cover
def z355 : Cubes := (q109xInput.drop 99)
theorem z355Ok : Cover pMidEight .post 170 z355 :=
  (q109xDone.slice (offset:=99) (m:=170) (by decide +kernel)).apply (z348Ok.routeTo (v:=(q109xLeft.drop 99)) (code:=0x01f101e401e301e201e101df01dd01d601d201d101cb01c901c7009101b701b6008f03f5008c019701940190018d018c01880182017c00870172016e016d016c01620160015e015c007f015a0155014d014303e2007b0079014101390075012c012400680066011c011902ab02aa010b010801040056010100fe004f004b00f704bb00f200ef00e800e60041003e00e1036f0497003900d600d400d200cf04940489027004840481026e0035003300cc03590263002e00bf00bc04670353025d0452034a0451025b002b00290340024d00260025033a042e0338033603340332002100ad03240232001e00a3031703150313022d04160415022a0018009f0305030403030302040a022102200409021f0015009a030002f702f502f302f10404040202170215040102e7020a02e602e503fd03fc03fb00920010000f000e000d000c01f901f801f6000a00080006000200010000) (by decide +kernel) (by decide +kernel)) (z348Ok.routeTo (v:=(q109xRight.drop 99)) (code:=0x01f201ea01e901e801e701e001de01d701d501d401d301ca01c801c001bd01bc00900505008d0198019e01910199019601890183017d0088017901760175017401630161015f015d0080015b0156014e014f03e3007e007c0142013a0076012d0125006d006b011d012300650064010c01090105005b010701030050004c00f804bc00f300f000ee00e70042003f00e204a0049e003c00d700da00d300d0049c048a04860485048200370036003400cd04750032003000c000bd04680354034d034c034b025c002d002c002a0447025400280027033b042f0244033703350333002200ae032a0020001f00a603180316031403120417001b001a001900a0030e030d030c030b04100225040f030a00170016009b030102f802f602f402f2040504030218021602f002eb02ea02e902e80210020f03ff00940011020101ff01fc01fa03fa03f901f7000b00090007000500040003) (by decide +kernel) (by decide +kernel))
def z356 : Cubes := (q118xInput.drop 11)
theorem z356Ok : Cover pMidEight .post 284 z356 :=
  (q118xDone.slice (offset:=11) (m:=284) (by decide +kernel)).apply (z348Ok.routeTo (v:=(q118xLeft.drop 11)) (code:=0x01ee01ed01eb01e501db01cc01c101b9050d01b2050a01ae01ad01a701a603f703f601a301a2008e019c0502019a0501019204fe018e04fd008a0185018404fa04f9017f017e03f203f104f30085008404ef04ed008202d30169016802cc02cb02ca02c9008102c704ea03e9015703e802c403e7015002c302c103e5014a02bf02be03e4014402bd03e1007a04e504e403d902b902b8007104df0070006c04db02b3006904d80067011e02ae04d404d00060005e005d04ce04cc04c9005c005a04c604c400570054029904bf00520051004e004d04ba04b8029302920049004704b504b300450044028d028c038c038b028804b004af04ac04ab04a704a600430286004000de04a404a20282049f003d003b049b049a027b049802790277003a003800d1027404920491048e048d04880487026f0365026d047f047d047a026a04780477035d003100c302650472046f046e046c046b0469002f026200be04640463045e045d045c045b04580457025f025e04540453025a02590450044d0257044b025504490346034502530445044202510440024f043f024e034100b2043c043b04360435024c024b043204310248024704300339042d042b023f0429023e032e032c032b023d042704260424023b0327032603250236042204210420041d041c0320022f04190418031c031b031a031902290413022704110310030f040d0223040b03070306021c0098021b0407040602fc02fb02fa02f9021302ef040002ed02ec03fe020c020b020802060204001301fe01fb01f3) (by decide +kernel) (by decide +kernel)) (z348Ok.routeTo (v:=(q118xRight.drop 11)) (code:=0x01f001ef01ec01e601dc01cd01c201ba050e01b3050b01b001af01a901a803f8050601a501a402d9019d0503019b03f4019304ff018f03f3008b0187018604fc04fb0181018004f804f704f4008603ee04f004ee008303ed016b016a02d002cf02ce02cd04ec04eb03ea02c80159015802c602c50152015103e602c2014c014b014804e90146014502bc04e804e704e603de04e304e2007304e004dd02b504dc04da006a04d904d7011f04d604d504d10063005f02a904cf04cd04ca02a404c804c704c502a0005504c104c000530298029704be04bd04b904b70399004a004804b604b40046028f00ea00e9028e00e504b2038504b104ae04ad04aa04a9028704a804a500e0028404a3028304a102810280049d027d027c0499027a02780496049500d500ce027304930490048f048c048b0366048303640480047e047c047b047902690476026800c50474047304710470046d0264046a035800c200c104660465046204610460045f045a0459034f034e0456045500bb00ba0258044f044e044c0256044a0347044800b90446044404430441025003430342043e00b600b0043d043a04390438043704340433024a02490246024500aa0240042c042a03310330032f032d00a80428023c04250329023a03280239023800a202310423041f041e02300321041b041a031f031e031d022e00a102280414041203110226040e0224040c030802220099021e021d021a040802ff02fe021902fd021401f4021202ee02110095020e020d0209020702050093020001fd01f5) (by decide +kernel) (by decide +kernel))
def z357 : Cubes := (q128xInput.drop 221)
theorem z357Ok : Cover pMidEight .post 194 z357 :=
  (q128xDone.slice (offset:=221) (m:=194) (by decide +kernel)).apply (z348Ok.routeTo (v:=(q128xLeft.drop 221)) (code:=0x02e401d802e302e202e102e002df02de02dd01be050f02dc02db050c050902da0508050701a00504050002d802d702d604f602d503f004f503ef017104f204f102d202d103ec03eb015302c0014702bb02ba013b03e003df0136013503dd03dc03da0078007703d803d70072012f03d6012a03d404de02b6006e03d1012702b4012103d003cf03ce02b001160113011203cd03cc03cb02af03c803c704d304d203c503c203c10061010e02a802a704cb03bf03be005802a302a204c303bc03bb029f03b8029e00fd029c00f903b703b603b303b203b103b003ab03aa03a903a803a503a403a103a000f402960295039d039b0294029103980396039503920391038f038d00eb028b028a03880387038603820381037e037d037b028503790377037500db027f03740372037000d8036e036d036c036b036803670362026c026b0360035e00c700c602670266035a0356035503510350034800b7025200b300b1033d033c0024002300ac024100a702340233001c00a40322022b0309009c009600140012) (by decide +kernel) (by decide +kernel)) (z348Ok.routeTo (v:=(q128xRight.drop 221)) (code:=0x01da01d901d001cf01ce01c601c501c401c301bf01bb01b801b501b401b101ac01ab01aa01a1019f0195018b018a017b0089017a0178017702d401730170016f01670166016501640154007d01490140013f013e013d013c013801370134013303db0132013102b704e100740130012e012b012903d503d3006f03d2012801260122012002b202b1011b011a01180117011501140111011002ad02ac03ca03c903c603c403c30062010f010d010a02a603c002a500590106010202a103bd04c203ba03b9010000ff00fc00fb029d00fa029b029a03b503b403af03ae03ad03ac03a703a603a303a200f600f5039f039e039c039a00f100ed03970290039403930390038e00ec00e400e3038a02890389038403830380037f037c00df037a0378037600dd00dc027e0373037100d90276027502720271036a0369036300cb00ca0361035f00c900c800c4035c035b0261035703520260034900b8034400b500b4033f033e0243024200af00ab00a902370235001d00a50323022c009e009d009702030202) (by decide +kernel) (by decide +kernel))
def z358 : Cubes := z349.append 70 z350
theorem z358Ok : Cover pMidEight .post 100 z358 :=
  z349Ok.append z350Ok
def z359 : Cubes := z351.append 115 z352
theorem z359Ok : Cover pMidEight .post 253 z359 :=
  z351Ok.append z352Ok
def z360 : Cubes := z353.append 3 z354
theorem z360Ok : Cover pMidEight .post 11 z360 :=
  z353Ok.append z354Ok
def z361 : Cubes := z355.append 170 z356
theorem z361Ok : Cover pMidEight .post 454 z361 :=
  z355Ok.append z356Ok
def z362 : Cubes := z358.append 100 z359
theorem z362Ok : Cover pMidEight .post 353 z362 :=
  z358Ok.append z359Ok
def z363 : Cubes := z360.append 11 z361
theorem z363Ok : Cover pMidEight .post 465 z363 :=
  z360Ok.append z361Ok
def z364 : Cubes := z362.append 353 z363
theorem z364Ok : Cover pMidEight .post 818 z364 :=
  z362Ok.append z363Ok
def z365 : Cubes := z364.append 818 z357
theorem z365Ok : Cover pMidEight .post 1012 z365 :=
  z364Ok.append z357Ok
def z366 : Cubes := (q63xInput.drop 30)
theorem z366Ok : Cover pMidEight .post 41 z366 :=
  (q63xDone.slice (a:=30) (m:=41) (by decide +kernel)).cover
def z367 : Cubes := (q85xInput.drop 138)
theorem z367Ok : Cover pMidEight .post 38 z367 :=
  (q85xDone.slice (a:=138) (m:=38) (by decide +kernel)).cover
def z368 : Cubes := (q86xInput.drop 0)
theorem z368Ok : Cover pMidEight .post 140 z368 :=
  (q86xDone.slice (a:=0) (m:=140) (by decide +kernel)).cover
def z369 : Cubes := (q92xInput.drop 3)
theorem z369Ok : Cover pMidEight .post 10 z369 :=
  (q92xDone.slice (a:=3) (m:=10) (by decide +kernel)).cover
def z370 : Cubes := (q93xInput.drop 12)
theorem z370Ok : Cover pMidEight .post 7 z370 :=
  (q93xDone.slice (a:=12) (m:=7) (by decide +kernel)).cover
def z371 : Cubes := q96xInput
theorem z371Ok : Cover pMidEight .post 3 z371 :=
  q96xDone.cover
def z372 : Cubes := (q97xInput.drop 0)
theorem z372Ok : Cover pMidEight .post 1 z372 :=
  (q97xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z373 : Cubes := (q109xInput.drop 269)
theorem z373Ok : Cover pMidEight .post 210 z373 :=
  (q109xDone.slice (offset:=269) (m:=210) (by decide +kernel)).apply (z365Ok.routeTo (v:=(q109xLeft.drop 269)) (code:=0x015f015d0157014c014701410136033001350134011c0061010f010a03e60328032703e500f503e203230321031f00ea005c00de03df031903180317031600d203dd03130311030f030d03db00c4005700bf03d603d503d40309030803070054030600b503d203d00302030002fe02fc004e004b02f102f002ef02ee01ec02ed02ec00a400a203cb03c603c402e903c102e703bf02e60043009a03b102e002df02de003c003b03a603a303a102d902d700350033009002d003950394039302cf039202ce038a03860384038202cc038002ca02c8002a03780377037603750374037302c0037202bf02be037101d1036f02b9036c036a02b7036802b502b302b1036700220362036002a8035f02a7035e02a602a502a202a101ca01c801c7029f035b0359029d0357029b029902970356001c016a03510350028d034f034e028c034d028b028a0289028802850019007c01b901b801b703490281027f027d027b001600790078026902680012025d025b0340000f000d0169024c024b033a000a00730245024302410007018c022c006d006a006800670066000500030065006400000166) (by decide +kernel) (by decide +kernel)) (z365Ok.routeTo (v:=(q109xRight.drop 269)) (code:=0x0160015e015c0152014d014601370331013e013d012700630110010b03e9032a032903e800f603e303240322032000eb005d00e803e0031d031c031b031a00db03de031403120310030e03dc00c5005800c303da03d903d8030c03d7030b0056030a00b603d303d10303030102ff02fd004f004c02f902f802f702f602f502f403ce00a500a303cc03c703c503c303c202e803c003be0044009d02e403b703b602e30040003f03a702da03a203a002d800360034009202d5039b039a02d402d302d20399038b03870385038302cd038102cb02c9002b01d5037d037c037b02c6037a02c502c402c302c2008801d20370036e036d036b02b8036902b602b402b202b0002302af02ae0365036402ad036302ac02ab02aa02a9035d01c902a001c6035c035a029e0358029c029a02980296001d0080007f01be035503540353029503520294029302920291028e001b007e0283034c034b034a02820280027e027c0017007a0347027202710015025e025c03410010000e01a402540253000c000b033903380244024200090335022d006e017a0069000601710170016f000400020001016c) (by decide +kernel) (by decide +kernel))
def z374 : Cubes := (q118xInput.drop 295)
theorem z374Ok : Cover pMidEight .post 146 z374 :=
  (q118xDone.slice (offset:=295) (m:=146) (by decide +kernel)).apply (z365Ok.routeTo (v:=(q118xLeft.drop 295)) (code:=0x014e014a01480142013f0215012f01240119010400fd00fb00f100f000ed00ec031e00e600e400e200e000dc00d800d700d5005b005a00cd00cc00c700c6005900c100bd0305030400b200b10050004d01f003cf01ee03cd004a0049004703ca01e802eb02ea004501e602e503ba03b801e502e203b203b0003e003d01e1009403ab03aa03a903a803a503a401df003900370091039e039d039c0398039703960032003003910390038f038e03890388002d002c01d6037f02c701d401d302c100280026002500240086036603610020001f01bf001e01bc01ba027602740273026b026a0345026103420260025f001102560255024e024d033b01a10337019900080191018f018d01850183022402230222021f017c021a0332017302160167016d0164) (by decide +kernel) (by decide +kernel)) (z365Ok.routeTo (v:=(q118xRight.drop 295)) (code:=0x014f014b014901430140013801300126011b03ea00fe00fc00f300f200ef00ee020400e900e500e300e100df00d9020000d601ff031500cf00ce00c801fb01fa00c200be00b800b700b400b3005101f100ac01ef00a900a601ed01eb01ea00a0009f03c903c801e7009c03bc03bb03b9009903b403b302e101e401e30096009503af03ae03ad03ac02dc02db01e0003a00380093039f01de02d601dd01dc02d101db003101da008d01d9008c038d038c01d801d7008b008a037e016b008903790029002701d001cf008701ce008301cb002101c101c001bd007d016302750348026c03460077026303440343026201a5033f033e0076033d033c01a2019b019a019801920190018e018601840182016203340161017d017b0333017401720168016e0165) (by decide +kernel) (by decide +kernel))
def z375 : Cubes := (q128xInput.drop 415)
theorem z375Ok : Cover pMidEight .post 97 z375 :=
  (q128xDone.slice (offset:=415) (m:=97) (by decide +kernel)).apply (z365Ok.routeTo (v:=(q128xLeft.drop 415)) (code:=0x01fe00d001fd01fc00c901f901f801f701f60055005201f501f401f301f200aa02fa00a702f2004601e9004103bd03b502dd01e2002e008e02bb02ba008401cc02a3008101c301c2028f0286001a02840278027701b501b301b10018026f026d0266026401ae01ac00130258025701aa01a801a60251024f02490247024601a00072023e023d023a0239019e019c0197023702350233006f02320230022e01950193022a022902260225018901870220006b021d0180017e021b0179017701760175) (by decide +kernel) (by decide +kernel)) (z365Ok.routeTo (v:=(q128xRight.drop 415)) (code:=0x00d400d300d100cb00ca00c000bc00bb00ba00b9005300b000af00ae00ad00ab02fb00a802f3004800a10042009e009b00980097002f008f02bd02bc008501cd02a4008201c501c40290028701bb007b027a027901b601b401b201b00270026e0267026501af01ad0014025a025901ab01a901a702520250024a024801a3007500740240023f023c023b019f019d0071023802360234007003360231022f01960194022b018b02280227018a01880221006c021e0181017f021c0219017802180217) (by decide +kernel) (by decide +kernel))
def z376 : Cubes := (q129xInput.drop 0)
theorem z376Ok : Cover pMidEight .post 53 z376 :=
  (q129xDone.slice (offset:=0) (m:=53) (by decide +kernel)).apply (z365Ok.routeTo (v:=(q129xLeft.drop 0)) (code:=0x015a01580155015301500144013b01390132032f032e021402130212021101280210020f032d03f303f2020e011d020d020c03f103f003ef032c020b0062020a020903ee03ed03ec03eb032b0208006001010207020603e70205005f0326032503e4020303e102020201) (by decide +kernel) (by decide +kernel)) (z365Ok.routeTo (v:=(q129xRight.drop 0)) (code:=0x015b01590156015401510145013c013a01330131012e012d012c012b012a012901250123012201210120011f011e011a01180117011601150114011301120111010e010d010c0109010801070106010501030102010000ff00fa00f900f800f700f4005e00e700dd00da) (by decide +kernel) (by decide +kernel))
def z377 : Cubes := z366.append 41 z367
theorem z377Ok : Cover pMidEight .post 79 z377 :=
  z366Ok.append z367Ok
def z378 : Cubes := z368.append 140 z369
theorem z378Ok : Cover pMidEight .post 150 z378 :=
  z368Ok.append z369Ok
def z379 : Cubes := z370.append 7 z371
theorem z379Ok : Cover pMidEight .post 10 z379 :=
  z370Ok.append z371Ok
def z380 : Cubes := z372.append 1 z373
theorem z380Ok : Cover pMidEight .post 211 z380 :=
  z372Ok.append z373Ok
def z381 : Cubes := z374.append 146 z375
theorem z381Ok : Cover pMidEight .post 243 z381 :=
  z374Ok.append z375Ok
def z382 : Cubes := z377.append 79 z378
theorem z382Ok : Cover pMidEight .post 229 z382 :=
  z377Ok.append z378Ok
def z383 : Cubes := z379.append 10 z380
theorem z383Ok : Cover pMidEight .post 221 z383 :=
  z379Ok.append z380Ok
def z384 : Cubes := z381.append 243 z376
theorem z384Ok : Cover pMidEight .post 296 z384 :=
  z381Ok.append z376Ok
def z385 : Cubes := z382.append 229 z383
theorem z385Ok : Cover pMidEight .post 450 z385 :=
  z382Ok.append z383Ok
def z386 : Cubes := z385.append 450 z384
theorem z386Ok : Cover pMidEight .post 746 z386 :=
  z385Ok.append z384Ok
def z387 : Cubes := (q63xInput.drop 71)
theorem z387Ok : Cover pMidEight .post 17 z387 :=
  (q63xDone.slice (a:=71) (m:=17) (by decide +kernel)).cover
def z388 : Cubes := (q86xInput.drop 140)
theorem z388Ok : Cover pMidEight .post 36 z388 :=
  (q86xDone.slice (a:=140) (m:=36) (by decide +kernel)).cover
def z389 : Cubes := (q87xInput.drop 0)
theorem z389Ok : Cover pMidEight .post 90 z389 :=
  (q87xDone.slice (a:=0) (m:=90) (by decide +kernel)).cover
def z390 : Cubes := (q92xInput.drop 13)
theorem z390Ok : Cover pMidEight .post 7 z390 :=
  (q92xDone.slice (a:=13) (m:=7) (by decide +kernel)).cover
def z391 : Cubes := (q93xInput.drop 19)
theorem z391Ok : Cover pMidEight .post 12 z391 :=
  (q93xDone.slice (a:=19) (m:=12) (by decide +kernel)).cover
def z392 : Cubes := (q97xInput.drop 1)
theorem z392Ok : Cover pMidEight .post 1 z392 :=
  (q97xDone.slice (a:=1) (m:=1) (by decide +kernel)).cover
def z393 : Cubes := (q109xInput.drop 479)
theorem z393Ok : Cover pMidEight .post 33 z393 :=
  (q109xDone.slice (offset:=479) (m:=33) (by decide +kernel)).apply (z386Ok.routeTo (v:=(q109xLeft.drop 479)) (code:=0x01dc010801070278027702740272027001d501d401d300fd02680267026600dd0262026001cf01ce01cd025b0257025401c601c500e9002b002a00f200f100e800e7) (by decide +kernel) (by decide +kernel)) (z386Ok.routeTo (v:=(q109xRight.drop 479)) (code:=0x0280010c00ed027a027902750273027101d60103010200ec026c026b026a002e0263026101d201d101d0025d01c7025801c901c800f800f700f300f401c300290000) (by decide +kernel) (by decide +kernel))
def z394 : Cubes := (q110xInput.drop 0)
theorem z394Ok : Cover pMidEight .post 95 z394 :=
  (q110xDone.slice (offset:=0) (m:=95) (by decide +kernel)).apply (z386Ok.routeTo (v:=(q110xLeft.drop 0)) (code:=0x00d800d700d300cf00c500c000b60252025100b000ae00a700a400a302df009102d30028008700850079007302c1006602ba024602440063002302b6023d023c023b005d02b302370235005a02320230022e001a001902a302a20228022302210013029d021b021a02190218029b021402120210020e016901680010020602050204004a0048020001fe01fc000c01f501f40042029700080041029601ed003b0004003a0039028f003501e7028b0111000100ee00ef003302840283027e) (by decide +kernel) (by decide +kernel)) (z386Ok.routeTo (v:=(q110xRight.drop 0)) (code:=0x00da00d900d600d000c800c100bd02e5025300b800b700ad00aa00a902e0009c02da009500890088007a007e024a006702bb02470245006a002402b702410240023f01a202b402380236005c02330231022f001c001b02a502a4022a022402220058029e021f021e021d021c029c021502130211020f00120011005202090208020702990049020101ff01fd004b01f801f7004302980044004701ef01ee0293003e003d003c0290011a028d028c0003000200360038003402860285027f) (by decide +kernel) (by decide +kernel))
def z395 : Cubes := (q118xInput.drop 441)
theorem z395Ok : Cover pMidEight .post 71 z395 :=
  (q118xDone.slice (offset:=441) (m:=71) (by decide +kernel)).apply (z386Ok.routeTo (v:=(q118xLeft.drop 441)) (code:=0x02200177017301710170016f020d016c020c020b020a01650163015e015c01590158000d01f9015501530150014f000a014b01490147014401430009013e013c0139013802940006013301320130012d012c02910005012501230120011f011b01180115011402890287028101e1027c0109010601d70100026e0264025e01cb025900f9025500ea00f501c200e5) (by decide +kernel) (by decide +kernel)) (z386Ok.routeTo (v:=(q118xRight.drop 441)) (code:=0x017a01780174017202170216016e016d016b016a004f01660164015f015d015b015a015700460156015401520151000b014c014a0148014601450140013f013d013b013a02950007013501340131012f012e029201290127012401220121028e011901170116028a0288028200df027d027b00de02760101026f0265025f00dc025a00db025601c400f600f000e6) (by decide +kernel) (by decide +kernel))
def z396 : Cubes := (q119xInput.drop 0)
theorem z396Ok : Cover pMidEight .post 69 z396 :=
  (q119xDone.slice (offset:=0) (m:=69) (by decide +kernel)).apply (z386Ok.routeTo (v:=(q119xLeft.drop 0)) (code:=0x00d401c000c301bf00b901be00b100af01bc024f00a801bb01ba00a002dd02db02d802d602d4008b02d102cf008102cd007f02cb0027007702c902c702c5007402c3002602bd006b0025006401a90242023e01a70060002101a102b002340020001f0198019602ad019402ab001e001d0190018e02a802a601890188022b0229022500180180017e017c) (by decide +kernel) (by decide +kernel)) (z386Ok.routeTo (v:=(q119xRight.drop 0)) (code:=0x00d501c100c400c200bb00b500b301bd00ab025002e300a5024e02e102de02dc02d902d702d5008c02d202d0008202ce008002cc01b6007802ca02c802c6007502c402c201b0006c02bc01aa02b800e400e302b50061002202b202b1019c019b019a02af019702ae019502ac019202aa0059018f02a902a7022d022c00e200e1018102a1005702a0017d) (by decide +kernel) (by decide +kernel))
def z397 : Cubes := (q129xInput.drop 53)
theorem z397Ok : Cover pMidEight .post 105 z397 :=
  (q129xDone.slice (offset:=53) (m:=105) (by decide +kernel)).apply (z386Ok.routeTo (v:=(q129xLeft.drop 53)) (code:=0x00d100cd00cb00c902e902e802e702e600ba00b202e402e201b901b8009e024d009a009800960093024c008f008d01b7024b0083007c01b501b402c002bf02be01b3024901b10248006802b901ae01ac024301a801a501a30239005e019f019d01990191018c018a01860184018202260016017f0179029f00140053017500500167004c01610160029a000e01fa01f6014d01f2014101f0003f013601eb012a01e901280126011d011c011201e601e4010f01e2010d003001de01dd010a01da01d8010400fe026d026900fb01cc01ca025c) (by decide +kernel) (by decide +kernel)) (z386Ok.routeTo (v:=(q129xRight.drop 53)) (code:=0x00d200ce00cc00ca00c700c600bf00be00bc00b400ac00a600a200a1009f009d009b00990097009400920090008e008a00860084007d007b0076007200710070006f006e01b2006d0069006501af01ad01ab006201a601a4023a005f01a0019e005b0193018d018b018701850183022700170056017b01760015005400550051004e004d016202030202000f01fb0045014e01f3014201f10040013701ec012b01ea00e00037011e01e80113011001e5003201e3010e003101e001df010b01db01d9010500ff002f00eb00fc00fa002d002c) (by decide +kernel) (by decide +kernel))
def z398 : Cubes := z387.append 17 z388
theorem z398Ok : Cover pMidEight .post 53 z398 :=
  z387Ok.append z388Ok
def z399 : Cubes := z389.append 90 z390
theorem z399Ok : Cover pMidEight .post 97 z399 :=
  z389Ok.append z390Ok
def z400 : Cubes := z391.append 12 z392
theorem z400Ok : Cover pMidEight .post 13 z400 :=
  z391Ok.append z392Ok
def z401 : Cubes := z393.append 33 z394
theorem z401Ok : Cover pMidEight .post 128 z401 :=
  z393Ok.append z394Ok
def z402 : Cubes := z395.append 71 z396
theorem z402Ok : Cover pMidEight .post 140 z402 :=
  z395Ok.append z396Ok
def z403 : Cubes := z398.append 53 z399
theorem z403Ok : Cover pMidEight .post 150 z403 :=
  z398Ok.append z399Ok
def z404 : Cubes := z400.append 13 z401
theorem z404Ok : Cover pMidEight .post 141 z404 :=
  z400Ok.append z401Ok
def z405 : Cubes := z402.append 140 z397
theorem z405Ok : Cover pMidEight .post 245 z405 :=
  z402Ok.append z397Ok
def z406 : Cubes := z403.append 150 z404
theorem z406Ok : Cover pMidEight .post 291 z406 :=
  z403Ok.append z404Ok
def z407 : Cubes := z406.append 291 z405
theorem z407Ok : Cover pMidEight .post 536 z407 :=
  z406Ok.append z405Ok
def z408 : Cubes := (q87xInput.drop 90)
theorem z408Ok : Cover pMidEight .post 86 z408 :=
  (q87xDone.slice (a:=90) (m:=86) (by decide +kernel)).cover
def z409 : Cubes := q88xInput
theorem z409Ok : Cover pMidEight .post 176 z409 :=
  q88xDone.cover
def z410 : Cubes := (q89xInput.drop 0)
theorem z410Ok : Cover pMidEight .post 10 z410 :=
  (q89xDone.slice (a:=0) (m:=10) (by decide +kernel)).cover
def z411 : Cubes := (q92xInput.drop 20)
theorem z411Ok : Cover pMidEight .post 8 z411 :=
  (q92xDone.slice (a:=20) (m:=8) (by decide +kernel)).cover
def z412 : Cubes := (q93xInput.drop 31)
theorem z412Ok : Cover pMidEight .post 16 z412 :=
  (q93xDone.slice (a:=31) (m:=16) (by decide +kernel)).cover
def z413 : Cubes := (q110xInput.drop 95)
theorem z413Ok : Cover pMidEight .post 84 z413 :=
  (q110xDone.slice (offset:=95) (m:=84) (by decide +kernel)).apply (z407Ok.routeTo (v:=(q110xLeft.drop 95)) (code:=0x0089008400830122012101ad00770072006f006b02110210005d01a800540052004f020c01a301a201a100420202019e019d0201019c019b003e003d003b003901fb0190018f018e018d003301890188000c00fe0180017f017e01720171000701dc01db00050021000301d601d10158000101d0014c00a2001501c7013f0136013500c901bf01be01ba0132013101b700bc012d00b901b300b2012b01af00ad012700aa00a70123) (by decide +kernel) (by decide +kernel)) (z407Ok.routeTo (v:=(q110xRight.drop 95)) (code:=0x008a008800870086008501ae00790078007a006e02130212005f01aa006000530051020d01a601a501a400430207011401a00206019f020500460044003c003a019801970196019501940034018b018a0031010201eb01840183017801770029016d01df002500220023015f01d301d2001f01570152001b01cb01c9014601c3013a00d001c101c001bb00c5013401b800bf012f00c101b400b5012c01b000ae012900af01250124) (by decide +kernel) (by decide +kernel))
def z414 : Cubes := (q119xInput.drop 69)
theorem z414Ok : Cover pMidEight .post 103 z414 :=
  (q119xDone.slice (offset:=69) (m:=103) (by decide +kernel)).apply (z407Ok.routeTo (v:=(q119xLeft.drop 69)) (code:=0x0081007c00710215006c011d0061020f020e011a0055004b020a00490045020802030200003f000f01ff01fe019901fc0193019100380036003501f901f701f4018c01f1010801ef002f000d01ee0185010301ec01010182018101e8002c002b00fd017d017b017a017401e500090008016f00f501e3016c00f400f300f100eb00ea0004009f00e401d400df000201ce01cc00000016009e01ca01c800d101c500cf00cc00ca009d00c600c400c2013000c000bd00ba009b00b600b300b0012800ab009a00a800a5009800a30096) (by decide +kernel) (by decide +kernel)) (z407Ok.routeTo (v:=(q119xRight.drop 69)) (code:=0x0082007d00730216006d00680062005e005a011b01180115020b004a0010020902040112004001110110010f019a01fd010e0192010d0037000e01fa01f801f601f501f2010901f00107010600a10105010401ed0095010000ff01e9000b000a002a01e700fc017c00fa017500f900f8009400f700f6009301de016b01d901d800ec00e5002001d701d500e100dc01cf01cd00d7001700d60147014000d201c601c401c200cb00c801bd01b900c3009101b601b500bb00b800b701b200b1008f00ac012600a900a6009900a40097) (by decide +kernel) (by decide +kernel))
def z415 : Cubes := (q129xInput.drop 158)
theorem z415Ok : Cover pMidEight .post 81 z415 :=
  (q129xDone.slice (offset:=158) (m:=81) (by decide +kernel)).apply (z407Ok.routeTo (v:=(q129xLeft.drop 158)) (code:=0x008d008b007f012002170075011f0214011e01ac01ab00650063011c01a9005801a700560117004d011600470113010c010b010a0187018601ea01e6002700fb01e4017001e1016e01dd0168000601da00ef00ed0166016400e80162016000e600e2015d00e000dd015b0159001c001900da0155015300d900d8014f014d00d4014a0148014501430141013d013b00ce0139013700c7013301bc012e00b4012a0011) (by decide +kernel) (by decide +kernel)) (z407Ok.routeTo (v:=(q129xRight.drop 158)) (code:=0x008e008c0080007e007b007600740070006a0069006700660064005c005b0059011900570050004e004c004800410032003001f3002e002d00a00179002801760173002601e201e0016a016900f2002400f000ee0167016500e90163016100e700e3015e001e00de015c015a001d001a00db01560154001801510150014e00d5014b014900d301440142013e013c009200cd013800140013009c00be009001b10012) (by decide +kernel) (by decide +kernel))
def z416 : Cubes := z408.append 86 z409
theorem z416Ok : Cover pMidEight .post 262 z416 :=
  z408Ok.append z409Ok
def z417 : Cubes := z410.append 10 z411
theorem z417Ok : Cover pMidEight .post 18 z417 :=
  z410Ok.append z411Ok
def z418 : Cubes := z412.append 16 z413
theorem z418Ok : Cover pMidEight .post 100 z418 :=
  z412Ok.append z413Ok
def z419 : Cubes := z414.append 103 z415
theorem z419Ok : Cover pMidEight .post 184 z419 :=
  z414Ok.append z415Ok
def z420 : Cubes := z416.append 262 z417
theorem z420Ok : Cover pMidEight .post 280 z420 :=
  z416Ok.append z417Ok
def z421 : Cubes := z418.append 100 z419
theorem z421Ok : Cover pMidEight .post 284 z421 :=
  z418Ok.append z419Ok
def z422 : Cubes := z420.append 280 z421
theorem z422Ok : Cover pMidEight .post 564 z422 :=
  z420Ok.append z421Ok
def z423 : Cubes := (q63xInput.drop 88)
theorem z423Ok : Cover pMidEight .post 1 z423 :=
  (q63xDone.slice (a:=88) (m:=1) (by decide +kernel)).cover
def z424 : Cubes := (q89xInput.drop 10)
theorem z424Ok : Cover pMidEight .post 166 z424 :=
  (q89xDone.slice (a:=10) (m:=166) (by decide +kernel)).cover
def z425 : Cubes := (q90xInput.drop 0)
theorem z425Ok : Cover pMidEight .post 44 z425 :=
  (q90xDone.slice (a:=0) (m:=44) (by decide +kernel)).cover
def z426 : Cubes := (q92xInput.drop 28)
theorem z426Ok : Cover pMidEight .post 6 z426 :=
  (q92xDone.slice (a:=28) (m:=6) (by decide +kernel)).cover
def z427 : Cubes := (q93xInput.drop 47)
theorem z427Ok : Cover pMidEight .post 3 z427 :=
  (q93xDone.slice (a:=47) (m:=3) (by decide +kernel)).cover
def z428 : Cubes := (q110xInput.drop 179)
theorem z428Ok : Cover pMidEight .post 59 z428 :=
  (q110xDone.slice (offset:=179) (m:=59) (by decide +kernel)).apply (z422Ok.routeTo (v:=(q110xLeft.drop 179)) (code:=0x004b0047003701e001df022c003001dd002501da02240223022201d8001e001c01d201cb01ca01c90010021b021a01c101c001bf0218021701b701b601b5011c0213020f020e0205000401fe01f5019a0198011a01ef019501ea0191019001e70137018d01e60189018801e50185012d01820119017d) (by decide +kernel) (by decide +kernel)) (z422Ok.routeTo (v:=(q110xRight.drop 179)) (code:=0x004f004e003c01e10176022f003901de002601db02280170022701dc0027016c01d301ce01cd01cc0156021c01c501c401c301c2021901bc01bb01ba01b9000c02160211021002080006019e01f9019b01fd000101f2019601ed0192019401e80138018e0134018a018c0130018601e401840000017f) (by decide +kernel) (by decide +kernel))
def z429 : Cubes := (q119xInput.drop 172)
theorem z429Ok : Cover pMidEight .post 89 z429 :=
  (q119xDone.slice (offset:=172) (m:=89) (by decide +kernel)).apply (z422Ok.routeTo (v:=(q119xLeft.drop 172)) (code:=0x0127012601250124012301220121023302320120011f004c0043003d0230003a0175022d0174003400320031011e01720028022a0171016f002202250020001f016b016a021f01d5016701650163016001d100160015011d015901580011000f01b8000d000b011b021201a7014a01490007020c020b0209020601a1000501a0020201ff0144014301fa01f60199019701f301f0013d01ee01eb013b018f0135018b01320187012e012b01810129017e017c) (by decide +kernel) (by decide +kernel)) (z422Ok.routeTo (v:=(q119xRight.drop 172)) (code:=0x00fb00e600d100bc00a70092007d0072007100680050004d0045003e0231003b0038022e0036003500330173002d002a0029022b02290024002302260021016d001d0221022001d701d6021d016401620161015f015e0014015b015a001201530116000e014c000a01150114014b020d0008011301a4020a0207020401470003020302000145019c01fb01f70141014001f401f1013e019301ec013c013a0136011001330131012f012c012a018001180128) (by decide +kernel) (by decide +kernel))
def z430 : Cubes := (q129xInput.drop 239)
theorem z430Ok : Cover pMidEight .post 134 z430 :=
  (q129xDone.slice (offset:=239) (m:=134) (by decide +kernel)).apply (z422Ok.routeTo (v:=(q129xLeft.drop 239)) (code:=0x010e010c010a0108010601040102010000fe00fc00f900f700f500f300f100ef00ed00eb00e900e700e400e200e000de00dc00da00d800d600d400d200cf00cd00cb00c900c700c500c300c100bf00bd00ba00b800b600b400b200b000ae00ac00aa00a800a500a300a1009f009d009b00990097009500930090008e008c008a00880086008400820080007e007b0079007700750073006f006d006b00690066006400620060005e005c005a0058017b005500530051017a01790178017701e20041003f002e002b01d9016801d4001a0017016601cf015d015c015701c6015401bd0151014f01b301b101af021401ad014d01ab01aa01a801a5014801a2019f019d014201f8013f01390183) (by decide +kernel) (by decide +kernel)) (z422Ok.routeTo (v:=(q129xRight.drop 239)) (code:=0x010f010d010b0109010701050103010100ff00fd00fa00f800f600f400f200f000ee00ec00ea00e800e500e300e100df00dd00db00d900d700d500d300d000ce00cc00ca00c800c600c400c200c000be00bb00b900b700b500b300b100af00ad00ab00a900a600a400a200a0009e009c009a0098009600940091008f008d008b00890087008500830081007f007c007a0078007600740070006e006c006a0067006500630061005f005d005b00590057005600540052004a004900480046004400420040002f002c016e0169021e001b0019001801d00117001301c801c7015501be0152015001b401b201b0021501ae014e01ac000901a901a6011201a30146020101fc0002011101e901e3) (by decide +kernel) (by decide +kernel))
def z431 : Cubes := z423.append 1 z424
theorem z431Ok : Cover pMidEight .post 167 z431 :=
  z423Ok.append z424Ok
def z432 : Cubes := z425.append 44 z426
theorem z432Ok : Cover pMidEight .post 50 z432 :=
  z425Ok.append z426Ok
def z433 : Cubes := z427.append 3 z428
theorem z433Ok : Cover pMidEight .post 62 z433 :=
  z427Ok.append z428Ok
def z434 : Cubes := z429.append 89 z430
theorem z434Ok : Cover pMidEight .post 223 z434 :=
  z429Ok.append z430Ok
def z435 : Cubes := z431.append 167 z432
theorem z435Ok : Cover pMidEight .post 217 z435 :=
  z431Ok.append z432Ok
def z436 : Cubes := z433.append 62 z434
theorem z436Ok : Cover pMidEight .post 285 z436 :=
  z433Ok.append z434Ok
def z437 : Cubes := z435.append 217 z436
theorem z437Ok : Cover pMidEight .post 502 z437 :=
  z435Ok.append z436Ok
def z438 : Cubes := (q90xInput.drop 44)
theorem z438Ok : Cover pMidEight .post 132 z438 :=
  (q90xDone.slice (a:=44) (m:=132) (by decide +kernel)).cover
def z439 : Cubes := (q91xInput.drop 0)
theorem z439Ok : Cover pMidEight .post 40 z439 :=
  (q91xDone.slice (a:=0) (m:=40) (by decide +kernel)).cover
def z440 : Cubes := (q92xInput.drop 34)
theorem z440Ok : Cover pMidEight .post 8 z440 :=
  (q92xDone.slice (a:=34) (m:=8) (by decide +kernel)).cover
def z441 : Cubes := (q93xInput.drop 50)
theorem z441Ok : Cover pMidEight .post 1 z441 :=
  (q93xDone.slice (a:=50) (m:=1) (by decide +kernel)).cover
def z442 : Cubes := (q110xInput.drop 238)
theorem z442Ok : Cover pMidEight .post 40 z442 :=
  (q110xDone.slice (offset:=238) (m:=40) (by decide +kernel)).apply (z437Ok.routeTo (v:=(q110xLeft.drop 238)) (code:=0x0167002a00270163001a015e015d01530152010d0191018d018b014000db017f017e017c013d0005017b01790177013301310175012e0173012a012900ed01260123012200e7011e0170011b00d30118) (by decide +kernel) (by decide +kernel)) (z437Ok.routeTo (v:=(q110xRight.drop 238)) (code:=0x0168003300280164001c0161016001570156010f0155018e018f014100f7018101800182013e0009013b017a0135013401370176012f0174012b012c01720127012401250171012000df011c00dd0119) (by decide +kernel) (by decide +kernel))
def z443 : Cubes := (q119xInput.drop 261)
theorem z443Ok : Cover pMidEight .post 141 z443 :=
  (q119xDone.slice (offset:=261) (m:=141) (by decide +kernel)).apply (z437Ok.routeTo (v:=(q119xLeft.drop 261)) (code:=0x00cf01f500cc01f300c601f000c301ee016f00bc01eb00b901e900b301e600b001e4016e00a901e100a601df00a001dc009d01da016d009601d7009301d5008d01d2008a01d0016c008301cd008001cb007a01c8007701c6016b007001c3006d01c1006701be006401bc016a005d01b9005a01b7005401b4005101b20169004a01af004701ad0041003f01a90166003801a5003601a30030002f019f002d019d0165011600240199011501970195002100200162015f0114015b015a00180017015901580154010a01090013014d0190014a0149000f0144018a01040103018700ff0185000c000a00fc00fa0183017d0006013c00f401380136017801320130012d00ef012800eb00e9012100e500e3011d00e0011a011700d9) (by decide +kernel) (by decide +kernel)) (z437Ok.routeTo (v:=(q119xRight.drop 261)) (code:=0x00d100ce00cd01f400c800c500c401ef00c000be00bb00ba01ea00b500b200b101e500ad00ab00a800a701e000a2009f009e01db009a00980095009401d6008f008c008b01d1008700850082008101cc007c0079007801c700740072006f006e01c200690066006501bd0061005f005c005b01b800560053005201b3004e004c0049004801ae0043004001aa003c003a01a6003701a40032003101a0002e019e002900260025019a00230198019600220194001e001b0019015c01110110019300160192010e010c010b0108014f014e018c01060000000e00d801890105018801000186000d000b00d700fb018400f60007000400f5013900d600d500f300f200f100f000ee00ec00ea00e800e600e400e200e100de00dc00da) (by decide +kernel) (by decide +kernel))
def z444 : Cubes := (q129xInput.drop 373)
theorem z444Ok : Cover pMidEight .post 70 z444 :=
  (q129xDone.slice (offset:=373) (m:=70) (by decide +kernel)).apply (z437Ok.routeTo (v:=(q129xLeft.drop 373)) (code:=0x00d001f201f100c701ed01ec00bd01e801e700b401e301e200aa01de01dd00a101d901d8009701d401d3008e01cf01ce008401ca01c9007b01c501c4007101c001bf006801bb01ba005e01b601b5005501b101b0004b01ac01ab004201a801a7003901a201a1019c019b001d01120014015000110107014b014701450142010100fd013f00f80002013a011f) (by decide +kernel) (by decide +kernel)) (z437Ok.routeTo (v:=(q129xRight.drop 373)) (code:=0x00d200cb00ca00c900c200c100bf00b800b700b600af00ae00ac00a500a400a3009c009b0099009200910090008900880086007f007e007d007600750073006c006b006a0063006200600059005800570050004f004d004600450044003e003d003b00350034002c002b001f01130015015100120010014c014801460143010200fe000800f90003000100d4) (by decide +kernel) (by decide +kernel))
def z445 : Cubes := z438.append 132 z439
theorem z445Ok : Cover pMidEight .post 172 z445 :=
  z438Ok.append z439Ok
def z446 : Cubes := z440.append 8 z441
theorem z446Ok : Cover pMidEight .post 9 z446 :=
  z440Ok.append z441Ok
def z447 : Cubes := z442.append 40 z443
theorem z447Ok : Cover pMidEight .post 181 z447 :=
  z442Ok.append z443Ok
def z448 : Cubes := z445.append 172 z446
theorem z448Ok : Cover pMidEight .post 181 z448 :=
  z445Ok.append z446Ok
def z449 : Cubes := z447.append 181 z444
theorem z449Ok : Cover pMidEight .post 251 z449 :=
  z447Ok.append z444Ok
def z450 : Cubes := z448.append 181 z449
theorem z450Ok : Cover pMidEight .post 432 z450 :=
  z448Ok.append z449Ok
def z451 : Cubes := (q91xInput.drop 40)
theorem z451Ok : Cover pMidEight .post 19 z451 :=
  (q91xDone.slice (a:=40) (m:=19) (by decide +kernel)).cover
def z452 : Cubes := (q92xInput.drop 42)
theorem z452Ok : Cover pMidEight .post 2 z452 :=
  (q92xDone.slice (a:=42) (m:=2) (by decide +kernel)).cover
def z453 : Cubes := (q93xInput.drop 51)
theorem z453Ok : Cover pMidEight .post 1 z453 :=
  (q93xDone.slice (a:=51) (m:=1) (by decide +kernel)).cover
def z454 : Cubes := (q110xInput.drop 278)
theorem z454Ok : Cover pMidEight .post 42 z454 :=
  (q110xDone.slice (offset:=278) (m:=42) (by decide +kernel)).apply (z450Ok.routeTo (v:=(q110xLeft.drop 278)) (code:=0x01ab01aa01a501a4019f019e0199019801930192018d018c0187018601810180001e001d017c017b00d8010f010d010c010b010a017300ff0001016f00f8016e00f10000016b00eb00e800e500ad00e200b800ac) (by decide +kernel) (by decide +kernel)) (z450Ok.routeTo (v:=(q110xRight.drop 278)) (code:=0x01ae01ad01a801a701a201a1019c019b019601950190018f018a018901840183001f0021017e017d017a011000d90113011201110174017600fd017100fa00f500f6016c00c800ee00e900e6016a00e300e000b6) (by decide +kernel) (by decide +kernel))
def z455 : Cubes := (q119xInput.drop 402)
theorem z455Ok : Cover pMidEight .post 80 z455 :=
  (q119xDone.slice (offset:=402) (m:=80) (by decide +kernel)).apply (z450Ok.routeTo (v:=(q119xLeft.drop 402)) (code:=0x01670166016301620161015e015d015a015901580155015401510150014f014c014b01480147014601430142013f013e013d013a013901360135013401310130012d012c012b012801270125012401230120011f011b011a01190115011400d60179010900d300d2010401720005000300fe00f900f700f400f300cd00f200ca00f000ef00ec00c500ea00c200c000e700bd00bc00e400ba00e100df00de00dd) (by decide +kernel) (by decide +kernel)) (z450Ok.routeTo (v:=(q119xRight.drop 402)) (code:=0x0169016801650164009b0160015f015c015b008a01570156015301520079014e014d014a0149006801450144014101400057013c013b01380137004601330132012f012e0035012a0129012600dc002401220121011d011c001201170116010e00d7000900d500d4017700d0000600040002017000cf00b2016d00ce00cc00cb00c900c700b000c600c400c300c100bf00be00af00bb00ae00b900b700b500b4) (by decide +kernel) (by decide +kernel))
def z456 : Cubes := (q129xInput.drop 443)
theorem z456Ok : Cover pMidEight .post 69 z456 :=
  (q129xDone.slice (offset:=443) (m:=69) (by decide +kernel)).apply (z450Ok.routeTo (v:=(q129xLeft.drop 443)) (code:=0x007c007a0077019d0074019a0071006f006d006b006900660197006301940060005e005c005a0058005501910052018e004f004d004b004900470044018b00410188003e003c003a003800360033018500300182002d002b0029002700250022017f011e00db001900170015001300da0118000e000c000a0108010701050175010200d1010000fb00ed) (by decide +kernel) (by decide +kernel)) (z450Ok.routeTo (v:=(q129xRight.drop 443)) (code:=0x007d007b007800760075007300720070006e006c006a00670065006400620061005f005d005b005900560054005300510050004e004c004a00480045004300420040003f003d003b00390037003400320031002f002e002c002a0028002600230020001c001b001a00180016001400110010000f000d000b0008017801060007010300b3010100fc00b1) (by decide +kernel) (by decide +kernel))
def z457 : Cubes := (q130xInput.drop 0)
theorem z457Ok : Cover pMidEight .post 25 z457 :=
  (q130xDone.slice (offset:=0) (m:=25) (by decide +kernel)).apply (z450Ok.routeTo (v:=(q130xLeft.drop 0)) (code:=0x00aa01af00a701ac00a400a200a0009e009c009901a9009601a600930091008f008d008b008801a3008501a000820080007e) (by decide +kernel) (by decide +kernel)) (z450Ok.routeTo (v:=(q130xRight.drop 0)) (code:=0x00ab00a900a800a600a500a300a1009f009d009a009800970095009400920090008e008c008900870086008400830081007f) (by decide +kernel) (by decide +kernel))
def z458 : Cubes := z451.append 19 z452
theorem z458Ok : Cover pMidEight .post 21 z458 :=
  z451Ok.append z452Ok
def z459 : Cubes := z453.append 1 z454
theorem z459Ok : Cover pMidEight .post 43 z459 :=
  z453Ok.append z454Ok
def z460 : Cubes := z455.append 80 z456
theorem z460Ok : Cover pMidEight .post 149 z460 :=
  z455Ok.append z456Ok
def z461 : Cubes := z458.append 21 z459
theorem z461Ok : Cover pMidEight .post 64 z461 :=
  z458Ok.append z459Ok
def z462 : Cubes := z460.append 149 z457
theorem z462Ok : Cover pMidEight .post 174 z462 :=
  z460Ok.append z457Ok
def z463 : Cubes := z461.append 64 z462
theorem z463Ok : Cover pMidEight .post 238 z463 :=
  z461Ok.append z462Ok
def z464 : Cubes := (q91xInput.drop 59)
theorem z464Ok : Cover pMidEight .post 10 z464 :=
  (q91xDone.slice (a:=59) (m:=10) (by decide +kernel)).cover
def z465 : Cubes := (q92xInput.drop 44)
theorem z465Ok : Cover pMidEight .post 3 z465 :=
  (q92xDone.slice (a:=44) (m:=3) (by decide +kernel)).cover
def z466 : Cubes := (q93xInput.drop 52)
theorem z466Ok : Cover pMidEight .post 2 z466 :=
  (q93xDone.slice (a:=52) (m:=2) (by decide +kernel)).cover
def z467 : Cubes := (q110xInput.drop 320)
theorem z467Ok : Cover pMidEight .post 51 z467 :=
  (q110xDone.slice (offset:=320) (m:=51) (by decide +kernel)).apply (z463Ok.routeTo (v:=(q110xLeft.drop 320)) (code:=0x00eb00ea008d008c00e200e10088008700d900d80083008200d000cf007e007d00c700c60079007800be00bd0074007300b500b4006f006e00ac00ab006a006900a3006500640060005f0097009300920025005a00510050004d004c0049001b004800460019) (by decide +kernel) (by decide +kernel)) (z463Ok.routeTo (v:=(q110xRight.drop 320)) (code:=0x00ed00ec008f008e00e400e3008a008900db00da0085008400d200d10080007f00c900c8007b007a00c000bf0076007500b700b60071007000ae00ad006c006b00a400670066006200610098009500940096005b005300550090004e004a001c004b00470044) (by decide +kernel) (by decide +kernel))
def z468 : Cubes := (q119xInput.drop 482)
theorem z468Ok : Cover pMidEight .post 30 z468 :=
  (q119xDone.slice (offset:=482) (m:=30) (by decide +kernel)).apply (z463Ok.routeTo (v:=(q119xLeft.drop 482)) (code:=0x00b90072003200b200b0006d003000a900a7006800a5002c00a1009f0063009c009a005e005900570091005600210052004f00450043004200410040) (by decide +kernel) (by decide +kernel)) (z463Ok.routeTo (v:=(q119xRight.drop 482)) (code:=0x00ba00b8003300b300b100af003100aa00a800a60002002d00a200a0009e009d009b0099002400580023001400220013001f001a0018001700160015) (by decide +kernel) (by decide +kernel))
def z469 : Cubes := (q120xInput.drop 0)
theorem z469Ok : Cover pMidEight .post 22 z469 :=
  (q120xDone.slice (offset:=0) (m:=22) (by decide +kernel)).apply (z463Ok.routeTo (v:=(q120xLeft.drop 0)) (code:=0x003e00e800e6008b003c00df00dd0086003a00d600d40081003800cd00cb007c003600c400c20077003400bb) (by decide +kernel) (by decide +kernel)) (z463Ok.routeTo (v:=(q120xRight.drop 0)) (code:=0x003f00e900e700e5003d00e000de00dc003b00d700d500d3003900ce00cc00ca003700c500c300c1003500bc) (by decide +kernel) (by decide +kernel))
def z470 : Cubes := (q130xInput.drop 25)
theorem z470Ok : Cover pMidEight .post 16 z470 :=
  (q130xDone.slice (offset:=25) (m:=16) (by decide +kernel)).apply (z463Ok.routeTo (v:=(q130xLeft.drop 25)) (code:=0x0011000f000d000b0009000700050003002f002e002a00280026005c0054001d) (by decide +kernel) (by decide +kernel)) (z463Ok.routeTo (v:=(q130xRight.drop 25)) (code:=0x00120010000e000c000a00080006000400010000002b00290027005d0020001e) (by decide +kernel) (by decide +kernel))
def z471 : Cubes := z464.append 10 z465
theorem z471Ok : Cover pMidEight .post 13 z471 :=
  z464Ok.append z465Ok
def z472 : Cubes := z466.append 2 z467
theorem z472Ok : Cover pMidEight .post 53 z472 :=
  z466Ok.append z467Ok
def z473 : Cubes := z468.append 30 z469
theorem z473Ok : Cover pMidEight .post 52 z473 :=
  z468Ok.append z469Ok
def z474 : Cubes := z471.append 13 z472
theorem z474Ok : Cover pMidEight .post 66 z474 :=
  z471Ok.append z472Ok
def z475 : Cubes := z473.append 52 z470
theorem z475Ok : Cover pMidEight .post 68 z475 :=
  z473Ok.append z470Ok
def z476 : Cubes := z474.append 66 z475
theorem z476Ok : Cover pMidEight .post 134 z476 :=
  z474Ok.append z475Ok
def z477 : Cubes := (q91xInput.drop 69)
theorem z477Ok : Cover pMidEight .post 12 z477 :=
  (q91xDone.slice (a:=69) (m:=12) (by decide +kernel)).cover
def z478 : Cubes := (q92xInput.drop 47)
theorem z478Ok : Cover pMidEight .post 4 z478 :=
  (q92xDone.slice (a:=47) (m:=4) (by decide +kernel)).cover
def z479 : Cubes := (q93xInput.drop 54)
theorem z479Ok : Cover pMidEight .post 1 z479 :=
  (q93xDone.slice (a:=54) (m:=1) (by decide +kernel)).cover
def z480 : Cubes := (q95xInput.drop 0)
theorem z480Ok : Cover pMidEight .post 10 z480 :=
  (q95xDone.slice (a:=0) (m:=10) (by decide +kernel)).cover
def z481 : Cubes := (q110xInput.drop 371)
theorem z481Ok : Cover pMidEight .post 6 z481 :=
  (q110xDone.slice (offset:=371) (m:=6) (by decide +kernel)).apply (z476Ok.routeTo (v:=(q110xLeft.drop 371)) (code:=0x007b004a0048001700150013) (by decide +kernel) (by decide +kernel)) (z476Ok.routeTo (v:=(q110xRight.drop 371)) (code:=0x0050004b0077004900760014) (by decide +kernel) (by decide +kernel))
def z482 : Cubes := (q120xInput.drop 22)
theorem z482Ok : Cover pMidEight .post 42 z482 :=
  (q120xDone.slice (offset:=22) (m:=42) (by decide +kernel)).apply (z476Ok.routeTo (v:=(q120xLeft.drop 22)) (code:=0x004000740072003c0070006e0038006c006a003400680066003000640062002c0060005e0028005c005a0024005800560055007d0021005300510079004e0078001a0018004c0047001100460045004400430042) (by decide +kernel) (by decide +kernel)) (z476Ok.routeTo (v:=(q120xRight.drop 22)) (code:=0x00850075007300840071006f0083006d006b00820069006700810065006300800061005f007f005d005b007e00590057000c000e007c00540052007a004f001c001b0019004d001600120010000f000b000a000d) (by decide +kernel) (by decide +kernel))
def z483 : Cubes := (q130xInput.drop 41)
theorem z483Ok : Cover pMidEight .post 19 z483 :=
  (q130xDone.slice (offset:=41) (m:=19) (by decide +kernel)).apply (z476Ok.routeTo (v:=(q130xLeft.drop 41)) (code:=0x0041003e003d003a00390036003500320031002e002d002a00290026000100250022001f001d) (by decide +kernel) (by decide +kernel)) (z476Ok.routeTo (v:=(q130xRight.drop 41)) (code:=0x0009003f0008003b00070037000600330005002f0004002b000300270002000000230020001e) (by decide +kernel) (by decide +kernel))
def z484 : Cubes := z477.append 12 z478
theorem z484Ok : Cover pMidEight .post 16 z484 :=
  z477Ok.append z478Ok
def z485 : Cubes := z479.append 1 z480
theorem z485Ok : Cover pMidEight .post 11 z485 :=
  z479Ok.append z480Ok
def z486 : Cubes := z481.append 6 z482
theorem z486Ok : Cover pMidEight .post 48 z486 :=
  z481Ok.append z482Ok
def z487 : Cubes := z484.append 16 z485
theorem z487Ok : Cover pMidEight .post 27 z487 :=
  z484Ok.append z485Ok
def z488 : Cubes := z486.append 48 z483
theorem z488Ok : Cover pMidEight .post 67 z488 :=
  z486Ok.append z483Ok
def z489 : Cubes := z487.append 27 z488
theorem z489Ok : Cover pMidEight .post 94 z489 :=
  z487Ok.append z488Ok
def z490 : Cubes := (q91xInput.drop 81)
theorem z490Ok : Cover pMidEight .post 2 z490 :=
  (q91xDone.slice (a:=81) (m:=2) (by decide +kernel)).cover
def z491 : Cubes := (q92xInput.drop 51)
theorem z491Ok : Cover pMidEight .post 2 z491 :=
  (q92xDone.slice (a:=51) (m:=2) (by decide +kernel)).cover
def z492 : Cubes := (q95xInput.drop 10)
theorem z492Ok : Cover pMidEight .post 1 z492 :=
  (q95xDone.slice (a:=10) (m:=1) (by decide +kernel)).cover
def z493 : Cubes := (q110xInput.drop 377)
theorem z493Ok : Cover pMidEight .post 5 z493 :=
  (q110xDone.slice (offset:=377) (m:=5) (by decide +kernel)).apply (z489Ok.routeTo (v:=(q110xLeft.drop 377)) (code:=0x0000002a001e00100022) (by decide +kernel) (by decide +kernel)) (z489Ok.routeTo (v:=(q110xRight.drop 377)) (code:=0x0001002b001f001c0023) (by decide +kernel) (by decide +kernel))
def z494 : Cubes := (q120xInput.drop 64)
theorem z494Ok : Cover pMidEight .post 35 z494 :=
  (q120xDone.slice (offset:=64) (m:=35) (by decide +kernel)).apply (z489Ok.routeTo (v:=(q120xLeft.drop 64)) (code:=0x005d005c0048005b005a004500590058004200570056003f00550054003c005300520039005100500036004e004d00330031004c002e004b002c002800270026002500240021) (by decide +kernel) (by decide +kernel)) (z489Ok.routeTo (v:=(q120xRight.drop 64)) (code:=0x000b004a0049000a004700460009004400430008004100400007003e003d0006003b003a000500380037004f00350034000f0030002f0020002d0029001d001b000e000d000c) (by decide +kernel) (by decide +kernel))
def z495 : Cubes := (q130xInput.drop 60)
theorem z495Ok : Cover pMidEight .post 7 z495 :=
  (q130xDone.slice (offset:=60) (m:=7) (by decide +kernel)).apply (z489Ok.routeTo (v:=(q130xLeft.drop 60)) (code:=0x0019001700150013001100320002) (by decide +kernel) (by decide +kernel)) (z489Ok.routeTo (v:=(q130xRight.drop 60)) (code:=0x001a001800160014001200040003) (by decide +kernel) (by decide +kernel))
def z496 : Cubes := z490.append 2 z491
theorem z496Ok : Cover pMidEight .post 4 z496 :=
  z490Ok.append z491Ok
def z497 : Cubes := z492.append 1 z493
theorem z497Ok : Cover pMidEight .post 6 z497 :=
  z492Ok.append z493Ok
def z498 : Cubes := z494.append 35 z495
theorem z498Ok : Cover pMidEight .post 42 z498 :=
  z494Ok.append z495Ok
def z499 : Cubes := z496.append 4 z497
theorem z499Ok : Cover pMidEight .post 10 z499 :=
  z496Ok.append z497Ok
def z500 : Cubes := z499.append 10 z498
theorem z500Ok : Cover pMidEight .post 52 z500 :=
  z499Ok.append z498Ok
def z501 : Cubes := (q92xInput.drop 53)
theorem z501Ok : Cover pMidEight .post 6 z501 :=
  (q92xDone.slice (a:=53) (m:=6) (by decide +kernel)).cover
def z502 : Cubes := (q110xInput.drop 382)
theorem z502Ok : Cover pMidEight .post 3 z502 :=
  (q110xDone.slice (offset:=382) (m:=3) (by decide +kernel)).apply (z500Ok.routeTo (v:=(q110xLeft.drop 382)) (code:=0x00140009000b) (by decide +kernel) (by decide +kernel)) (z500Ok.routeTo (v:=(q110xRight.drop 382)) (code:=0x002e002d000c) (by decide +kernel) (by decide +kernel))
def z503 : Cubes := (q120xInput.drop 99)
theorem z503Ok : Cover pMidEight .post 23 z503 :=
  (q120xDone.slice (offset:=99) (m:=23) (by decide +kernel)).apply (z500Ok.routeTo (v:=(q120xLeft.drop 99)) (code:=0x002c002a0029002700260024002300210020001e001d001b001a00180017001500120010000f000e000d0005000a) (by decide +kernel) (by decide +kernel)) (z500Ok.routeTo (v:=(q120xRight.drop 99)) (code:=0x0033002b0032002800310025003000220004001f002f001c00010019000000160013001100080007000600030002) (by decide +kernel) (by decide +kernel))
def z504 : Cubes := z501.append 6 z502
theorem z504Ok : Cover pMidEight .post 9 z504 :=
  z501Ok.append z502Ok
def z505 : Cubes := z504.append 9 z503
theorem z505Ok : Cover pMidEight .post 32 z505 :=
  z504Ok.append z503Ok
def z506 : Cubes := (q92xInput.drop 59)
theorem z506Ok : Cover pMidEight .post 10 z506 :=
  (q92xDone.slice (a:=59) (m:=10) (by decide +kernel)).cover
def z507 : Cubes := (q94xInput.drop 0)
theorem z507Ok : Cover pMidEight .post 1 z507 :=
  (q94xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z508 : Cubes := (q95xInput.drop 11)
theorem z508Ok : Cover pMidEight .post 5 z508 :=
  (q95xDone.slice (a:=11) (m:=5) (by decide +kernel)).cover
def z509 : Cubes := (q120xInput.drop 122)
theorem z509Ok : Cover pMidEight .post 16 z509 :=
  (q120xDone.slice (offset:=122) (m:=16) (by decide +kernel)).apply (z505Ok.routeTo (v:=(q120xLeft.drop 122)) (code:=0x001e001c001a00180016001400120010000f000e000d000c000b0006000a0009) (by decide +kernel) (by decide +kernel)) (z505Ok.routeTo (v:=(q120xRight.drop 122)) (code:=0x001f001d001b0019001700150013001100080007000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z510 : Cubes := z506.append 10 z507
theorem z510Ok : Cover pMidEight .post 11 z510 :=
  z506Ok.append z507Ok
def z511 : Cubes := z508.append 5 z509
theorem z511Ok : Cover pMidEight .post 21 z511 :=
  z508Ok.append z509Ok
def z512 : Cubes := z510.append 11 z511
theorem z512Ok : Cover pMidEight .post 32 z512 :=
  z510Ok.append z511Ok
def z513 : Cubes := (q92xInput.drop 69)
theorem z513Ok : Cover pMidEight .post 10 z513 :=
  (q92xDone.slice (a:=69) (m:=10) (by decide +kernel)).cover
def z514 : Cubes := (q94xInput.drop 1)
theorem z514Ok : Cover pMidEight .post 6 z514 :=
  (q94xDone.slice (a:=1) (m:=6) (by decide +kernel)).cover
def z515 : Cubes := (q120xInput.drop 138)
theorem z515Ok : Cover pMidEight .post 16 z515 :=
  (q120xDone.slice (offset:=138) (m:=16) (by decide +kernel)).apply (z512Ok.routeTo (v:=(q120xLeft.drop 138)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z512Ok.routeTo (v:=(q120xRight.drop 138)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z516 : Cubes := z513.append 10 z514
theorem z516Ok : Cover pMidEight .post 16 z516 :=
  z513Ok.append z514Ok
def z517 : Cubes := z516.append 16 z515
theorem z517Ok : Cover pMidEight .post 32 z517 :=
  z516Ok.append z515Ok
def z518 : Cubes := (q92xInput.drop 79)
theorem z518Ok : Cover pMidEight .post 10 z518 :=
  (q92xDone.slice (a:=79) (m:=10) (by decide +kernel)).cover
def z519 : Cubes := (q94xInput.drop 7)
theorem z519Ok : Cover pMidEight .post 6 z519 :=
  (q94xDone.slice (a:=7) (m:=6) (by decide +kernel)).cover
def z520 : Cubes := (q120xInput.drop 154)
theorem z520Ok : Cover pMidEight .post 16 z520 :=
  (q120xDone.slice (offset:=154) (m:=16) (by decide +kernel)).apply (z517Ok.routeTo (v:=(q120xLeft.drop 154)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z517Ok.routeTo (v:=(q120xRight.drop 154)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z521 : Cubes := z518.append 10 z519
theorem z521Ok : Cover pMidEight .post 16 z521 :=
  z518Ok.append z519Ok
def z522 : Cubes := z521.append 16 z520
theorem z522Ok : Cover pMidEight .post 32 z522 :=
  z521Ok.append z520Ok
def z523 : Cubes := (q92xInput.drop 89)
theorem z523Ok : Cover pMidEight .post 10 z523 :=
  (q92xDone.slice (a:=89) (m:=10) (by decide +kernel)).cover
def z524 : Cubes := (q94xInput.drop 13)
theorem z524Ok : Cover pMidEight .post 6 z524 :=
  (q94xDone.slice (a:=13) (m:=6) (by decide +kernel)).cover
def z525 : Cubes := (q120xInput.drop 170)
theorem z525Ok : Cover pMidEight .post 16 z525 :=
  (q120xDone.slice (offset:=170) (m:=16) (by decide +kernel)).apply (z522Ok.routeTo (v:=(q120xLeft.drop 170)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z522Ok.routeTo (v:=(q120xRight.drop 170)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z526 : Cubes := z523.append 10 z524
theorem z526Ok : Cover pMidEight .post 16 z526 :=
  z523Ok.append z524Ok
def z527 : Cubes := z526.append 16 z525
theorem z527Ok : Cover pMidEight .post 32 z527 :=
  z526Ok.append z525Ok
def z528 : Cubes := (q92xInput.drop 99)
theorem z528Ok : Cover pMidEight .post 10 z528 :=
  (q92xDone.slice (a:=99) (m:=10) (by decide +kernel)).cover
def z529 : Cubes := (q94xInput.drop 19)
theorem z529Ok : Cover pMidEight .post 6 z529 :=
  (q94xDone.slice (a:=19) (m:=6) (by decide +kernel)).cover
def z530 : Cubes := (q120xInput.drop 186)
theorem z530Ok : Cover pMidEight .post 16 z530 :=
  (q120xDone.slice (offset:=186) (m:=16) (by decide +kernel)).apply (z527Ok.routeTo (v:=(q120xLeft.drop 186)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z527Ok.routeTo (v:=(q120xRight.drop 186)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z531 : Cubes := z528.append 10 z529
theorem z531Ok : Cover pMidEight .post 16 z531 :=
  z528Ok.append z529Ok
def z532 : Cubes := z531.append 16 z530
theorem z532Ok : Cover pMidEight .post 32 z532 :=
  z531Ok.append z530Ok
def z533 : Cubes := (q92xInput.drop 109)
theorem z533Ok : Cover pMidEight .post 10 z533 :=
  (q92xDone.slice (a:=109) (m:=10) (by decide +kernel)).cover
def z534 : Cubes := (q94xInput.drop 25)
theorem z534Ok : Cover pMidEight .post 6 z534 :=
  (q94xDone.slice (a:=25) (m:=6) (by decide +kernel)).cover
def z535 : Cubes := (q120xInput.drop 202)
theorem z535Ok : Cover pMidEight .post 16 z535 :=
  (q120xDone.slice (offset:=202) (m:=16) (by decide +kernel)).apply (z532Ok.routeTo (v:=(q120xLeft.drop 202)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z532Ok.routeTo (v:=(q120xRight.drop 202)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z536 : Cubes := z533.append 10 z534
theorem z536Ok : Cover pMidEight .post 16 z536 :=
  z533Ok.append z534Ok
def z537 : Cubes := z536.append 16 z535
theorem z537Ok : Cover pMidEight .post 32 z537 :=
  z536Ok.append z535Ok
def z538 : Cubes := (q120xInput.drop 218)
theorem z538Ok : Cover pMidEight .post 16 z538 :=
  (q120xDone.slice (offset:=218) (m:=16) (by decide +kernel)).apply (z537Ok.routeTo (v:=(q120xLeft.drop 218)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z537Ok.routeTo (v:=(q120xRight.drop 218)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z539 : Cubes := (q110xInput.drop 385)
theorem z539Ok : Cover pMidEight .post 8 z539 :=
  (q110xDone.slice (offset:=385) (m:=8) (by decide +kernel)).apply (z538Ok.routeTo (v:=(q110xLeft.drop 385)) (code:=0x000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z538Ok.routeTo (v:=(q110xRight.drop 385)) (code:=0x000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z540 : Cubes := (q110xInput.drop 393)
theorem z540Ok : Cover pMidEight .post 4 z540 :=
  (q110xDone.slice (offset:=393) (m:=4) (by decide +kernel)).apply (z539Ok.routeTo (v:=(q110xLeft.drop 393)) (code:=0x0006000400020000) (by decide +kernel) (by decide +kernel)) (z539Ok.routeTo (v:=(q110xRight.drop 393)) (code:=0x0007000500030001) (by decide +kernel) (by decide +kernel))
def z541 : Cubes := (q110xInput.drop 397)
theorem z541Ok : Cover pMidEight .post 2 z541 :=
  (q110xDone.slice (offset:=397) (m:=2) (by decide +kernel)).apply (z540Ok.routeTo (v:=(q110xLeft.drop 397)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z540Ok.routeTo (v:=(q110xRight.drop 397)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z542 : Cubes := (q110xInput.drop 399)
theorem z542Ok : Cover pMidEight .post 1 z542 :=
  (q110xDone.slice (offset:=399) (m:=1) (by decide +kernel)).apply (z541Ok.routeTo (v:=(q110xLeft.drop 399)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z541Ok.routeTo (v:=(q110xRight.drop 399)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
theorem complete : Certified pMidEight .post (start pMidEight .post) :=
  z542Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenEightPost
