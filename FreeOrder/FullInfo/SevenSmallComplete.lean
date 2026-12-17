import FreeOrder.FullInfo.SevenSmall.B0001
import FreeOrder.FullInfo.SevenSmall.B0002
import FreeOrder.FullInfo.SevenSmall.B0003
import FreeOrder.FullInfo.SevenSmall.B0004
import FreeOrder.FullInfo.SevenSmall.B0005
import FreeOrder.FullInfo.SevenSmall.B0006
import FreeOrder.FullInfo.SevenSmall.B0007
import FreeOrder.FullInfo.SevenSmall.B0008
import FreeOrder.FullInfo.SevenSmall.B0009
import FreeOrder.FullInfo.SevenSmall.B0010
import FreeOrder.FullInfo.SevenSmall.B0011
import FreeOrder.FullInfo.SevenSmall.B0012
import FreeOrder.FullInfo.SevenSmall.B0013
import FreeOrder.FullInfo.SevenSmall.B0014
import FreeOrder.FullInfo.SevenSmall.B0015
import FreeOrder.FullInfo.SevenSmall.B0016
import FreeOrder.FullInfo.SevenSmall.B0017
import FreeOrder.FullInfo.SevenSmall.B0018
import FreeOrder.FullInfo.SevenSmall.B0019
import FreeOrder.FullInfo.SevenSmall.B0020
import FreeOrder.FullInfo.SevenSmall.B0021
import FreeOrder.FullInfo.SevenSmall.B0022
import FreeOrder.FullInfo.SevenSmall.B0023
import FreeOrder.FullInfo.SevenSmall.B0024
import FreeOrder.FullInfo.SevenSmall.B0025
import FreeOrder.FullInfo.SevenSmall.B0026
import FreeOrder.FullInfo.SevenSmall.B0027
import FreeOrder.FullInfo.SevenSmall.B0028
import FreeOrder.FullInfo.SevenSmall.B0029
import FreeOrder.FullInfo.SevenSmall.B0030
import FreeOrder.FullInfo.SevenSmall.B0031
import FreeOrder.FullInfo.SevenSmall.B0032
import FreeOrder.FullInfo.SevenSmall.B0033
import FreeOrder.FullInfo.SevenSmall.B0034
import FreeOrder.FullInfo.SevenSmall.B0035
import FreeOrder.FullInfo.SevenSmall.B0036
import FreeOrder.FullInfo.SevenSmall.B0037
import FreeOrder.FullInfo.SevenSmall.B0038
import FreeOrder.FullInfo.SevenSmall.B0039
import FreeOrder.FullInfo.SevenSmall.B0040
import FreeOrder.FullInfo.SevenSmall.B0041
import FreeOrder.FullInfo.SevenSmall.B0042
import FreeOrder.FullInfo.SevenSmall.B0043
import FreeOrder.FullInfo.SevenSmall.B0044
import FreeOrder.FullInfo.SevenSmall.B0045
import FreeOrder.FullInfo.SevenSmall.B0046
import FreeOrder.FullInfo.SevenSmall.B0047
import FreeOrder.FullInfo.SevenSmall.B0048
import FreeOrder.FullInfo.SevenSmall.B0049
import FreeOrder.FullInfo.SevenSmall.B0050
import FreeOrder.FullInfo.SevenSmall.B0051
import FreeOrder.FullInfo.SevenSmall.B0052
import FreeOrder.FullInfo.SevenSmall.B0053
import FreeOrder.FullInfo.SevenSmall.B0054
import FreeOrder.FullInfo.SevenSmall.B0055
import FreeOrder.FullInfo.SevenSmall.B0056
import FreeOrder.FullInfo.SevenSmall.B0057
import FreeOrder.FullInfo.SevenSmall.B0058
import FreeOrder.FullInfo.SevenSmall.B0059
import FreeOrder.FullInfo.SevenSmall.B0060
import FreeOrder.FullInfo.SevenSmall.B0061
import FreeOrder.FullInfo.SevenSmall.B0062
import FreeOrder.FullInfo.SevenSmall.B0063
import FreeOrder.FullInfo.SevenSmall.B0064
import FreeOrder.FullInfo.SevenSmall.B0065
import FreeOrder.FullInfo.SevenSmall.B0066
import FreeOrder.FullInfo.SevenSmall.B0067
import FreeOrder.FullInfo.SevenSmall.B0068
import FreeOrder.FullInfo.SevenSmall.B0069
import FreeOrder.FullInfo.SevenSmall.B0070
import FreeOrder.FullInfo.SevenSmall.B0071
import FreeOrder.FullInfo.SevenSmall.B0072
import FreeOrder.FullInfo.SevenSmall.B0073
import FreeOrder.FullInfo.SevenSmall.B0074
import FreeOrder.FullInfo.SevenSmall.B0075
import FreeOrder.FullInfo.SevenSmall.B0076
import FreeOrder.FullInfo.SevenSmall.B0077
import FreeOrder.FullInfo.SevenSmall.B0078
import FreeOrder.FullInfo.SevenSmall.B0079
import FreeOrder.FullInfo.SevenSmall.B0080
import FreeOrder.FullInfo.SevenSmall.B0081
import FreeOrder.FullInfo.SevenSmall.B0082
import FreeOrder.FullInfo.SevenSmall.B0083
import FreeOrder.FullInfo.SevenSmall.B0084
import FreeOrder.FullInfo.SevenSmall.B0085
import FreeOrder.FullInfo.SevenSmall.B0086
import FreeOrder.FullInfo.SevenSmall.B0087
import FreeOrder.FullInfo.SevenSmall.B0088
import FreeOrder.FullInfo.SevenSmall.B0089
import FreeOrder.FullInfo.SevenSmall.B0090
import FreeOrder.FullInfo.SevenSmall.Raw000
import FreeOrder.FullInfo.SevenSmall.Raw001
import FreeOrder.FullInfo.SevenSmall.Raw002
import FreeOrder.FullInfo.MidSevenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSevenSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q33xInput.drop 0)
theorem z1Ok : Cover pMidSeven .small 20 z1 :=
  (q33xDone.slice (a:=0) (m:=20) (by decide +kernel)).cover
def z2 : Cubes := (q1xInput.drop 0)
theorem z2Ok : Cover pMidSeven .small 2 z2 :=
  (q1xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z3 : Cubes := (q33xInput.drop 20)
theorem z3Ok : Cover pMidSeven .small 162 z3 :=
  (q33xDone.slice (a:=20) (m:=162) (by decide +kernel)).cover
def z4 : Cubes := (q76xInput.drop 0)
theorem z4Ok : Cover pMidSeven .small 6 z4 :=
  (q76xDone.slice (a:=0) (m:=6) (by decide +kernel)).cover
def z5 : Cubes := (q91xInput.drop 0)
theorem z5Ok : Cover pMidSeven .small 7 z5 :=
  (q91xDone.slice (offset:=0) (m:=7) (by decide +kernel)).apply (z1Ok.routeTo (v:=(q91xLeft.drop 0)) (code:=0x000e000c000a0008000600020000) (by decide +kernel) (by decide +kernel)) (z1Ok.routeTo (v:=(q91xRight.drop 0)) (code:=0x000f000d000b0009000700030001) (by decide +kernel) (by decide +kernel))
def z6 : Cubes := (q118xInput.drop 0)
theorem z6Ok : Cover pMidSeven .small 3 z6 :=
  (q118xDone.slice (offset:=0) (m:=3) (by decide +kernel)).apply (z1Ok.routeTo (v:=(q118xLeft.drop 0)) (code:=0x001200100004) (by decide +kernel) (by decide +kernel)) (z1Ok.routeTo (v:=(q118xRight.drop 0)) (code:=0x001300110005) (by decide +kernel) (by decide +kernel))
def z7 : Cubes := z2.append 2 z3
theorem z7Ok : Cover pMidSeven .small 164 z7 :=
  z2Ok.append z3Ok
def z8 : Cubes := z4.append 6 z5
theorem z8Ok : Cover pMidSeven .small 13 z8 :=
  z4Ok.append z5Ok
def z9 : Cubes := z7.append 164 z8
theorem z9Ok : Cover pMidSeven .small 177 z9 :=
  z7Ok.append z8Ok
def z10 : Cubes := z9.append 177 z6
theorem z10Ok : Cover pMidSeven .small 180 z10 :=
  z9Ok.append z6Ok
def z11 : Cubes := (q1xInput.drop 2)
theorem z11Ok : Cover pMidSeven .small 18 z11 :=
  (q1xDone.slice (a:=2) (m:=18) (by decide +kernel)).cover
def z12 : Cubes := (q33xInput.drop 182)
theorem z12Ok : Cover pMidSeven .small 74 z12 :=
  (q33xDone.slice (a:=182) (m:=74) (by decide +kernel)).cover
def z13 : Cubes := q34xInput
theorem z13Ok : Cover pMidSeven .small 256 z13 :=
  q34xDone.cover
def z14 : Cubes := (q35xInput.drop 0)
theorem z14Ok : Cover pMidSeven .small 25 z14 :=
  (q35xDone.slice (a:=0) (m:=25) (by decide +kernel)).cover
def z15 : Cubes := (q76xInput.drop 6)
theorem z15Ok : Cover pMidSeven .small 7 z15 :=
  (q76xDone.slice (a:=6) (m:=7) (by decide +kernel)).cover
def z16 : Cubes := (q91xInput.drop 7)
theorem z16Ok : Cover pMidSeven .small 55 z16 :=
  (q91xDone.slice (offset:=7) (m:=55) (by decide +kernel)).apply (z10Ok.routeTo (v:=(q91xLeft.drop 7)) (code:=0x009b0099009700950093008b00890087008500830081007f007d007b00790073006e006c006a00680066006100a7005b00a600580056004f004d0049004600440042003d0036003400320030002e002c002a00a400250021001f001d001b0019001700150013000f000d00090003) (by decide +kernel) (by decide +kernel)) (z10Ok.routeTo (v:=(q91xRight.drop 7)) (code:=0x009c009a009800960094008c008a00880086008400820080007e007c007a0074006f006d006b006900670062005d005c005a005900570050004e004a004700450043003e0037003500330031002f002d002b0029002600220020001e001c001a0018001600140010000e000a0004) (by decide +kernel) (by decide +kernel))
def z17 : Cubes := (q107xInput.drop 0)
theorem z17Ok : Cover pMidSeven .small 23 z17 :=
  (q107xDone.slice (offset:=0) (m:=23) (by decide +kernel)).apply (z10Ok.routeTo (v:=(q107xLeft.drop 0)) (code:=0x009d008d007700750072007000af00630060005e005200ac004b004000ab003a0038002700230011000b00070005) (by decide +kernel) (by decide +kernel)) (z10Ok.routeTo (v:=(q107xRight.drop 0)) (code:=0x009e008e0078007600b000710065006400ae005f00530051004c0041003f00aa0039002800240012000c00080006) (by decide +kernel) (by decide +kernel))
def z18 : Cubes := (q118xInput.drop 3)
theorem z18Ok : Cover pMidSeven .small 6 z18 :=
  (q118xDone.slice (offset:=3) (m:=6) (by decide +kernel)).apply (z10Ok.routeTo (v:=(q118xLeft.drop 3)) (code:=0x00a1009f00b300b2005400b1) (by decide +kernel) (by decide +kernel)) (z10Ok.routeTo (v:=(q118xRight.drop 3)) (code:=0x00a200a000a900a800ad00a5) (by decide +kernel) (by decide +kernel))
def z19 : Cubes := (q128xInput.drop 0)
theorem z19Ok : Cover pMidSeven .small 6 z19 :=
  (q128xDone.slice (offset:=0) (m:=6) (by decide +kernel)).apply (z10Ok.routeTo (v:=(q128xLeft.drop 0)) (code:=0x009200550048003b00010000) (by decide +kernel) (by decide +kernel)) (z10Ok.routeTo (v:=(q128xRight.drop 0)) (code:=0x00a300910090008f003c0002) (by decide +kernel) (by decide +kernel))
def z20 : Cubes := z11.append 18 z12
theorem z20Ok : Cover pMidSeven .small 92 z20 :=
  z11Ok.append z12Ok
def z21 : Cubes := z13.append 256 z14
theorem z21Ok : Cover pMidSeven .small 281 z21 :=
  z13Ok.append z14Ok
def z22 : Cubes := z15.append 7 z16
theorem z22Ok : Cover pMidSeven .small 62 z22 :=
  z15Ok.append z16Ok
def z23 : Cubes := z17.append 23 z18
theorem z23Ok : Cover pMidSeven .small 29 z23 :=
  z17Ok.append z18Ok
def z24 : Cubes := z20.append 92 z21
theorem z24Ok : Cover pMidSeven .small 373 z24 :=
  z20Ok.append z21Ok
def z25 : Cubes := z22.append 62 z23
theorem z25Ok : Cover pMidSeven .small 91 z25 :=
  z22Ok.append z23Ok
def z26 : Cubes := z24.append 373 z25
theorem z26Ok : Cover pMidSeven .small 464 z26 :=
  z24Ok.append z25Ok
def z27 : Cubes := z26.append 464 z19
theorem z27Ok : Cover pMidSeven .small 470 z27 :=
  z26Ok.append z19Ok
def z28 : Cubes := (q1xInput.drop 20)
theorem z28Ok : Cover pMidSeven .small 89 z28 :=
  (q1xDone.slice (a:=20) (m:=89) (by decide +kernel)).cover
def z29 : Cubes := (q35xInput.drop 25)
theorem z29Ok : Cover pMidSeven .small 231 z29 :=
  (q35xDone.slice (a:=25) (m:=231) (by decide +kernel)).cover
def z30 : Cubes := q36xInput
theorem z30Ok : Cover pMidSeven .small 256 z30 :=
  q36xDone.cover
def z31 : Cubes := (q37xInput.drop 0)
theorem z31Ok : Cover pMidSeven .small 11 z31 :=
  (q37xDone.slice (a:=0) (m:=11) (by decide +kernel)).cover
def z32 : Cubes := (q60xInput.drop 0)
theorem z32Ok : Cover pMidSeven .small 2 z32 :=
  (q60xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z33 : Cubes := (q76xInput.drop 13)
theorem z33Ok : Cover pMidSeven .small 26 z33 :=
  (q76xDone.slice (a:=13) (m:=26) (by decide +kernel)).cover
def z34 : Cubes := (q82xInput.drop 0)
theorem z34Ok : Cover pMidSeven .small 9 z34 :=
  (q82xDone.slice (a:=0) (m:=9) (by decide +kernel)).cover
def z35 : Cubes := (q89xInput.drop 0)
theorem z35Ok : Cover pMidSeven .small 5 z35 :=
  (q89xDone.slice (a:=0) (m:=5) (by decide +kernel)).cover
def z36 : Cubes := (q91xInput.drop 62)
theorem z36Ok : Cover pMidSeven .small 130 z36 :=
  (q91xDone.slice (offset:=62) (m:=130) (by decide +kernel)).apply (z27Ok.routeTo (v:=(q91xLeft.drop 62)) (code:=0x01730171016d016b0167016501630161015f015d015b015801560152014e014c014a014701430141013f013d01d5013a013801360130012c012801240120011e011c01190116011401120110010e010c010a01c6010100ff00fb00f900f600f400f200ee00ec00ea00e801bf00e001ca00de00d900d600d400d000ce00cc00ca018d00c300bd00b900b700b5018700ae00ac00a700a300a1009f009d017700970090008c00870085007a007800730071006f006d006c006a006900670176017d005d01750058004f004c017c0049004500430040003e003c003a0038003500340005002f002e002b00290027002500230021001f001d001b001900170016001400130012) (by decide +kernel) (by decide +kernel)) (z27Ok.routeTo (v:=(q91xRight.drop 62)) (code:=0x01740172016e016c016801cf016401ce0160015e015c015901570153014f014d014b0148014401420140013e013c013b013901370131012d012901250121011f011d011a0117011501130111010f010d010b01070102010000fc00fa00f700f500f300ef00ed00eb00e900e50194019300df00da00d700d500d100cf00cd00cb00c600c400be00ba00b800b601b700af00ad00a800a400a200a0009e009a00980091008d00880086007b0079001000720070006e017e006b01b5006800660065005e01d100590050004d004b004a004600440041003f003d003b0039000a0009000600040003002c002a00280026002400220020001e001c001a00180001001501d00000) (by decide +kernel) (by decide +kernel))
def z37 : Cubes := (q107xInput.drop 23)
theorem z37Ok : Cover pMidSeven .small 9 z37 :=
  (q107xDone.slice (offset:=23) (m:=9) (by decide +kernel)).apply (z27Ok.routeTo (v:=(q107xLeft.drop 23)) (code:=0x014501cc00f800dc00c100bf00bb00b000aa) (by decide +kernel) (by decide +kernel)) (z27Ok.routeTo (v:=(q107xRight.drop 23)) (code:=0x014601cd019d00dd00c200c000bc00b100ab) (by decide +kernel) (by decide +kernel))
def z38 : Cubes := (q118xInput.drop 9)
theorem z38Ok : Cover pMidSeven .small 33 z38 :=
  (q118xDone.slice (offset:=9) (m:=33) (by decide +kernel)).apply (z27Ok.routeTo (v:=(q118xLeft.drop 9)) (code:=0x016f0169015a01540150013201aa010901080106010500fe00fd01c301c201c100f100f000e700e600e3019600e201d300c800c7001100b300b200830082000e01b3) (by decide +kernel) (by decide +kernel)) (z27Ok.routeTo (v:=(q118xRight.drop 9)) (code:=0x0170016a01c9015501510133011801a401c701a301c501a101a0017b017a01790199019801d401cb01be019701bd019501d201ba0186018501840084017f00630051) (by decide +kernel) (by decide +kernel))
def z39 : Cubes := (q128xInput.drop 6)
theorem z39Ok : Cover pMidSeven .small 63 z39 :=
  (q128xDone.slice (offset:=6) (m:=63) (by decide +kernel)).apply (z27Ok.routeTo (v:=(q128xLeft.drop 6)) (code:=0x01350134012f012e012b012a0127012600e1009900960095009400930092008f008e008b008a008900810080007f007e007d007c0077007600750074000f0064000d000c006200610060005f005c005b005a01b40057005600550054000b00530052004e004800470042003700360033000800320031000700300002002d) (by decide +kernel) (by decide +kernel)) (z27Ok.routeTo (v:=(q128xRight.drop 6)) (code:=0x0166016201b201b1014901b001af01ae0123012201c801ad01ac01ab011b01a901a801a701a601a50104010301c401a2019f019e01c0019c019b019a00e400db00d800d300d2019201bc01bb0191017800c901b90190018f018e018c00c5018b018a018901b8018800b401830182018100a9018001b600a600a5009c009b) (by decide +kernel) (by decide +kernel))
def z40 : Cubes := z28.append 89 z29
theorem z40Ok : Cover pMidSeven .small 320 z40 :=
  z28Ok.append z29Ok
def z41 : Cubes := z30.append 256 z31
theorem z41Ok : Cover pMidSeven .small 267 z41 :=
  z30Ok.append z31Ok
def z42 : Cubes := z32.append 2 z33
theorem z42Ok : Cover pMidSeven .small 28 z42 :=
  z32Ok.append z33Ok
def z43 : Cubes := z34.append 9 z35
theorem z43Ok : Cover pMidSeven .small 14 z43 :=
  z34Ok.append z35Ok
def z44 : Cubes := z36.append 130 z37
theorem z44Ok : Cover pMidSeven .small 139 z44 :=
  z36Ok.append z37Ok
def z45 : Cubes := z38.append 33 z39
theorem z45Ok : Cover pMidSeven .small 96 z45 :=
  z38Ok.append z39Ok
def z46 : Cubes := z40.append 320 z41
theorem z46Ok : Cover pMidSeven .small 587 z46 :=
  z40Ok.append z41Ok
def z47 : Cubes := z42.append 28 z43
theorem z47Ok : Cover pMidSeven .small 42 z47 :=
  z42Ok.append z43Ok
def z48 : Cubes := z44.append 139 z45
theorem z48Ok : Cover pMidSeven .small 235 z48 :=
  z44Ok.append z45Ok
def z49 : Cubes := z46.append 587 z47
theorem z49Ok : Cover pMidSeven .small 629 z49 :=
  z46Ok.append z47Ok
def z50 : Cubes := z49.append 629 z48
theorem z50Ok : Cover pMidSeven .small 864 z50 :=
  z49Ok.append z48Ok
def z51 : Cubes := (q1xInput.drop 109)
theorem z51Ok : Cover pMidSeven .small 147 z51 :=
  (q1xDone.slice (a:=109) (m:=147) (by decide +kernel)).cover
def z52 : Cubes := (q2xInput.drop 0)
theorem z52Ok : Cover pMidSeven .small 46 z52 :=
  (q2xDone.slice (a:=0) (m:=46) (by decide +kernel)).cover
def z53 : Cubes := (q37xInput.drop 11)
theorem z53Ok : Cover pMidSeven .small 245 z53 :=
  (q37xDone.slice (a:=11) (m:=245) (by decide +kernel)).cover
def z54 : Cubes := (q38xInput.drop 0)
theorem z54Ok : Cover pMidSeven .small 246 z54 :=
  (q38xDone.slice (a:=0) (m:=246) (by decide +kernel)).cover
def z55 : Cubes := (q60xInput.drop 2)
theorem z55Ok : Cover pMidSeven .small 10 z55 :=
  (q60xDone.slice (a:=2) (m:=10) (by decide +kernel)).cover
def z56 : Cubes := (q76xInput.drop 39)
theorem z56Ok : Cover pMidSeven .small 27 z56 :=
  (q76xDone.slice (a:=39) (m:=27) (by decide +kernel)).cover
def z57 : Cubes := (q82xInput.drop 9)
theorem z57Ok : Cover pMidSeven .small 34 z57 :=
  (q82xDone.slice (a:=9) (m:=34) (by decide +kernel)).cover
def z58 : Cubes := (q89xInput.drop 5)
theorem z58Ok : Cover pMidSeven .small 1 z58 :=
  (q89xDone.slice (a:=5) (m:=1) (by decide +kernel)).cover
def z59 : Cubes := (q91xInput.drop 192)
theorem z59Ok : Cover pMidSeven .small 218 z59 :=
  (q91xDone.slice (offset:=192) (m:=218) (by decide +kernel)).apply (z50Ok.routeTo (v:=(q91xLeft.drop 192)) (code:=0x0249024702450243023d023b0239023702350231022d0229031d031c022402220220021902150210020e020c020a02070205020101ff01fd01fb01f901f701f401ee01e801e601e401e101de01da01d801d601d401d201d001ce01cb01c7035c01c301ba01b601b201b001ac01aa01a801a401a201a0019c019a0198019601940192018f018e018b0318018701830181017f030f030d030b03090307017602b4030502f8016501630162015f026e025c025b03540157015503520150014e014a014501420057013e013b013401330131012f012a034403420256012501230121011f011c011a011701130111010f010c03410107010200ff033f00fc033e00f700f600f3033a004f004d0338029500ed004900ec00e9024b00e800e700e5032c00df00de00dc00db004200d800d100ce028d00c600c400c2025100bc00360034025000320322026b002b026a0268027000b400b200ae00ac00a80029002700a300a100250023009b00210098001f001d0096009400920090008e008c008a0086008400820080007e007800720070006e006c006a0068006600180062005f001400120010024d000e005b000b005a005900020000) (by decide +kernel) (by decide +kernel)) (z50Ok.routeTo (v:=(q91xRight.drop 192)) (code:=0x024a024802460244023e023c023a023802360232022e022a022602e9022502230221021a02160211020f020d020b020802060202020001fe01fc01fa01f801f501ef01e901e701e501e201df01db01d901d701d501d301d101cf01cc01c8035d01c401bb01b701b301b101ad01ab01a901a501a301a1019d019b01990197019501930190031a018c031901880312018201800310030e030c030a030802fb02fa030603040166016402ac0160026f035602a703550158015603530151014f014b014601430058013f013c0135005601320130012b0345034301270126012401220120011d011b0118011401120055010d010a01080103010000fd005400f80052033d00f4033b0050004e03390337004c004a004800ea00470300029300e6032d028f028e00dd032b0043004100d200cf00cd00c700c500c300c100bd0037003500b9003300b7026c002c02720269027100b500b300af00ad00a9002a002800a400a200260024009c002200990020001e0097009500930091001c008d008b0087008500830081007f007900730071001b006d006b00690067001900170060001500130011005e000f005c000c0007000600030001) (by decide +kernel) (by decide +kernel))
def z60 : Cubes := (q107xInput.drop 32)
theorem z60Ok : Cover pMidSeven .small 13 z60 :=
  (q107xDone.slice (offset:=32) (m:=13) (by decide +kernel)).apply (z50Ok.routeTo (v:=(q107xLeft.drop 32)) (code:=0x02f402f302eb02dd031602bf02a8034f034603330046003b0004) (by decide +kernel) (by decide +kernel)) (z50Ok.routeTo (v:=(q107xRight.drop 32)) (code:=0x03200241022802de031702c0015c03500347033400e2003c0005) (by decide +kernel) (by decide +kernel))
def z61 : Cubes := (q118xInput.drop 42)
theorem z61Ok : Cover pMidSeven .small 87 z61 :=
  (q118xDone.slice (offset:=42) (m:=87) (by decide +kernel)).apply (z50Ok.routeTo (v:=(q118xLeft.drop 42)) (code:=0x023f031f02330230031e021d0214021201f301ed01e001c5035a0359035801b501ae01a6019e018902cc018603150314018502c3017d02b70175017402b0016802aa015302a6034e034d034c0139013803030302034a034802a00119010e010b029b0299029700fe033c00f000ef03350331032f032e00e400e300e1004400d400cc003e0289032a0329003a0039032700bf032400be02860030002f00b6026d00a5009d0279007c007a001a0008) (by decide +kernel) (by decide +kernel)) (z50Ok.routeTo (v:=(q118xRight.drop 42)) (code:=0x02400266023402f2026502e602e202e0035f035e02dc02db035b0264026302d901af01a7019f02cd026202cb0261026002ca025f02c102b802f902b302b102f7025d0351014d025a0259025802a402a301370136034b03490257029f029e029d029c029a029803400255029602940336033203300254029202910290004500d5028c028b028a02530252028802870328032603250323024f0285028403210283027e027b024e0277027602750009) (by decide +kernel) (by decide +kernel))
def z62 : Cubes := (q128xInput.drop 69)
theorem z62Ok : Cover pMidSeven .small 114 z62 :=
  (q128xDone.slice (offset:=69) (m:=114) (by decide +kernel)).apply (z50Ok.routeTo (v:=(q128xLeft.drop 69)) (code:=0x02090204020301f601f201f101f0031b01ec01eb01ea01e301dd01dc01cd01ca01c901c601c201c101c002da01bf01be01bd01bc01b901b801b4015b015a015901540152014c02a5014901480147014401410140013d013a012e012d012c02a202a101290128011e024c01160115011001090106010501040101030100fb00fa005300f900f5005100f200f100ee004b00eb00e000da00d9004000d700d600d300d0003f00cb00ca003d00c900c8003800c000bb00ba00b80031002e002d0267008f00890088007d007b0077007600750074006f00650064006300610016005d000d000a) (by decide +kernel) (by decide +kernel)) (z50Ok.routeTo (v:=(q128xRight.drop 69)) (code:=0x02f602f50242022f02f1022c02f002ef02ee02ed022b02ec022702ea02e8021f021e02e702e502ff02e402e3021c021b02180217021302e102df02d8019102d702d602d502d402fe02d302d202d1018d02d002cf018a02ce02c90184031302fd031102c802c702c6017e02c502c402c2017c0357017b02be02fc02bd02bc02bb017a017902ba0178025e02b902b6017702b502b20173017201710170016f016e016d016c02af02ae016b016a0169016702ad02ab016102a9015e015d0274027300b1028200b000ab00aa028100a70280027f00a6027d00a0009f027c009e027a0278009a) (by decide +kernel) (by decide +kernel))
def z63 : Cubes := z51.append 147 z52
theorem z63Ok : Cover pMidSeven .small 193 z63 :=
  z51Ok.append z52Ok
def z64 : Cubes := z53.append 245 z54
theorem z64Ok : Cover pMidSeven .small 491 z64 :=
  z53Ok.append z54Ok
def z65 : Cubes := z55.append 10 z56
theorem z65Ok : Cover pMidSeven .small 37 z65 :=
  z55Ok.append z56Ok
def z66 : Cubes := z57.append 34 z58
theorem z66Ok : Cover pMidSeven .small 35 z66 :=
  z57Ok.append z58Ok
def z67 : Cubes := z59.append 218 z60
theorem z67Ok : Cover pMidSeven .small 231 z67 :=
  z59Ok.append z60Ok
def z68 : Cubes := z61.append 87 z62
theorem z68Ok : Cover pMidSeven .small 201 z68 :=
  z61Ok.append z62Ok
def z69 : Cubes := z63.append 193 z64
theorem z69Ok : Cover pMidSeven .small 684 z69 :=
  z63Ok.append z64Ok
def z70 : Cubes := z65.append 37 z66
theorem z70Ok : Cover pMidSeven .small 72 z70 :=
  z65Ok.append z66Ok
def z71 : Cubes := z67.append 231 z68
theorem z71Ok : Cover pMidSeven .small 432 z71 :=
  z67Ok.append z68Ok
def z72 : Cubes := z69.append 684 z70
theorem z72Ok : Cover pMidSeven .small 756 z72 :=
  z69Ok.append z70Ok
def z73 : Cubes := z72.append 756 z71
theorem z73Ok : Cover pMidSeven .small 1188 z73 :=
  z72Ok.append z71Ok
def z74 : Cubes := (q2xInput.drop 46)
theorem z74Ok : Cover pMidSeven .small 210 z74 :=
  (q2xDone.slice (a:=46) (m:=210) (by decide +kernel)).cover
def z75 : Cubes := (q3xInput.drop 0)
theorem z75Ok : Cover pMidSeven .small 60 z75 :=
  (q3xDone.slice (a:=0) (m:=60) (by decide +kernel)).cover
def z76 : Cubes := (q38xInput.drop 246)
theorem z76Ok : Cover pMidSeven .small 10 z76 :=
  (q38xDone.slice (a:=246) (m:=10) (by decide +kernel)).cover
def z77 : Cubes := q39xInput
theorem z77Ok : Cover pMidSeven .small 256 z77 :=
  q39xDone.cover
def z78 : Cubes := (q40xInput.drop 0)
theorem z78Ok : Cover pMidSeven .small 188 z78 :=
  (q40xDone.slice (a:=0) (m:=188) (by decide +kernel)).cover
def z79 : Cubes := (q60xInput.drop 12)
theorem z79Ok : Cover pMidSeven .small 30 z79 :=
  (q60xDone.slice (a:=12) (m:=30) (by decide +kernel)).cover
def z80 : Cubes := (q76xInput.drop 66)
theorem z80Ok : Cover pMidSeven .small 26 z80 :=
  (q76xDone.slice (a:=66) (m:=26) (by decide +kernel)).cover
def z81 : Cubes := (q80xInput.drop 0)
theorem z81Ok : Cover pMidSeven .small 2 z81 :=
  (q80xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z82 : Cubes := (q82xInput.drop 43)
theorem z82Ok : Cover pMidSeven .small 45 z82 :=
  (q82xDone.slice (a:=43) (m:=45) (by decide +kernel)).cover
def z83 : Cubes := (q89xInput.drop 6)
theorem z83Ok : Cover pMidSeven .small 1 z83 :=
  (q89xDone.slice (a:=6) (m:=1) (by decide +kernel)).cover
def z84 : Cubes := (q91xInput.drop 410)
theorem z84Ok : Cover pMidSeven .small 102 z84 :=
  (q91xDone.slice (offset:=410) (m:=102) (by decide +kernel)).apply (z73Ok.routeTo (v:=(q91xLeft.drop 410)) (code:=0x01250476047504730471009c01210120011f0098011d01190116009500930113010c04690466010904640462008a0088010701060084045f03d103f802b401000073007103f0006f0450044e044d044b03e8006300fb00f700f5032f032e02b3032d00590446044502f302ef032a02ea02e802e202e002dc02d900ed00560050004e00e6004c004900e10043004100d502ba00d0003d003b02b000c9002d02b802fd02fc00c6002303db001f00c3001d00150012000e02b700090007000502b60002000002d702d502d302d1) (by decide +kernel) (by decide +kernel)) (z73Ok.routeTo (v:=(q91xRight.drop 410)) (code:=0x0126047703d204740472009d0122009b009a0099011e00970117009600940114008e046a03fe008d04650463008b008900850460010503fd03fa03f9007601010074007204520070045103ee03ed03ea03e90064006200f800f6005f005e005b0449044703e303e202f102f002ee02eb02e902e302e102dd02da00ee00570051004f00e700e5004a00e200440042004000d200d100cf003c00cc002f002e00c8002a002900c700240022002000c4001e00160013000f00c1000a0008000600040003000102d802d602d402d2) (by decide +kernel) (by decide +kernel))
def z85 : Cubes := (q92xInput.drop 0)
theorem z85Ok : Cover pMidSeven .small 148 z85 :=
  (q92xDone.slice (offset:=0) (m:=148) (by decide +kernel)).apply (z73Ok.routeTo (v:=(q92xLeft.drop 0)) (code:=0x04300293042e02820280027e027c027a02780276027402720270026c026a026802650262025e025c025a025702550253024f024d024b0249024602cd02420240023d0239023402320230022e022c0227022502230221021f021d021b02190217020e020c03af0209020702030200049f049c049a01fc01f901f702b501f001ee01ec01e901e501e201e001de02ca02c901d701d502c802c701d101d001cd01ca0491048f0423048c048a01c400bb01c001bf01b601b201ae01ac01aa01a801a401a201a0019e019d019b019a0198019601940192018f018c018a018501830181017f017d017b01790177017501740172016e016b0169016601620160015e015b01580157015500af015300ad014c014b01490148041a013404820130012e0480047e040d040c009e) (by decide +kernel) (by decide +kernel)) (z73Ok.routeTo (v:=(q92xRight.drop 0)) (code:=0x0431029403c402a90281027f027d027b02790277027502730271026d026b026902660263025f025d025b0258025602540250024e024c024a0247024502430241023e023a023502330231022f022d02280226022402220220021e021c021a0218020f020d020b020a02080204020104290428049b01fd01fa01f801f601f101ef01ed01ea01e601e301e101df01dd01dc00c001d60493039f01d200bf00be01cb042504900424048d048b01c500bc01c100ba01b701b301af01ad01ab01a901a501a301a1019f00b9019c00b801990197019501930190018d018b0186018401820180017e017c017a0178017600b50173016f00b4016a016700b30161015f00b20159041f015600b0015400ae014d00ac014a00ab041b0135041000a600a503d3047f040e0478009f) (by decide +kernel) (by decide +kernel))
def z86 : Cubes := (q107xInput.drop 45)
theorem z86Ok : Cover pMidSeven .small 80 z86 :=
  (q107xDone.slice (offset:=45) (m:=80) (by decide +kernel)).apply (z73Ok.routeTo (v:=(q107xLeft.drop 45)) (code:=0x02aa02a303cd029d029b0297029503c9042f03c303c2042d03b703b403b003ae03ac03a701bb00b6018801630151041d01410387037e0379037504080406012900a2012801270364036200820347034003f7007700ff00fe03f20337033603eb006a00670066033103300060005c0448032c03e402e602e4032403210053005203150313031203dd0309043b00d3003e0035003202ff0025001a001802f502f4) (by decide +kernel) (by decide +kernel)) (z73Ok.routeTo (v:=(q107xRight.drop 45)) (code:=0x02ab02d002a2029e029c029802960292028f028e028b028a024402160210020501f501e801bc00b70189016401520388041c0140037f037a037604090407036803670366036501240363008303480341033f00780457045604550454045303ec006b0332044c00fc00fa0061005d005a02b203e502e702e5032500ec02b102bb00ea031400e9043f00d8043c00d4003f0036003304360026001b0019000c02af) (by decide +kernel) (by decide +kernel))
def z87 : Cubes := (q118xInput.drop 129)
theorem z87Ok : Cover pMidSeven .small 158 z87 :=
  (q118xDone.slice (offset:=129) (m:=158) (by decide +kernel)).apply (z73Ok.routeTo (v:=(q118xLeft.drop 129)) (code:=0x03da03d903d80285026e02610260025103b6023704a2022903d702110206049d01fe01fb03aa03a901f3042701eb049601e401da01d803a001d3049201cc048e00bd01c7039b039a01c2039701a60171016d015c015a0391038f01470146014303d6041900a900a7048504840133013204830131012f036d012b00a400a3047b036a036900a00361011a0118035d035c011501120092046d0111010f0357010e008f010d010b010a0353035203500108008c034d034c045e008103460080007f007e045b0104007d007c007b007a045a03f30103033a03390102007500fd006d0069006803e7044a02f2005802ed02ec02de04440055031c005400e8004d030f0441030d004700e000dc00db044003de043d00ce00cd00cb003a00390037003400310030043903010300002b0434002802f80027001c00170010000d) (by decide +kernel) (by decide +kernel)) (z73Ok.routeTo (v:=(q118xRight.drop 129)) (code:=0x029902cf02ce042b026f03ba03b903b804a303b502cc04a102cb03b104a0049e03ad049903ab049801f401f203a8049703a603a403a204950494039e039d02c6039c048904880487039901b401a703950394015d039303920390038e038d038a02c402c304170415048603740373037203710370036f047d047c036c036b02c2047a047900a102c10360035f035e0470035b035a046f046e03590358046c035604020355046b0354046804670351034f034e02c00461034b0349045d045c0345034402bf0343034203f603f503d0033e033d033b02be0459045803380335044f0334033302bd02bc032b03290328032702df032603e1031d031b0443031103100442030e0048030c030b030a00da00d9043e03080307043a0306030503dc03040303030202b904380437043502fb02f90433043202f702f6001103ce) (by decide +kernel) (by decide +kernel))
def z88 : Cubes := (q128xInput.drop 183)
theorem z88Ok : Cover pMidSeven .small 106 z88 :=
  (q128xDone.slice (offset:=183) (m:=106) (by decide +kernel)).apply (z73Ok.routeTo (v:=(q128xLeft.drop 183)) (code:=0x02670264025902520248023f023c023b02380236022b022a021503b3021403b202130212020201ff01e701db03a503a301d903a101d4042601cf01ce01c901c801c6042201c30191018e01870170016c0168016500b10150014f014e00aa013603d4012d012c040f012a040b040a01230405011c011b040401100091040300900401040003ff0087008603fc03fb03f40079033c03f1006e03ef006c03cf006500f900f403e602db00e400e3004b00df00de00dd0046004500d700d6003800ca002c02fe02fa00c5002100c20014000b02ae02ac) (by decide +kernel) (by decide +kernel)) (z73Ok.routeTo (v:=(q128xRight.drop 183)) (code:=0x02a802a702a602a502a402a102a003cc029f03cb029a03ca029103c803c703c603c50290028d028c0289028803c103c003bf03be03bd042c0287028603bc03bb0284042a028301be01bd01ba0421039801b901b801b501b10396042001b0014502c5038c0144038b01420389041e03860385013f013e03840418013d0383013c0382038103d5013b00a8041603800414013a0413037d0139037c01380412037b01370411037803770481036e00f200f10323032200f000ef00eb0320031f031e034a03e0031a03df031903180317031600f302ad) (by decide +kernel) (by decide +kernel))
def z89 : Cubes := z74.append 210 z75
theorem z89Ok : Cover pMidSeven .small 270 z89 :=
  z74Ok.append z75Ok
def z90 : Cubes := z76.append 10 z77
theorem z90Ok : Cover pMidSeven .small 266 z90 :=
  z76Ok.append z77Ok
def z91 : Cubes := z78.append 188 z79
theorem z91Ok : Cover pMidSeven .small 218 z91 :=
  z78Ok.append z79Ok
def z92 : Cubes := z80.append 26 z81
theorem z92Ok : Cover pMidSeven .small 28 z92 :=
  z80Ok.append z81Ok
def z93 : Cubes := z82.append 45 z83
theorem z93Ok : Cover pMidSeven .small 46 z93 :=
  z82Ok.append z83Ok
def z94 : Cubes := z84.append 102 z85
theorem z94Ok : Cover pMidSeven .small 250 z94 :=
  z84Ok.append z85Ok
def z95 : Cubes := z86.append 80 z87
theorem z95Ok : Cover pMidSeven .small 238 z95 :=
  z86Ok.append z87Ok
def z96 : Cubes := z89.append 270 z90
theorem z96Ok : Cover pMidSeven .small 536 z96 :=
  z89Ok.append z90Ok
def z97 : Cubes := z91.append 218 z92
theorem z97Ok : Cover pMidSeven .small 246 z97 :=
  z91Ok.append z92Ok
def z98 : Cubes := z93.append 46 z94
theorem z98Ok : Cover pMidSeven .small 296 z98 :=
  z93Ok.append z94Ok
def z99 : Cubes := z95.append 238 z88
theorem z99Ok : Cover pMidSeven .small 344 z99 :=
  z95Ok.append z88Ok
def z100 : Cubes := z96.append 536 z97
theorem z100Ok : Cover pMidSeven .small 782 z100 :=
  z96Ok.append z97Ok
def z101 : Cubes := z98.append 296 z99
theorem z101Ok : Cover pMidSeven .small 640 z101 :=
  z98Ok.append z99Ok
def z102 : Cubes := z100.append 782 z101
theorem z102Ok : Cover pMidSeven .small 1422 z102 :=
  z100Ok.append z101Ok
def z103 : Cubes := (q3xInput.drop 60)
theorem z103Ok : Cover pMidSeven .small 196 z103 :=
  (q3xDone.slice (a:=60) (m:=196) (by decide +kernel)).cover
def z104 : Cubes := (q4xInput.drop 0)
theorem z104Ok : Cover pMidSeven .small 64 z104 :=
  (q4xDone.slice (a:=0) (m:=64) (by decide +kernel)).cover
def z105 : Cubes := (q40xInput.drop 188)
theorem z105Ok : Cover pMidSeven .small 68 z105 :=
  (q40xDone.slice (a:=188) (m:=68) (by decide +kernel)).cover
def z106 : Cubes := q41xInput
theorem z106Ok : Cover pMidSeven .small 256 z106 :=
  q41xDone.cover
def z107 : Cubes := (q42xInput.drop 0)
theorem z107Ok : Cover pMidSeven .small 34 z107 :=
  (q42xDone.slice (a:=0) (m:=34) (by decide +kernel)).cover
def z108 : Cubes := (q60xInput.drop 42)
theorem z108Ok : Cover pMidSeven .small 40 z108 :=
  (q60xDone.slice (a:=42) (m:=40) (by decide +kernel)).cover
def z109 : Cubes := (q76xInput.drop 92)
theorem z109Ok : Cover pMidSeven .small 25 z109 :=
  (q76xDone.slice (a:=92) (m:=25) (by decide +kernel)).cover
def z110 : Cubes := (q80xInput.drop 2)
theorem z110Ok : Cover pMidSeven .small 4 z110 :=
  (q80xDone.slice (a:=2) (m:=4) (by decide +kernel)).cover
def z111 : Cubes := (q82xInput.drop 88)
theorem z111Ok : Cover pMidSeven .small 40 z111 :=
  (q82xDone.slice (a:=88) (m:=40) (by decide +kernel)).cover
def z112 : Cubes := (q84xInput.drop 0)
theorem z112Ok : Cover pMidSeven .small 2 z112 :=
  (q84xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z113 : Cubes := (q92xInput.drop 148)
theorem z113Ok : Cover pMidSeven .small 282 z113 :=
  (q92xDone.slice (offset:=148) (m:=282) (by decide +kernel)).apply (z102Ok.routeTo (v:=(q92xLeft.drop 148)) (code:=0x02ce02cc02ca02c802c702c302c102bf02bd02bb02b902b702b302ae02ac02aa02a802a702a302a1029f029d0522052102880285027f027d027b0279027702760271026d026a0430042f0265026402620261042b042a025a025902570255025302490248042202460244023e023c0237023502310589022f0419022b0229030802ee0224058605840413022104100100021a021802150212021100fd04080407020f020e0406020c02ed0307020602ec04020515020101ff0514051303fc051201f801f503fa00f601f301f001ee01ec01e801e401e201de057800f001dc00ec03ec00ea01d9057001d801d601d401d100e103dd00dd00db01bf01af01ad01ab01a900d901a701a601a201a0019e01990193018e018c018501830181017f017d017c017b0179017803d803d7017400d300d1016f00ce016d016a03d303d1016300c90161015a00c600c4047201580156015400c100bf02ea014f014d014b00bc03c000ba03bf056703bd056603bc013e013a00b4013500ad00a7055f00a0009e01270303009a030104e2046304e1009702e405550398009002e30550008b038b0385038404c504c404c302fc02e102e002df045a0381045802fb0072006f011604b3006b04b10377053d03750068044f0060005e02fa02f9005c005a0339036c033402dd0366032e0057005102dc01130536035a02f600470041003f003b02da0033002d04920027052c0020043a00110438000c000a0436000802d802d703410340032a0326031e031c031b03150313031102f2) (by decide +kernel) (by decide +kernel)) (z102Ok.routeTo (v:=(q92xRight.drop 148)) (code:=0x02cf02cd02cb02c9010d02c402c202c002be02bc02ba02b802b402af02ad02ab010c010b02a402a202a0029e0523047a02b002860280027e027c027a027802a90272026e026b026802670266010802630107025f025e025b0106025802560254024a0105024701040245023f023d02380236023202300103022e022c022a022702260225051b051a0222010202200101021b02190216021300ff00fe0409021000fc00fb020d00fa020b0517020700f90202040100f8020003fe057a03fd03fb01f901f601f400f700f501f101ef01ed01e900f201e301df01dd00f100ef00ed01da00eb00e9057100e801d700e500e400e200df00de00dc047301b001ae01ac01aa00da01a8029c01a301a1019f019a0194018f018d01860184018200d6017e03da03d9017a00d501770176017500d400d200d000cf016e016b03d403d200cc00ca0162015b00c700c5015900c30157015500c200c001500471014e014c00bd014600bb00b904fc014004fb00b8013f013b00b5013600ae00a800a200a1009f01280124009b04e404e3046400990098012205560096009104d9008d008c0081054704c6007a00790078045d038304bb0076045b00740459045700730070006e0455006c053e037804b00376006900620061005f0372053c005d005b033a03370335005904ab032f005800520114035d04a0035b043f004800420040003c003a0034002e04930028048e0021048a00120439000d000b04370009034500070006000500040327031f032c032b031603140312030f) (by decide +kernel) (by decide +kernel))
def z114 : Cubes := (q107xInput.drop 125)
theorem z114Ok : Cover pMidSeven .small 188 z114 :=
  (q107xDone.slice (offset:=125) (m:=188) (by decide +kernel)).apply (z102Ok.routeTo (v:=(q107xLeft.drop 125)) (code:=0x02f002b102a50109043402740273026f042d042c051f0427025c024c04230243058b0420041e051c0239041c041a058805190518040d021d021c040a0581057f057d051602030400057b03ff0510050e03f301e101e0057503ed0573050703ea057201d503e403e3056f056e01d200e001cf03dc03db019c019b0196018a01870172017003d503ce03cc015e00c8015103c803c603c403c203c103be01430565056400b603b903b800b100b0012d03b303b200a604f7056103b003ae04f204ee04ec03a903a803a504e703a30557039f039d04e0039704dc0393055204da008e0087054c04d0054b04ce04cd0084038c04cb0082007e04be04bc045c011700750380037f0071037d0540037b0456006a03790066053b037004af036e033803330332032d03630056036104a2035e0534049e049c0050004f004e053105300111003d003104950029035303500022052b052a001e001c0019001700150014034c034a000e0347034303420328032402d5031d031903170524) (by decide +kernel) (by decide +kernel)) (z102Ok.routeTo (v:=(q107xRight.drop 125)) (code:=0x02f102b202a6010a0435027504310270042e0260042904280426024d024b02ef04210242041f058a023a041d041b022305830582040e040c040b0217020a0580057e057c020401fd01fc01fb0511050f01e703f103f0057605090574050803eb050603e703e5050403e203e1056b03df03de01ba04fe019d03050197018b018804fd017103d603cf03cd03ca015d0152056803c703c503c301490145014403bb03ba013801370132013004fa03b603b40563012a04f80562056003af03ab04ef04ed04eb04ea03a604e803a4055803a0039e0300011e04dd039404db0392008f0088054d04d1039004cf038f038e038d04cc0083054904bf05460545038204b604b50543037e054104b4037c053f04b2037a0067037102de044c036f036d044b044a0365036404a7036204a305370535049f049d05330532035c0112049b0359003e0032052f002a002603510023048d034f001f001d02d9034e0016034d0529034b034804870344010e0329033f02f402f3031a031802d4) (by decide +kernel) (by decide +kernel))
def z115 : Cubes := (q118xInput.drop 287)
theorem z115Ok : Cover pMidSeven .small 96 z115 :=
  (q118xDone.slice (offset:=287) (m:=96) (by decide +kernel)).apply (z102Ok.routeTo (v:=(q118xLeft.drop 287)) (code:=0x04850481047f058d058c0424051e051d0233040f00f400f301eb01ea050c057901db00ee00e700e601d301d000e301b600d7056a056903c90470012c00ac046f00a500a40125009d009c04e50559011c0094011b00930092011a04d704d6008a0089008600850080007f04c9007d0388007c007b04c2007704c004ba04b804b7006d0453006500640063044d0336033000540053053804a1003900380037003603560035002f043d002c002b0025001b001a001300100349000f048605260003) (by decide +kernel) (by decide +kernel)) (z102Ok.routeTo (v:=(q118xRight.drop 287)) (code:=0x030b04820480025204250250024f024e0234021f03f703f603f5050d030604740577050a050503e60502050004ff01b700d8015f03cb015c013904f903b503b103ad03ac02e504e903a7030201230554055304df039604de039504d8055104d504d404d20391038a054a04ca038902ff0387046002fd04c10119054404b9011805420454045003740373044e036b033104a604a5053902f70358043e0357049a049903550497052e043c0354052d048c048b0489048805280527034602f50525) (by decide +kernel) (by decide +kernel))
def z116 : Cubes := (q128xInput.drop 289)
theorem z116Ok : Cover pMidSeven .small 145 z116 :=
  (q128xDone.slice (offset:=289) (m:=145) (by decide +kernel)).apply (z102Ok.routeTo (v:=(q128xLeft.drop 289)) (code:=0x02c602c502b602b50284028302820281026c0269025d025102410240023b022d022804180479021e02140478020902080477040301fe047601fa01f70475050301ce01b201b101a501a401980195019201910190018901800173016c0169016801670166016500cd016400cb03d00160015300be014a014801470142014100b7013d013c02e9013402e80133013102e700b303b700b2012f012e00af00ab012b00aa00a904f6012904f500a304e60468046604650462011d04d302e2045e04bd04520451030d011500550445044404430360035f04a40442004d004c04410440004b004a0049004600450044004302db0498003004960494049104900110048f0024043b03520018010f00020001000002d603250323032203210320030c0310030e) (by decide +kernel) (by decide +kernel)) (z102Ok.routeTo (v:=(q128xRight.drop 289)) (code:=0x02d302d202d102d0029b029a0299029802970296029502940293029202910290030a04840483028f028e047e0309028d047d0433028c047c028b028a047b052002890287043201cd01cc01cb01ca01c901c801c701c601c501c401c30417041601c204150587041405850412041101c101c0020501be0405040401bd01bc01bb01f203f903f803f402eb01b901b801e601e5050b03f203ef03ee01b501b403e903e801b30501056d056c03e004f404f3046e046d046c012604f102e6046b04f00304046a033b055e03aa055d04690449055c055b055a046703a203a104480461039c039b01210120039a011f03990095054f054e04a904a8038604c802fe054804c7045f02f80447044604ae04ad04ac036a03690368036704aa053a033e033d033c) (by decide +kernel) (by decide +kernel))
def z117 : Cubes := z103.append 196 z104
theorem z117Ok : Cover pMidSeven .small 260 z117 :=
  z103Ok.append z104Ok
def z118 : Cubes := z105.append 68 z106
theorem z118Ok : Cover pMidSeven .small 324 z118 :=
  z105Ok.append z106Ok
def z119 : Cubes := z107.append 34 z108
theorem z119Ok : Cover pMidSeven .small 74 z119 :=
  z107Ok.append z108Ok
def z120 : Cubes := z109.append 25 z110
theorem z120Ok : Cover pMidSeven .small 29 z120 :=
  z109Ok.append z110Ok
def z121 : Cubes := z111.append 40 z112
theorem z121Ok : Cover pMidSeven .small 42 z121 :=
  z111Ok.append z112Ok
def z122 : Cubes := z113.append 282 z114
theorem z122Ok : Cover pMidSeven .small 470 z122 :=
  z113Ok.append z114Ok
def z123 : Cubes := z115.append 96 z116
theorem z123Ok : Cover pMidSeven .small 241 z123 :=
  z115Ok.append z116Ok
def z124 : Cubes := z117.append 260 z118
theorem z124Ok : Cover pMidSeven .small 584 z124 :=
  z117Ok.append z118Ok
def z125 : Cubes := z119.append 74 z120
theorem z125Ok : Cover pMidSeven .small 103 z125 :=
  z119Ok.append z120Ok
def z126 : Cubes := z121.append 42 z122
theorem z126Ok : Cover pMidSeven .small 512 z126 :=
  z121Ok.append z122Ok
def z127 : Cubes := z124.append 584 z125
theorem z127Ok : Cover pMidSeven .small 687 z127 :=
  z124Ok.append z125Ok
def z128 : Cubes := z126.append 512 z123
theorem z128Ok : Cover pMidSeven .small 753 z128 :=
  z126Ok.append z123Ok
def z129 : Cubes := z127.append 687 z128
theorem z129Ok : Cover pMidSeven .small 1440 z129 :=
  z127Ok.append z128Ok
def z130 : Cubes := (q4xInput.drop 64)
theorem z130Ok : Cover pMidSeven .small 192 z130 :=
  (q4xDone.slice (a:=64) (m:=192) (by decide +kernel)).cover
def z131 : Cubes := (q5xInput.drop 0)
theorem z131Ok : Cover pMidSeven .small 90 z131 :=
  (q5xDone.slice (a:=0) (m:=90) (by decide +kernel)).cover
def z132 : Cubes := (q42xInput.drop 34)
theorem z132Ok : Cover pMidSeven .small 222 z132 :=
  (q42xDone.slice (a:=34) (m:=222) (by decide +kernel)).cover
def z133 : Cubes := (q43xInput.drop 0)
theorem z133Ok : Cover pMidSeven .small 107 z133 :=
  (q43xDone.slice (a:=0) (m:=107) (by decide +kernel)).cover
def z134 : Cubes := (q60xInput.drop 82)
theorem z134Ok : Cover pMidSeven .small 45 z134 :=
  (q60xDone.slice (a:=82) (m:=45) (by decide +kernel)).cover
def z135 : Cubes := (q76xInput.drop 117)
theorem z135Ok : Cover pMidSeven .small 22 z135 :=
  (q76xDone.slice (a:=117) (m:=22) (by decide +kernel)).cover
def z136 : Cubes := (q80xInput.drop 6)
theorem z136Ok : Cover pMidSeven .small 8 z136 :=
  (q80xDone.slice (a:=6) (m:=8) (by decide +kernel)).cover
def z137 : Cubes := (q82xInput.drop 128)
theorem z137Ok : Cover pMidSeven .small 24 z137 :=
  (q82xDone.slice (a:=128) (m:=24) (by decide +kernel)).cover
def z138 : Cubes := (q92xInput.drop 430)
theorem z138Ok : Cover pMidSeven .small 82 z138 :=
  (q92xDone.slice (offset:=430) (m:=82) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q92xLeft.drop 430)) (code:=0x057300a1046d009f0128012700990125009701240120056b0569011c011a02850090008e046704650459007c0079006e0332006b028000660064029f0062027f032b027e029d005f0108027d005b0059027c04350434027a0319042d042c004004ce04cd003c003a04cc02d30423042102980302041e04c7041305320035052e002c00250022040b0273040004b502c4026d029303f502ac02b802b6026b02b5029202b0) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q92xRight.drop 430)) (code:=0x035c00a2046e00a0009e009b009a0126009800960121056c056a011d011b01180091008f05670466045a007d007a006f0333006c006800670065010b006304e80061032a044500600109005e005c005a04e2005004da04cf042f042e03150041003f0427003d003b042502d404c9042202d202d1041f02cc041405330036052f002d00260023001c04030401000f02c503f703f602c702ba02b902b7026c02c002d902b1) (by decide +kernel) (by decide +kernel))
def z139 : Cubes := (q93xInput.drop 0)
theorem z139Ok : Cover pMidSeven .small 192 z139 :=
  (q93xDone.slice (offset:=0) (m:=192) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q93xLeft.drop 0)) (code:=0x0290028f02630261025f025d025b0257025502530251024f024e02a702a6024a0249024702430241023f023d023b02390238023402320230022e022c022902270225059e02230221021f021e021a0218021602140212021103e5020e020b020602040202020101ff00f901fd01fb01f901f701f101ef01ed01eb01ea01e801e601e401e201e001dd00f501d801d703df03de01d201d101cf01ce01cd01cc02a504ab01ca01c301c101bf059a01bb01ba059801b801b701b501b301af01ae01ac01ab02a402a304a803d2059601a701a604a504a304a201a301a1019e00e6019a01980196019504a0049d059203bc049b049a0190018e03b900e20498018b0189059000e0018500de03b5018203b40180017f017e028a017b017900da0173017100d80170016e0490048e00cd00ca0163048401620160047601560154015203740150014f014d03720288014a014901470145014301420140013f057c013e0472013d057a00af057905780576036900ad00ab02870134013201310574012c012b) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q93xRight.drop 0)) (code:=0x02910268026402620260025e025c025802560254025202500101024d024c024b03f20248024402420240023e023c023a0100023502330231022f022d050e02280226059f02240222022003eb021b021902170215021300ff0210020f00fe00fd0205020300fb020000fa01fe01fc01fa01f801f201f001ee01ec00f801e901e701e501e301e100f700f600f404ac03e001d401d300f301d000f200f100f001cb03dd00ef03d901c201c0059b01bc00ee059903d603d501b601b401b003d401ad00ed03d301aa04a901a901a800ec00eb04a604a4059501a401a200e900e7019b0199019700e504a1049e059303bd049c059100e4018f018d00e30499018c018a018700e1018600df01840183018100dd00dc03b1028b017c017a00db0174017200d900d500d3058a048f00ce00cb00c9048500c801610477037501550153015100b900b8014e037300b7014b037001480146014400b6014100b5036f00b4047300b3036b00b00471036a0577013a00ae00ac01370135013300a8036500a70363) (by decide +kernel) (by decide +kernel))
def z140 : Cubes := (q107xInput.drop 313)
theorem z140Ok : Cover pMidSeven .small 118 z140 :=
  (q107xDone.slice (offset:=313) (m:=118) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q107xLeft.drop 313)) (code:=0x021c020c0209020703e201bd01b103ce03c8019f019d028c050b05940509050701910506058c03a30503050100cc016404fd00c504fb04fa04f800c000b100a90366012d03610360035f035d00a600a501230570056d04f40350008d05660563008600830081055304f0007404ed006904e10054005304dc0051004d004b004a031f04d205400046031b00420311030f030d04ca02d5030604c802cf02cd02cb02c9053904c5040f02f604c104bf04be001f040c052404b9051f001402ed040404b6001104b404b2000904b1000802e60005000302e2051a051805160514051202bf03f402bc051002b403f3) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q107xRight.drop 313)) (code:=0x021d020d020a03e301dc01be01b203cf03c901a003c4028d03c30194050a050803bb03ba017d03a4050405020389038804fe015f04fc058004f9037a013b04f6036703640362012a0129035e035b035a02860571056e04f504f3011702840564011200840082055404f1007504ee006a03260055043e04dd0052004e004c04db0320027b04330047031c004303120310030e04cb03090279030302d002ce02ff02ca053a04c602f8002b04c204c002760020052504bb02f004b800150274040504b7001202ea04b302e903fc02e804b00006000402e304af051905170515051302df02ae02ad051102ab02d7) (by decide +kernel) (by decide +kernel))
def z141 : Cubes := (q118xInput.drop 383)
theorem z141Ok : Cover pMidSeven .small 129 z141 :=
  (q118xDone.slice (offset:=383) (m:=129) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q118xLeft.drop 383)) (code:=0x00d700d6016f00d400d1016803950392038f00d0048801650486038500c7048200c6038100c40480047e015e00c3037b00bf00bd00bc00bb057d0470046f00a3009c00950568046a046800940093008b0088033e0080055e055d045e03390338055c055b055905570555007b033700770456054f0073054c054a00710070044c04eb04ea044a054904480546005d054404420440005800570056043c043a04380436004f0049004804d304310044042a0428042602d602c8041d053b02fd053604c4041802fc0416053405300033003200310030002f002e002a002700210526001d001b001905220520051e00130271000e000a000102c302c202be02bd02bb02b2) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q118xRight.drop 383)) (code:=0x03a603a503a0039f03970585039605830390038e0581028904ff0386038404830383038203800481047f047d037c0478037903780377057f057e0368057500a4035803520351046b0469034f034e03480343033f0560055f0281045f045d045c02a102a0045b05580556055204580551045705500455054d054b03350334044d0331010a044b029e044905470328044404430441043f03250324043d043b0439043703230542031e04d404320318042b0429053f030a053d0297053c01050537053504190277041702960295052d02f7052c052b052a0529052802f302f2052702f102ef001a0523052102940408027202eb03fd02e402e003f802de02dd02db050f) (by decide +kernel) (by decide +kernel))
def z142 : Cubes := (q119xInput.drop 0)
theorem z142Ok : Cover pMidSeven .small 18 z142 :=
  (q119xDone.slice (offset:=0) (m:=18) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q119xLeft.drop 0)) (code:=0x04ae028e0259022a059c04ad020801a500ea00e803bf0193049f018803ab049501780177) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q119xRight.drop 0)) (code:=0x01030102025a022b059d03e603e403cb03ca03c503c003be02a203b603ac049603aa03a9) (by decide +kernel) (by decide +kernel))
def z143 : Cubes := (q128xInput.drop 434)
theorem z143Ok : Cover pMidSeven .small 78 z143 :=
  (q128xDone.slice (offset:=434) (m:=78) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q128xLeft.drop 434)) (code:=0x010c007804ef054e0076033600720454045304520451006d032d02780538041a04c30039003802fb02fa041504120037053104110104041002f9003402f50029040e002802f4002404bd040d001e04bc04ba040a0018027500170016051d02ee04090407040602ec051c001002700402051b03ff03fe000d000c000b02e700070002026f02e503fb03fa000002c602e103f9026e02c102b302af026a) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q128xRight.drop 434)) (code:=0x038700ba0474037f037e037d00c2047c047b047a047900be045004ec044f044e02fe04e90330032f032e0548041c032c04470545010604460329010704e704e604e504e404e3032704e004df04de0543041b04d904d804d704d604d5029c032203210541031d04d104d00045031a0430029b0317031603140313003e053e030c030b030803070424029a03050304042002990301030002dc02da02d8) (by decide +kernel) (by decide +kernel))
def z144 : Cubes := (q129xInput.drop 0)
theorem z144Ok : Cover pMidSeven .small 103 z144 :=
  (q129xDone.slice (offset:=0) (m:=103) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q129xLeft.drop 0)) (code:=0x026902670237023600fc01f601f501f401f301df01de01db01da03e101d901d601d501c401b901920505049404930492048700cf00c101580157014c0371057b036e036d036c013c00b20139013800aa01360130012f012e0359009d0357057203560122046c056f035503540353011f011e00920119034d034c034b034a0349008c03470346034504640116034401150114008a0113008902830282046305650462034203410340008700850461046005620561033d033c033b0111033a0110010f010e04f2055a010d007f007e) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q129xRight.drop 0)) (code:=0x02aa02a90266026502a8024603f1024503f003ef03ee03ed03ec03ea03e903e803e701c901c801c7050d03dc050c04aa03db01c601c503da015d03d803d704a703d1059703d003cd03cc03c703c6015c019c015b03c203c103b803b7058f058e03b303b2058d049703b003af03ae03ad015a01760175049103a8058b03a703a203a1039e03760589039d0588039c016d016c016b016a0169039b00d2048d048c05870586039a0399039801670584048b048a04890394039305820391038d038c038b016604750500038a015904f7) (by decide +kernel) (by decide +kernel))
def z145 : Cubes := z130.append 192 z131
theorem z145Ok : Cover pMidSeven .small 282 z145 :=
  z130Ok.append z131Ok
def z146 : Cubes := z132.append 222 z133
theorem z146Ok : Cover pMidSeven .small 329 z146 :=
  z132Ok.append z133Ok
def z147 : Cubes := z134.append 45 z135
theorem z147Ok : Cover pMidSeven .small 67 z147 :=
  z134Ok.append z135Ok
def z148 : Cubes := z136.append 8 z137
theorem z148Ok : Cover pMidSeven .small 32 z148 :=
  z136Ok.append z137Ok
def z149 : Cubes := z138.append 82 z139
theorem z149Ok : Cover pMidSeven .small 274 z149 :=
  z138Ok.append z139Ok
def z150 : Cubes := z140.append 118 z141
theorem z150Ok : Cover pMidSeven .small 247 z150 :=
  z140Ok.append z141Ok
def z151 : Cubes := z142.append 18 z143
theorem z151Ok : Cover pMidSeven .small 96 z151 :=
  z142Ok.append z143Ok
def z152 : Cubes := z145.append 282 z146
theorem z152Ok : Cover pMidSeven .small 611 z152 :=
  z145Ok.append z146Ok
def z153 : Cubes := z147.append 67 z148
theorem z153Ok : Cover pMidSeven .small 99 z153 :=
  z147Ok.append z148Ok
def z154 : Cubes := z149.append 274 z150
theorem z154Ok : Cover pMidSeven .small 521 z154 :=
  z149Ok.append z150Ok
def z155 : Cubes := z151.append 96 z144
theorem z155Ok : Cover pMidSeven .small 199 z155 :=
  z151Ok.append z144Ok
def z156 : Cubes := z152.append 611 z153
theorem z156Ok : Cover pMidSeven .small 710 z156 :=
  z152Ok.append z153Ok
def z157 : Cubes := z154.append 521 z155
theorem z157Ok : Cover pMidSeven .small 720 z157 :=
  z154Ok.append z155Ok
def z158 : Cubes := z156.append 710 z157
theorem z158Ok : Cover pMidSeven .small 1430 z158 :=
  z156Ok.append z157Ok
def z159 : Cubes := (q5xInput.drop 90)
theorem z159Ok : Cover pMidSeven .small 166 z159 :=
  (q5xDone.slice (a:=90) (m:=166) (by decide +kernel)).cover
def z160 : Cubes := q6xInput
theorem z160Ok : Cover pMidSeven .small 256 z160 :=
  q6xDone.cover
def z161 : Cubes := (q7xInput.drop 0)
theorem z161Ok : Cover pMidSeven .small 37 z161 :=
  (q7xDone.slice (a:=0) (m:=37) (by decide +kernel)).cover
def z162 : Cubes := (q43xInput.drop 107)
theorem z162Ok : Cover pMidSeven .small 149 z162 :=
  (q43xDone.slice (a:=107) (m:=149) (by decide +kernel)).cover
def z163 : Cubes := (q44xInput.drop 0)
theorem z163Ok : Cover pMidSeven .small 145 z163 :=
  (q44xDone.slice (a:=0) (m:=145) (by decide +kernel)).cover
def z164 : Cubes := (q60xInput.drop 127)
theorem z164Ok : Cover pMidSeven .small 55 z164 :=
  (q60xDone.slice (a:=127) (m:=55) (by decide +kernel)).cover
def z165 : Cubes := (q76xInput.drop 139)
theorem z165Ok : Cover pMidSeven .small 42 z165 :=
  (q76xDone.slice (a:=139) (m:=42) (by decide +kernel)).cover
def z166 : Cubes := (q80xInput.drop 14)
theorem z166Ok : Cover pMidSeven .small 10 z166 :=
  (q80xDone.slice (a:=14) (m:=10) (by decide +kernel)).cover
def z167 : Cubes := (q82xInput.drop 152)
theorem z167Ok : Cover pMidSeven .small 23 z167 :=
  (q82xDone.slice (a:=152) (m:=23) (by decide +kernel)).cover
def z168 : Cubes := (q93xInput.drop 192)
theorem z168Ok : Cover pMidSeven .small 214 z168 :=
  (q93xDone.slice (offset:=192) (m:=214) (by decide +kernel)).apply (z158Ok.routeTo (v:=(q93xLeft.drop 192)) (code:=0x0595028e028b028a025e025c025a02580256025402520250024e02480244024202410240023a02340231022b0229021b02120211020f020d020b011102090208020602040202020001fe01fa01f701f401f201f001ee059201e401e301df01dc04db01d901cf01c301c201c001be044a01bc01ba01b901b301ad01a500ff019a0197019401910190018e018c018a018800fb00f901820180017f017d00f200f000ed0289016b01680164058500e900e500e200df00dc00da028800d400d200cc00ca015700c600c40153014901470140044304d4043c00b604c900b30436034100ae0433043100a60287012b0128009c009a009800950090029e008e008b0084042e00820284007d007b007800760426006b027f006504a4049d0531005f052f0499005b0497052b05290494052605240300004e004c029b04820412041002ed003302760272002c05210029046a02da051502980469029700270296046704650463050e050c0021001e03f5045f0507001705000458026904fc0015001304fa04f6000e04f4000c04f203e4000204ea04e604e503e0000002ad03dd03db02ac02b902b7026503da044e02ae) (by decide +kernel) (by decide +kernel)) (z158Ok.routeTo (v:=(q93xRight.drop 192)) (code:=0x026203d604df0594025f025d025b02590257025502530251024f02490245024301170116024702350246022c022a021c0213011402100113020c0112020a04de020702050203020101ff0110010f01f501f301f101ef0593010e010d01e001dd04dc01da01d001c4010901c1010804da01bd01bb023c01b401ae01a60100019b01980195019200fd018f018d018b018900fc00fa00f5018100f4017e00f3017b00ee016d016c01690165058600ea00e600e300e000dd00db00d5015a00d300cd00cb00c900c700c5015400c30148014104d70582043d00b704ca00b4043700b100af04b904b700a700a3012c0129009d009b0099009600910328008f008c0085056e00830080007e007c007900770427006c055b0066041b049e0532006005300302005c052d0495052a0418052705250055004f004d003f003904130036040e0034047c0273002d0471002a0519051705160514051303fa00280511046804660464050f050d0022001f001b050905080018045903f003ef04fd0016001404fb04f7000f04f5000d04f303e5000304eb04e703e203e100010473047203dc02bb02ba02b8026603de04e302af) (by decide +kernel) (by decide +kernel))
def z169 : Cubes := (q107xInput.drop 431)
theorem z169Ok : Cover pMidSeven .small 81 z169 :=
  (q107xDone.slice (offset:=431) (m:=81) (by decide +kernel)).apply (z158Ok.routeTo (v:=(q107xLeft.drop 431)) (code:=0x05890587058304d804d500bc04cf04cd04cb04c500b204c004bc00aa00a400a104b205770575057305710088056f056a05670565056404a8006e055500670554055104a6054804a304a2049a052e049204900050004a02fe00470043048d0041004002f5003d003b047d047b047a040c0031002f040402c502c3002b046e051c02d80510050a0460001a045c04fe04f9045604ec045404e804e402b602a902b00263) (by decide +kernel) (by decide +kernel)) (z158Ok.routeTo (v:=(q107xRight.drop 431)) (code:=0x058a0588014c04d904d600bd04d004ce04cc04c6034204c104bd00ab00a500a2057a057805760574057200890570056b04250566028104a9006f055604a7027e0552027c027b027a0279049b041a049304910051004b004900480044048e004202f9029c003e003c02ee040d027502740478003002e302e202c40470046f051d05120462026b026a045e045d04ff001102d104ed026804e903df02c802aa02b104e1) (by decide +kernel) (by decide +kernel))
def z170 : Cubes := (q108xInput.drop 0)
theorem z170Ok : Cover pMidSeven .small 8 z170 :=
  (q108xDone.slice (offset:=0) (m:=8) (by decide +kernel)).apply (z158Ok.routeTo (v:=(q108xLeft.drop 0)) (code:=0x03d703ca01ec04dd019f03a400f1058b) (by decide +kernel) (by decide +kernel)) (z158Ok.routeTo (v:=(q108xRight.drop 0)) (code:=0x028f01ed03c901de01a0017c03a3058c) (by decide +kernel) (by decide +kernel))
def z171 : Cubes := (q119xInput.drop 18)
theorem z171Ok : Cover pMidSeven .small 143 z171 :=
  (q119xDone.slice (offset:=18) (m:=143) (by decide +kernel)).apply (z158Ok.routeTo (v:=(q119xLeft.drop 18)) (code:=0x02a5028d028c03d40219020e03cc01f603c801e501db03b203ae01cb01bf010701a70591018403a1058f058d039b00ec039700eb038f015d00d900c803860385014f00c2036d013d013b00c100c00365035b0356013200be0352035000bb00ba0130034700b900b8057c00b000ad00a900a800a0033b009f03350333032503210086056d011c031903180074056800720071030f007004240423030c055f055e006d05590557006a00690068054f054e054c054a05490546041e0543054100630062053e053c053a05380536053400590056005300460045003a003800370035003202e9002e0403040202c202c103fc051f051a0024001d001c001905040502050103f100120010000904f00007000502cf02ce02bc02c902c702a804e2) (by decide +kernel) (by decide +kernel)) (z158Ok.routeTo (v:=(q119xRight.drop 18)) (code:=0x04e0011901180225021a03d303cd03cb01eb03bf03b302a303af03ad044b03a801a802a103a503a20590058e039c039a016a03930390038e038d0389038702a003810370036e036c0444036a03690366035c03570355035403530351034f034a0349034803460345012e03400434057b043004b3029f033601250285042f0322031f031e031b042c029d03160569031203110310030e0563056205610560030b055c055a05580307030604200550041f054d054b027d0547054505440542041d0540053f053d053b053905370535030105280523041602fd048304140411040f040a02ea0408029a02e1040003ff02990520051b026c02d6050b02d405050503045b045a03ec04f804f1029504ef04ee0294029302cd0292029103d90290) (by decide +kernel) (by decide +kernel))
def z172 : Cubes := (q129xInput.drop 103)
theorem z172Ok : Cover pMidSeven .small 269 z172 :=
  (q129xDone.slice (offset:=103) (m:=269) (by decide +kernel)).apply (z158Ok.routeTo (v:=(q129xLeft.drop 103)) (code:=0x0260023f023e023d011501cc01b801b701b601b501b2010601b101b001af010501ac01ab01aa01a901a401040103010201a301a201a10101019e019d019c019900fe019603a701930187018600f800f703a60185018300f603a0039f017a01790178017700ef01760175039e0174039d0173017201710170016f016e0399039803960395039404490167016603920391016300e800e701620161016000e4015f015e00e100de00d800d700d6015c015b015900d1038c038b038a015800d000cf00ce0388015000bf05790286012a033a0339033803370127009e012603340332033103300124032f012301220121032e032d0097009401200093011f0092032c032b032a0329008d0327011e008a032603240323008703200081031d031c0283011d007f011b011a007a028204b1056c04b0042d031a042b042a042904280317007504af007303150314031304ae030d04ad028004ac055d04ab042204aa0421030a030903080305055303040064006104a5041c04a1053304a0049f0278049c0303005e005d04980419005a00580496052c0057041702ff0054005202fc02fb0270026f03fb046d051e046c046b02db051802d9026e00260025026d02d7002303f90020046103f803f703f602d503f403f3050603f203ee03ed02d3045702d2000b000a03eb03ea045503e903e803e703e600080006000403e302d0045302c00267045202bf02be02bd02b502b402c602a702b302b202a60264) (by decide +kernel) (by decide +kernel)) (z158Ok.routeTo (v:=(q129xRight.drop 103)) (code:=0x0261024d024c024b024a023b0239023802370236023302320230022f022e022d0228022703d5022602240223022202210220021f021e021d0218021702160215021402a403d203d103d001fd01fc01fb03cf03ce01f901f803c703c601ea03c501e903c401e801e701e603c303c203c103c003be03bd03bc01e201e103bb03ba03b903b803b703b603b503b4044d03b101d801d701d601d501d403b001d301d201d101ce01cd03ac010c010b01ca01c901c801c703ab03aa044c03a901c6010a01c502a20156015505840152015103840383038204480380014e014d037f037e037d037c037b0447037a014b014a037903780146014501440143037701420376037503740373013f03720371013e0446036f0445013c036b013a03680367044201390138013701360135013404410440043f043e03640363036203610360035f035e035d0133035a0359035804d3034e04d2034d0581043b04d10580057f057e034c034b0131043a03440343012f00b504c804c704c4057d0439043804c304c2033f033e033d043504bf04be00ac04bb04ba04b80432033c04b6012d04b504b4027702fa048f048c048b02f8048a0489052202f702f602f402f302f2048802f1048702f002ef048604850415048404810480047f047e040b0479040902ec02eb02e802e704770476040702e604750406040502e502e4047402e002df040102de027102dd02dc03fe03fd04510450044f02cc02cb02ca02ab03d8) (by decide +kernel) (by decide +kernel))
def z173 : Cubes := z159.append 166 z160
theorem z173Ok : Cover pMidSeven .small 422 z173 :=
  z159Ok.append z160Ok
def z174 : Cubes := z161.append 37 z162
theorem z174Ok : Cover pMidSeven .small 186 z174 :=
  z161Ok.append z162Ok
def z175 : Cubes := z163.append 145 z164
theorem z175Ok : Cover pMidSeven .small 200 z175 :=
  z163Ok.append z164Ok
def z176 : Cubes := z165.append 42 z166
theorem z176Ok : Cover pMidSeven .small 52 z176 :=
  z165Ok.append z166Ok
def z177 : Cubes := z167.append 23 z168
theorem z177Ok : Cover pMidSeven .small 237 z177 :=
  z167Ok.append z168Ok
def z178 : Cubes := z169.append 81 z170
theorem z178Ok : Cover pMidSeven .small 89 z178 :=
  z169Ok.append z170Ok
def z179 : Cubes := z171.append 143 z172
theorem z179Ok : Cover pMidSeven .small 412 z179 :=
  z171Ok.append z172Ok
def z180 : Cubes := z173.append 422 z174
theorem z180Ok : Cover pMidSeven .small 608 z180 :=
  z173Ok.append z174Ok
def z181 : Cubes := z175.append 200 z176
theorem z181Ok : Cover pMidSeven .small 252 z181 :=
  z175Ok.append z176Ok
def z182 : Cubes := z177.append 237 z178
theorem z182Ok : Cover pMidSeven .small 326 z182 :=
  z177Ok.append z178Ok
def z183 : Cubes := z180.append 608 z181
theorem z183Ok : Cover pMidSeven .small 860 z183 :=
  z180Ok.append z181Ok
def z184 : Cubes := z182.append 326 z179
theorem z184Ok : Cover pMidSeven .small 738 z184 :=
  z182Ok.append z179Ok
def z185 : Cubes := z183.append 860 z184
theorem z185Ok : Cover pMidSeven .small 1598 z185 :=
  z183Ok.append z184Ok
def z186 : Cubes := (q7xInput.drop 37)
theorem z186Ok : Cover pMidSeven .small 219 z186 :=
  (q7xDone.slice (a:=37) (m:=219) (by decide +kernel)).cover
def z187 : Cubes := q8xInput
theorem z187Ok : Cover pMidSeven .small 256 z187 :=
  q8xDone.cover
def z188 : Cubes := (q9xInput.drop 0)
theorem z188Ok : Cover pMidSeven .small 60 z188 :=
  (q9xDone.slice (a:=0) (m:=60) (by decide +kernel)).cover
def z189 : Cubes := (q44xInput.drop 145)
theorem z189Ok : Cover pMidSeven .small 111 z189 :=
  (q44xDone.slice (a:=145) (m:=111) (by decide +kernel)).cover
def z190 : Cubes := (q45xInput.drop 0)
theorem z190Ok : Cover pMidSeven .small 182 z190 :=
  (q45xDone.slice (a:=0) (m:=182) (by decide +kernel)).cover
def z191 : Cubes := (q60xInput.drop 182)
theorem z191Ok : Cover pMidSeven .small 74 z191 :=
  (q60xDone.slice (a:=182) (m:=74) (by decide +kernel)).cover
def z192 : Cubes := (q61xInput.drop 0)
theorem z192Ok : Cover pMidSeven .small 24 z192 :=
  (q61xDone.slice (a:=0) (m:=24) (by decide +kernel)).cover
def z193 : Cubes := (q76xInput.drop 181)
theorem z193Ok : Cover pMidSeven .small 32 z193 :=
  (q76xDone.slice (a:=181) (m:=32) (by decide +kernel)).cover
def z194 : Cubes := (q80xInput.drop 24)
theorem z194Ok : Cover pMidSeven .small 6 z194 :=
  (q80xDone.slice (a:=24) (m:=6) (by decide +kernel)).cover
def z195 : Cubes := (q82xInput.drop 175)
theorem z195Ok : Cover pMidSeven .small 26 z195 :=
  (q82xDone.slice (a:=175) (m:=26) (by decide +kernel)).cover
def z196 : Cubes := (q84xInput.drop 2)
theorem z196Ok : Cover pMidSeven .small 3 z196 :=
  (q84xDone.slice (a:=2) (m:=3) (by decide +kernel)).cover
def z197 : Cubes := (q93xInput.drop 406)
theorem z197Ok : Cover pMidSeven .small 106 z197 :=
  (q93xDone.slice (offset:=406) (m:=106) (by decide +kernel)).apply (z185Ok.routeTo (v:=(q93xLeft.drop 406)) (code:=0x00930091008f008d008a00860486033f007c00790312030e05a605a4059c0598006f006b006804e405920590058e04e004de033b04d9030c04d7047704d404ce04cc047504ca058205800474006303ba0060057b0339005c0579057804c9005705750472005400520050004e004c004a0046003c046e04c6003a0038003600330031046204be002d045e036c030503a2056505610029033203030458055904570456001b055505530019030004b104af05510011045202fb054a05480009000700030382044d053a035a0357035603550360035c) (by decide +kernel) (by decide +kernel)) (z185Ok.routeTo (v:=(q93xRight.drop 406)) (code:=0x009400920090008e008b0087048705ba007d007a0078030f05a705a5059d05990070006c006904e505930591058f047d04df047904da058704d8047804d504cf0584047604cb05830581057e006400620061057c0473005d057a03b7005b005805760573005500530051004f004d004b0047003d046f046d003b003900370034003204630460002e04bd036d056d056705660562002a039b0027055d055a05580557001c05560554001a001504b204b00552001204ae000f054b0549000a000800040002053c053b03790535053403620361035d) (by decide +kernel) (by decide +kernel))
def z198 : Cubes := (q94xInput.drop 0)
theorem z198Ok : Cover pMidSeven .small 147 z198 :=
  (q94xDone.slice (offset:=0) (m:=147) (by decide +kernel)).apply (z185Ok.routeTo (v:=(q94xLeft.drop 0)) (code:=0x0371036f02ea02e702e602e501bf01bd01bb02e002dc02d602d402c302c102bf02bd02bb02b802ab02a9029d0289028701ae02850282027f01a9027a01a701a501a201a1019f034b019b0272026f026c034a0198019602690267026602640190018e018a0187025b02570255018601840181017d01760171016f024e016c016a01680160015d015b015701530150023f0214020a0141013f013d013c01fa01380135032203210320012f012e012c012a0128012601240122011f011b01180116011401120110010c010a0109010403460101034500fc00f900ee00ec01da00e9031e00e300df00dd00db00d900d7051b060300d4031d01d305fc05f800d000cd00c800c500c300c000bb00b0034300ae00a70340048c04f800a004f705d9031901cd00980096) (by decide +kernel) (by decide +kernel)) (z185Ok.routeTo (v:=(q94xRight.drop 0)) (code:=0x0372037001c302e801c201c101c001be01bc01ba02dd02d701b902c402c202c002be02bc02b901b602aa029e028a028801af01ad0283028001aa027b01a801a601a3027901a0019e019c02730270026d026b01990197026a0268019502650191018f018b0260025c02580256025401850182017e017701720170024f016d016b01690161015e015c01580154015104360420041a01420140024b0166040e015a015901f101f001eb01560155012d012b01290127012501230120011c01190117011501130111010d010b014f0105051f0102010000fd00fa00ef00ed03fd00ea00e500e400e000de00dc00da00d8051c060400d501d403f605fd05f900d100ce00c900c600c400c100bc00b1051100af00a800a300a204f900a1048a048905d804f600990097) (by decide +kernel) (by decide +kernel))
def z199 : Cubes := (q108xInput.drop 8)
theorem z199Ok : Cover pMidSeven .small 141 z199 :=
  (q108xDone.slice (offset:=8) (m:=141) (by decide +kernel)).apply (z185Ok.routeTo (v:=(q108xLeft.drop 8)) (code:=0x01ca0448052e04450324029c043f043e043d0292043a04390438016504350433022d052c0430021a014802190217041f041e0208020502040144014301fe013e040d040c0130049d040800f800f600f500f003fc03fb051900d200cb00ca00b900b600b205db03e303e200ad00ab03dd00a600a500a4009d009b05d703d205d004f303d103cf008805bd05bb00850084007f04ef05ac007403c20597048004e205950065058804d604d2058604cd057f03bb03b404c804c7004800440041003f04c5056e030703ac036e056b056a045a04b7056405630459002b0398055e00220396055b039404b40391038d0013038b038904ad054d04ac000c0546054504aa05420381000103690540053e037e02f8037c03660537053602f3) (by decide +kernel) (by decide +kernel)) (z185Ok.routeTo (v:=(q108xRight.drop 8)) (code:=0x02f00530052f0446034c0323029702960293043c024a024902460437023e023b0431022b022a042a04250424052902130212041704160638014501ff0413052101f901f5040a01e801e60405040003ff03fe01d901d8060203f203f003ed00ba03e703e501d101d0031a03e1050b04fd03db04fc048f009e009c0318009a0317031601cc0315008905be05bc03cd03cb03c9031300770311007304ea048104e304e103be0589030b04d304d00585030a03bc03b50574057100490045004200400309056f030804c403a504b8045b0569056803a10304039e039c0399055f002303970302002004b5039202ff00140010055002fc0384054c000d054704ab054404a9045002fa00000380053f037f032e02f70367053803740449) (by decide +kernel) (by decide +kernel))
def z200 : Cubes := (q119xInput.drop 161)
theorem z200Ok : Cover pMidSeven .small 148 z200 :=
  (q119xDone.slice (offset:=161) (m:=148) (by decide +kernel)).apply (z185Ok.routeTo (v:=(q119xLeft.drop 161)) (code:=0x0327032604a1044702ef0325063b0639052d01460636063406320630062e062c062a0520062806260624062201e706200409061d061c061a061806160614061200e10610060f060d060b060906070605060003f705fe05fb049905f703f305f403f105f105ef05ed03ef03ee05e900c703ec05e603ea05e405e205e005de00bf00b805dc03d9009f05d505d305d1048805cd05cb05c905c705c5009503ce008c05c105bf05b80082048505b4008005b2007e03c605af05ad05aa0076007503c305a8048205a205a0059e0072059a05960594058c058b047c047a057d005903b203b100560572004303af00350030036b036a03a404b903a00026002500240021001f0453038c054f054e0386000e000b0005044e02f9036802f60375053304a2035f035e05320531) (by decide +kernel) (by decide +kernel)) (z185Ok.routeTo (v:=(q119xRight.drop 161)) (code:=0x01c801c701c601c501c402ee063c063a034902000637063506330631062f062d062b03480629062706250623031f0621061f061e0347061b061906170615061300e2061103f9060e060c060a060806060601031c05ff049a05fa049805f605f505f305f205f005ee05ec05eb05ea05e8031b05e703eb05e505e305e105df05dd03e90344034103d505d605d405d205cf05ce05cc05ca05c805c603d005c405c305c205c005b905b705b605b505b3048305b1031405b005ae05ab03c503c405a9031005a3033e05a1059f059b033d047f030d058d03bf058a033c033a05770338033703b0033605700470046c0466045d04bb056c033403330560039a04b6055c0393038f033103300388032f0385054300060541053d05390376032c032b032a044a037303290328) (by decide +kernel) (by decide +kernel))
def z201 : Cubes := (q129xInput.drop 372)
theorem z201Ok : Cover pMidSeven .small 140 z201 :=
  (q129xDone.slice (offset:=372) (m:=140) (by decide +kernel)).apply (z185Ok.routeTo (v:=(q129xLeft.drop 372)) (code:=0x01dd040600ff00fe00fb00f70404040304020401051e00f400f300f200f100eb01dc01db00e800e701d700e601d603fa01d5049c049b051d03f8051a00d600d3051803f5051703f401d2051600cf00cc0515051400c200be00bd03e800b7051300b500b4051200b303e603d304f504f401cb03cc008303ca008104f204f1048404f003c803c7007b04ee04ed04ec03c104eb04e904e8007104e704e6006e006d006a047e03c004dd04dc04db0067047b006604d103bd03b9005f005e03b8005a03b603b3047103ae003e045c002c03a3039f039d00280395001e0455001d04b3039000180454001700160301038e038a02fe02fd038704510383044f037d04a5044c044b04a4036504a3035803640363035402f202f10352) (by decide +kernel) (by decide +kernel)) (z185Ok.routeTo (v:=(q129xRight.drop 372)) (code:=0x042d042c014a042b021b01490429042804270426052a042301470422021802160215042102110210020f020e020d020c020b04a0049f05280527041d041c041b049e041905260525020904180207020605240523020302020201041504140522041201fd04110410040f03e40510049701cf034201ce050f00ac0496050e050d050c03e0050a05da0509049503df03de050805070506050505040503049400aa050204930501050004ff049204fe049100a903dc049003da04fb03d8048e04fa048d03d703d6048b03d4046b046a04690335046803ad046704c303ab04c2046503aa04c103a903a8002f03a7046404c003a60306046104bf045f04bc04ba04a8037b032d04a704a6037a035b03780377035902f502f40353) (by decide +kernel) (by decide +kernel))
def z202 : Cubes := (q130xInput.drop 0)
theorem z202Ok : Cover pMidSeven .small 117 z202 :=
  (q130xDone.slice (offset:=0) (m:=117) (by decide +kernel)).apply (z185Ok.routeTo (v:=(q130xLeft.drop 0)) (code:=0x01c9063d044402ed02ec02e902e202e102d5028b01b201b1028601b002840281027e01ac027d027c01ab01a40278019d02770276019a027502740271026e01940193019202630262018d0261018c01890188025f025e025d025a025901830180017f017c017b017a025301790252025101780250017501740173016e024d024c01670248024701640245016301620244015f0152013b013a01fc01fb01f801f701f6013901f40137013601f30134013301f2040b01ef01ee01ed01ec01ea0132013101e90121011e011d011a01e501e4010f010e01e301e201e1010801e0010701df010601de01030407) (by decide +kernel) (by decide +kernel)) (z185Ok.routeTo (v:=(q130xRight.drop 0)) (code:=0x03510350034f034e034d02eb02e402e302df02de02db02da02d902d802d302d202d102d002cf02ce02cd02cc02cb02ca0443044202c902c802c702c602c501b802ba01b702b702b602b502b402b302b202b102b002af02ae02ad02ac02a802a702a601b502a501b402a402a30441044002a202a102a001b3029f029b029a02990298029502940291043b0290028f028e028d028c02430242024102400434023d023c023a02390238023704320236014e023502340233023202310230022f022e014d022c022902280227022602250224022302220221042f0220014c021f021e042e014b021d021c052b) (by decide +kernel) (by decide +kernel))
def z203 : Cubes := z186.append 219 z187
theorem z203Ok : Cover pMidSeven .small 475 z203 :=
  z186Ok.append z187Ok
def z204 : Cubes := z188.append 60 z189
theorem z204Ok : Cover pMidSeven .small 171 z204 :=
  z188Ok.append z189Ok
def z205 : Cubes := z190.append 182 z191
theorem z205Ok : Cover pMidSeven .small 256 z205 :=
  z190Ok.append z191Ok
def z206 : Cubes := z192.append 24 z193
theorem z206Ok : Cover pMidSeven .small 56 z206 :=
  z192Ok.append z193Ok
def z207 : Cubes := z194.append 6 z195
theorem z207Ok : Cover pMidSeven .small 32 z207 :=
  z194Ok.append z195Ok
def z208 : Cubes := z196.append 3 z197
theorem z208Ok : Cover pMidSeven .small 109 z208 :=
  z196Ok.append z197Ok
def z209 : Cubes := z198.append 147 z199
theorem z209Ok : Cover pMidSeven .small 288 z209 :=
  z198Ok.append z199Ok
def z210 : Cubes := z200.append 148 z201
theorem z210Ok : Cover pMidSeven .small 288 z210 :=
  z200Ok.append z201Ok
def z211 : Cubes := z203.append 475 z204
theorem z211Ok : Cover pMidSeven .small 646 z211 :=
  z203Ok.append z204Ok
def z212 : Cubes := z205.append 256 z206
theorem z212Ok : Cover pMidSeven .small 312 z212 :=
  z205Ok.append z206Ok
def z213 : Cubes := z207.append 32 z208
theorem z213Ok : Cover pMidSeven .small 141 z213 :=
  z207Ok.append z208Ok
def z214 : Cubes := z209.append 288 z210
theorem z214Ok : Cover pMidSeven .small 576 z214 :=
  z209Ok.append z210Ok
def z215 : Cubes := z211.append 646 z212
theorem z215Ok : Cover pMidSeven .small 958 z215 :=
  z211Ok.append z212Ok
def z216 : Cubes := z213.append 141 z214
theorem z216Ok : Cover pMidSeven .small 717 z216 :=
  z213Ok.append z214Ok
def z217 : Cubes := z215.append 958 z216
theorem z217Ok : Cover pMidSeven .small 1675 z217 :=
  z215Ok.append z216Ok
def z218 : Cubes := z217.append 1675 z202
theorem z218Ok : Cover pMidSeven .small 1792 z218 :=
  z217Ok.append z202Ok
def z219 : Cubes := (q9xInput.drop 60)
theorem z219Ok : Cover pMidSeven .small 196 z219 :=
  (q9xDone.slice (a:=60) (m:=196) (by decide +kernel)).cover
def z220 : Cubes := q10xInput
theorem z220Ok : Cover pMidSeven .small 256 z220 :=
  q10xDone.cover
def z221 : Cubes := q11xInput
theorem z221Ok : Cover pMidSeven .small 256 z221 :=
  q11xDone.cover
def z222 : Cubes := q12xInput
theorem z222Ok : Cover pMidSeven .small 256 z222 :=
  q12xDone.cover
def z223 : Cubes := (q13xInput.drop 0)
theorem z223Ok : Cover pMidSeven .small 49 z223 :=
  (q13xDone.slice (a:=0) (m:=49) (by decide +kernel)).cover
def z224 : Cubes := (q45xInput.drop 182)
theorem z224Ok : Cover pMidSeven .small 74 z224 :=
  (q45xDone.slice (a:=182) (m:=74) (by decide +kernel)).cover
def z225 : Cubes := (q46xInput.drop 0)
theorem z225Ok : Cover pMidSeven .small 162 z225 :=
  (q46xDone.slice (a:=0) (m:=162) (by decide +kernel)).cover
def z226 : Cubes := (q61xInput.drop 24)
theorem z226Ok : Cover pMidSeven .small 166 z226 :=
  (q61xDone.slice (a:=24) (m:=166) (by decide +kernel)).cover
def z227 : Cubes := (q76xInput.drop 213)
theorem z227Ok : Cover pMidSeven .small 38 z227 :=
  (q76xDone.slice (a:=213) (m:=38) (by decide +kernel)).cover
def z228 : Cubes := (q80xInput.drop 30)
theorem z228Ok : Cover pMidSeven .small 13 z228 :=
  (q80xDone.slice (a:=30) (m:=13) (by decide +kernel)).cover
def z229 : Cubes := (q82xInput.drop 201)
theorem z229Ok : Cover pMidSeven .small 23 z229 :=
  (q82xDone.slice (a:=201) (m:=23) (by decide +kernel)).cover
def z230 : Cubes := (q84xInput.drop 5)
theorem z230Ok : Cover pMidSeven .small 3 z230 :=
  (q84xDone.slice (a:=5) (m:=3) (by decide +kernel)).cover
def z231 : Cubes := (q94xInput.drop 147)
theorem z231Ok : Cover pMidSeven .small 251 z231 :=
  (q94xDone.slice (offset:=147) (m:=251) (by decide +kernel)).apply (z218Ok.routeTo (v:=(q94xLeft.drop 147)) (code:=0x056906ff021605f906fc039a03300394020d020b020902050203020101ff01fd01fb01f901f601f201f001ec01ea031001e204da02e001d901d801d201cf01cd01cb01c902c401c701c501c101bf01bb01ba01b701b501b301b101b001ac01aa01a801a606f804d4019e019c019a019302a20191018f018801850182017e039306f7028f027d017a04cf04cc026a0263056504c604c40392025204c206ea04bd016902500162016003b70391015a01590157015501530151014f014d014b01490146013f04b104af013b0135013306dc06da04aa06d204a8012f04a4012a012604a1011f011d011901160114022f038e022c06c0049a010d049901090106054d00f5038b0387038200ec00ea00e800e200e100dd00db00d900d700d500d303810698047a047900c700c500c3047700b600b0067b00ad00ab0380037f00a9037d037a066a066905d2066300950093008c008400820659007f0656007b053004530375037403720370044c044b065100650063036d036b03b20431005a0053041f041e062a0590004d004b004a00480046004400420363003d0417041603620361003003600028035e035d035c0022001f001c03da03ac035903580622062103a90351061e03f60616000a04ec034a04e303d20347034503d003ce03c003cd056f03cb03c9056e03be056c03420340033e03df03de033c) (by decide +kernel) (by decide +kernel)) (z218Ok.routeTo (v:=(q94xRight.drop 147)) (code:=0x056a03bd03bb0213021203ba0331020f020e020c020a020602040202020001fe01fc01fa01f701f301f101ed01eb031101e306fa02e101e901e801e401d001ce01cc01ca02c501c801c601c201c002b402af01b801b601b401b202a901ad01ab01a901a706f901a0019f019d019b019402a301920190018901860183017f056604d20290027e017b04d004cd04cb04c904c804c7016e025404c306f004be016b016a025101630161024d0248015b0242023e0156015401520150014e014c014a0147014004b204b0013c0136013406dd06db06d406d304a90130012c012b012701210120011e011a0117011504a0022e06c206c1010f010e010b010a0107054e00f6049106b2069e00ed00eb00e900e3048400de00dc00da00d800d600d4047f069900cb00ca00c800c600c400be00b700b100af00ae00ac067a0679046e067400a005d4046105d3009700960094008d00850083008100800657007c0531007303760467044e052b008b008a04440066006405a50440051c0518005b00540051062c062b0050004e007a00790049004700450043003f003e003c003b003a00390031002f002906260411002600230020001d03db035b05850500058304ff0357001600120011000d000b04ed0000034903d90348034603d103cf060503d3057003cc03ca03e20602056d03430341033f056b04de033d) (by decide +kernel) (by decide +kernel))
def z232 : Cubes := (q108xInput.drop 149)
theorem z232Ok : Cover pMidSeven .small 328 z232 :=
  (q108xDone.slice (offset:=149) (m:=328) (by decide +kernel)).apply (z218Ok.routeTo (v:=(q108xLeft.drop 149)) (code:=0x05fd039c05fb06fd0397032a02eb02ea01a104d3017c04ce04ca06f606f406f2016f06f106ee06ec04c104bf04bb04ba06e806e60166016506e306e204b704b602380142013e06de013804ad04ac06d706d606d504a704a604a506cf012906cc012406ca06c804a306c5012304a20230049e06bf06bd05f7011306ba049c06b70111011001030497010106b506b406b3021e05f306b105f006af048e06ac048d06a900f300f200f106a705ee06a6048c06a506a406a206a105eb05e9069f05e705e50488048600ee00e600e5048304820481069b00d100d000ce00cd047d047b06960694047800c10690068e068c047600bd00bc068a068900bb0473047200b900b80683068105e10680067e067d00b500b300b200aa0677067506730672046c05de00a400a304690468009d009b0099067005dd046605da05d8066e04650464066b0666066505ce0098045e05cc066205c905c80092045c0090045a008e05c505c305c105bf065e00890087065a007d0078007603770072044f052d05b905b805b705b605b405b2044a007006520448044705af05ad006f04450650064f006e064d064c05a8064a0648006b006a064605a205a0059f059e051e043f043d0645059c059a043c0599043b0641063f063d0061063b0437051a0434063906380432063606340633005d05920430042e0516051505140630005900580421041c05110510058e062800400035003404120032058a002b002a050b040f00270509040c0024001b03dc062406230403050104000620035603550581058004fc001904fa057f00170014061d03f903f7061a000f000e0617061503f303f106130008057b03ed057704ea0004000303d8034c057504e7057403e703d4060b03a0060a0608060704df03c103e403c703c603c40600) (by decide +kernel) (by decide +kernel)) (z218Ok.routeTo (v:=(q108xRight.drop 149)) (code:=0x05fe039d05fc06fe0398032b04d904d804d5029304d1026e0268025606f506f304c5016c06ef06ed06eb04c004bc024f06e906e704b906e506e404b8015f06e104b404b306e006df04ae023606d906d804ab0390012d023206d106d006ce06cd012506cb06c906c706c606c406c3038f049f049d06be05f806bc06bb06b906b80112049b049806b601020490038a0389038805f405f205f106b006ae06ad06ab06aa00f406a80386021c05ef03850384048b038306a3048a05ec05ea06a005e805e60489048700ef00e7048500e000df069d069c00d2048000cf069a047e047c06970695069306920691068f068d05e404750474068b05e306880687068600ba06850684068205e205e0067f05df067c04710470037e06780676046d037c00a8037b00a5046b046a009f009e009c009a0671066f05dc05db05d905d7066d066c053f037805d005cf045f066405cd05cb05ca0661045d05c7045b0660008f05c605c405c205c0065f04590088065b04580456053203b403730655037105ba06540653052a05b505b305b10071036f0449036e05b005ae04460527044305ac05ab05aa05a9064b05a70649006c05a60520036a05a1051f036903680367043e059d0644059b064306420598051d0640063e043a063c0597051b0435059504330594063706350593063203660365042f042c0631042b042a042404230591041d041a0629058f0419004100360413050e0033035f002c050c06270410040e050a040d0025040a05060625050305020402040103ff03a803a70582035304fd04fb03fd061f0018001504f6061c03f8061b001006190618035003f404f404f30009034f03ee04eb060e000503ec03ea034d060d04e8034b03e8057303a203a10571060904e00606034403e503c803e103c50601) (by decide +kernel) (by decide +kernel))
def z233 : Cubes := (q119xInput.drop 309)
theorem z233Ok : Cover pMidSeven .small 72 z233 :=
  (q119xDone.slice (offset:=309) (m:=72) (by decide +kernel)).apply (z218Ok.routeTo (v:=(q119xLeft.drop 309)) (code:=0x05680567039b039903c303c20396039505f505d605d5066805d1053b05be065c065805250524006d00690068006705a405a30060005f005e05960436042d0428042605130425062f00560420062d004f050f00380037002e002d04040505050404fe03fe04f804f703fa000c061403f2061204f2034e000703ef0610060f04ef0006000204e904e603d6060c06040603) (by decide +kernel) (by decide +kernel)) (z218Ok.routeTo (v:=(q119xRight.drop 309)) (code:=0x0215021405fa06fb04dd04dc0210032900f7046303790460066703b603b5065d05bd052603b3064e0442064704410521036c0439063a043803b103b00517042904270364051203af062e03ae03ad041b058c04150414050d058b035a058403ab03aa035404f903fc03fb03f5057d057c03a603a5061103f004f1057a057904f004ee03eb03a403a304e504e4039f039e) (by decide +kernel) (by decide +kernel))
def z234 : Cubes := (q130xInput.drop 117)
theorem z234Ok : Cover pMidSeven .small 245 z234 :=
  (q130xDone.slice (offset:=117) (m:=245) (by decide +kernel)).apply (z218Ok.routeTo (v:=(q130xLeft.drop 117)) (code:=0x03dd02080207032801f801f501f40327032601ef01ee032501e701e6032401e502ce01dc01db01da02cd01d701d602cc02cb01d501d402ca01d302c902c802c702c601d102c302c202c102c002bf02be02bd02bc02bb01c401c302ba02b902b802b702b601be01bd01bc02b502b304d702b202b102b004d601b902ae02ad02ac02ab02aa01af01ae02a801a501a401a301a2019902a702a602a5019801970196019502a4018e018d02a102a0018c029f018b029e018a029d029c029b029a018702990184029801810180025902580257017101700255016d0253016801670164024e04b5024c024b024a02490247024602450244015e015d015c0243024102400158023f023d023c0148023b023a02390145014401430141013d013a0139013702370235013202340131012e023301280122011c011b02310118022d0560055f055e055d022b022a010c0229010801050104038c048f054a0549021d021b05ed054805470546021a0219021800f000e4021700cc00c900c200c000bf054505440543054200b4046f0541054000a700a600a200a10462053e053d053c00910086053a007e0539044d052c052905280523052200620519005c0422005700550052058d004c041800210589001e001a03520013057e04f50578057603e903d7000103d5057203bf03e305ff) (by decide +kernel) (by decide +kernel)) (z218Ok.routeTo (v:=(q130xRight.drop 117)) (code:=0x03bc033b033a03390338033703360335033403330332032f032e032d032c02110323032203210320031f031e031d031c031b031a03190318031703160315031403130312030f030e030d030c030b030a030903080307030603050304030303020301030002ff02fe02fd02fc02fb02fa02f902f802f702f602f502f402f302f202f102f002ef02ee04db02ed01e102ec01e002e902e802e702e602e502e401df02e302e202df02de02dd02dc02db02da02d902d801de02d702d602d502d402d302d202d102d001dd02cf0297029603b9017d0295029402920291028e028d028c028b03b8028a0289028802870286028502840283028202810280027f027c027b027a0279027802770276027502740273027202710270026f026d0179026c0178026b0269026702660265017702640262026101760260025f0175025e0564056305620561025d025c025b025a017401730172038d0496055c055b0228022705f6055a0559055802260225022402230100022200ff00fe00fd00fc00fb055705560555055400fa0495055305520221022000f9021f049405510550054f00f80493054c0492054b04570538053705360535053400770533045505bc0075007404540452045105bb052f0450052e040b050805880507040904080407040604050587058604e203e604e103e0) (by decide +kernel) (by decide +kernel))
def z235 : Cubes := z219.append 196 z220
theorem z235Ok : Cover pMidSeven .small 452 z235 :=
  z219Ok.append z220Ok
def z236 : Cubes := z221.append 256 z222
theorem z236Ok : Cover pMidSeven .small 512 z236 :=
  z221Ok.append z222Ok
def z237 : Cubes := z223.append 49 z224
theorem z237Ok : Cover pMidSeven .small 123 z237 :=
  z223Ok.append z224Ok
def z238 : Cubes := z225.append 162 z226
theorem z238Ok : Cover pMidSeven .small 328 z238 :=
  z225Ok.append z226Ok
def z239 : Cubes := z227.append 38 z228
theorem z239Ok : Cover pMidSeven .small 51 z239 :=
  z227Ok.append z228Ok
def z240 : Cubes := z229.append 23 z230
theorem z240Ok : Cover pMidSeven .small 26 z240 :=
  z229Ok.append z230Ok
def z241 : Cubes := z231.append 251 z232
theorem z241Ok : Cover pMidSeven .small 579 z241 :=
  z231Ok.append z232Ok
def z242 : Cubes := z233.append 72 z234
theorem z242Ok : Cover pMidSeven .small 317 z242 :=
  z233Ok.append z234Ok
def z243 : Cubes := z235.append 452 z236
theorem z243Ok : Cover pMidSeven .small 964 z243 :=
  z235Ok.append z236Ok
def z244 : Cubes := z237.append 123 z238
theorem z244Ok : Cover pMidSeven .small 451 z244 :=
  z237Ok.append z238Ok
def z245 : Cubes := z239.append 51 z240
theorem z245Ok : Cover pMidSeven .small 77 z245 :=
  z239Ok.append z240Ok
def z246 : Cubes := z241.append 579 z242
theorem z246Ok : Cover pMidSeven .small 896 z246 :=
  z241Ok.append z242Ok
def z247 : Cubes := z243.append 964 z244
theorem z247Ok : Cover pMidSeven .small 1415 z247 :=
  z243Ok.append z244Ok
def z248 : Cubes := z245.append 77 z246
theorem z248Ok : Cover pMidSeven .small 973 z248 :=
  z245Ok.append z246Ok
def z249 : Cubes := z247.append 1415 z248
theorem z249Ok : Cover pMidSeven .small 2388 z249 :=
  z247Ok.append z248Ok
def z250 : Cubes := (q13xInput.drop 49)
theorem z250Ok : Cover pMidSeven .small 207 z250 :=
  (q13xDone.slice (a:=49) (m:=207) (by decide +kernel)).cover
def z251 : Cubes := q14xInput
theorem z251Ok : Cover pMidSeven .small 256 z251 :=
  q14xDone.cover
def z252 : Cubes := q15xInput
theorem z252Ok : Cover pMidSeven .small 256 z252 :=
  q15xDone.cover
def z253 : Cubes := q16xInput
theorem z253Ok : Cover pMidSeven .small 256 z253 :=
  q16xDone.cover
def z254 : Cubes := (q17xInput.drop 0)
theorem z254Ok : Cover pMidSeven .small 25 z254 :=
  (q17xDone.slice (a:=0) (m:=25) (by decide +kernel)).cover
def z255 : Cubes := (q46xInput.drop 162)
theorem z255Ok : Cover pMidSeven .small 94 z255 :=
  (q46xDone.slice (a:=162) (m:=94) (by decide +kernel)).cover
def z256 : Cubes := q47xInput
theorem z256Ok : Cover pMidSeven .small 256 z256 :=
  q47xDone.cover
def z257 : Cubes := q48xInput
theorem z257Ok : Cover pMidSeven .small 256 z257 :=
  q48xDone.cover
def z258 : Cubes := q49xInput
theorem z258Ok : Cover pMidSeven .small 256 z258 :=
  q49xDone.cover
def z259 : Cubes := q50xInput
theorem z259Ok : Cover pMidSeven .small 256 z259 :=
  q50xDone.cover
def z260 : Cubes := q51xInput
theorem z260Ok : Cover pMidSeven .small 256 z260 :=
  q51xDone.cover
def z261 : Cubes := q52xInput
theorem z261Ok : Cover pMidSeven .small 256 z261 :=
  q52xDone.cover
def z262 : Cubes := (q53xInput.drop 0)
theorem z262Ok : Cover pMidSeven .small 115 z262 :=
  (q53xDone.slice (a:=0) (m:=115) (by decide +kernel)).cover
def z263 : Cubes := (q61xInput.drop 190)
theorem z263Ok : Cover pMidSeven .small 66 z263 :=
  (q61xDone.slice (a:=190) (m:=66) (by decide +kernel)).cover
def z264 : Cubes := (q62xInput.drop 0)
theorem z264Ok : Cover pMidSeven .small 250 z264 :=
  (q62xDone.slice (a:=0) (m:=250) (by decide +kernel)).cover
def z265 : Cubes := (q76xInput.drop 251)
theorem z265Ok : Cover pMidSeven .small 5 z265 :=
  (q76xDone.slice (a:=251) (m:=5) (by decide +kernel)).cover
def z266 : Cubes := (q77xInput.drop 0)
theorem z266Ok : Cover pMidSeven .small 52 z266 :=
  (q77xDone.slice (a:=0) (m:=52) (by decide +kernel)).cover
def z267 : Cubes := (q80xInput.drop 43)
theorem z267Ok : Cover pMidSeven .small 47 z267 :=
  (q80xDone.slice (a:=43) (m:=47) (by decide +kernel)).cover
def z268 : Cubes := (q82xInput.drop 224)
theorem z268Ok : Cover pMidSeven .small 22 z268 :=
  (q82xDone.slice (a:=224) (m:=22) (by decide +kernel)).cover
def z269 : Cubes := (q84xInput.drop 8)
theorem z269Ok : Cover pMidSeven .small 6 z269 :=
  (q84xDone.slice (a:=8) (m:=6) (by decide +kernel)).cover
def z270 : Cubes := (q85xInput.drop 0)
theorem z270Ok : Cover pMidSeven .small 4 z270 :=
  (q85xDone.slice (a:=0) (m:=4) (by decide +kernel)).cover
def z271 : Cubes := (q86xInput.drop 0)
theorem z271Ok : Cover pMidSeven .small 2 z271 :=
  (q86xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z272 : Cubes := (q87xInput.drop 0)
theorem z272Ok : Cover pMidSeven .small 1 z272 :=
  (q87xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z273 : Cubes := (q94xInput.drop 398)
theorem z273Ok : Cover pMidSeven .small 114 z273 :=
  (q94xDone.slice (offset:=398) (m:=114) (by decide +kernel)).apply (z249Ok.routeTo (v:=(q94xLeft.drop 398)) (code:=0x0758075707550753087e075207510750074e074c074a0749074807470745074307420740003e084908480617087a0846073e073c072f072d084408430724087905370037083a087500340874003005330532002c060708340710070f052f070b001b070606fe0594052d06fa086a000a06ed0527052606e906e8052506e7052408220820081f05e906e406e20867000105c805c6058d06da06d9051b06d706d50517051505b6081705c1086005dd05bf06d205b1050f050d050a058805060504050104ff04fb04f804f504f304f104ef04ee04ea04e804e605d305d204e304e105af05ad) (by decide +kernel) (by decide +kernel)) (z249Ok.routeTo (v:=(q94xRight.drop 398)) (code:=0x0765076407560754076307620065087d074f074d074b087c0881075f07460744087b0741005c084a003d003c003b0847073f073d0730072e0845003a07250723072200380876003600350838003100440608002d00430835071100220020070c001c001a06ff0015082d06fb086b000b06ee06ec082906ea05ea08260825082408230821086806e606e506e3081d000205c905c7052105e50520051c06d806d606d4051605c3081805c205df05de05c005bd05b20510050e050b0509050705050502050004fc04f904f604f404f204f005d704eb04e904e705d606cf04e404e205b005ae) (by decide +kernel) (by decide +kernel))
def z274 : Cubes := q95xInput
theorem z274Ok : Cover pMidSeven .small 512 z274 :=
  q95xDone.apply (z249Ok.routeTo (v:=q95xLeft) (code:=0x03220320031e031c031a0318031503120310030e030c030a0308030603040302030002fe02fc02fa02f802f602f402f202f002ed02eb02e902e702e502e302e102df02dd02db02d902d702d502d302d102cf02cd02cb02c904b104af02c702c502c302c102bf02bd02bb02b902b702b502b302b102af02ad02ab02a902a5049c048e02a202a0029e029b029902970295029305810580028f028d028b02890287028502830281027f027d027b02790277027502730271026f026d026b047102690267026502630261025f025c025a02580256025402520250024e024c024a057f057e0246024402420240023e023c023a0236023402320230022e022c022a02290227022502230221021f021d021b021502130211020f057c057b0578020702010577095101fc01f801f601f301ee01e801e6094d0576094b094901dc01da01d701d501d101cd05b901ca01c901c801c601c501c401c2057501c101c001bf01bd01bc01bb01ba01b801b601b401b201b0057401ad0573057201a901a701a501a301a1019f019d019b01990197019501920190018e018c018a01880186018401820180017e017c094309420940017a0571093f093e093d056f093b093909380937017509350933016f016b056e09300929092709250923091f056c091601640914015f015c06a10910056a041f090c090b015701540152014f014e014c014a01480909090709050146014401420904013f0902013a013805690568090008fe08fc08fa08f908f708f30132013008f108f0012c012a01280126012401220120011e0118040a011501130566056508ec08ea011108e9080708e8010e056408e70803080103fd07ff08e507fd07fb07f908e3067b067a08e2010905a708e008de056308dc08da08d808d608d408d2056208d005600103010000fe00fc00fa00f800f600f400f100ec00ea055f00e700e500e308ce066e08cc08ca00de00dc00da00d800d407f507f308c600cf07f208c4066900cb00c807ef055d07ed08c008be08bd07e907e707e600c407e407e207e0065c00be00bc08ba00b900b708b8065b08b700b300b1055c055b00ac00a9055a055907dd08b408b307db07d907d707d508b008ae08ad065000a300a108ac08ab07d307d2009c009a00980557009307d007ce08a807cb08a707c807c607c4055507bf07bd07bb07b908a307b708a10552089e07b407b30648008e07b1089c0647055007af054e008b054d064007ad07ab07a9089a07a707a5089900810078079f079d079b079908950796007507940893079207900892078e0073006c0548088e078a07880786088c0784088b054507820780077c077a077807760854085207730771076f076e076d076b088507690768005a05430057005500530051004f004d0542004a0047075b053d053c075a0759087f) (by decide +kernel) (by decide +kernel)) (z249Ok.routeTo (v:=q95xRight) (code:=0x03230321031f031d031b0319031603130311030f030d030b0309030703050303030102ff02fd02fb02f902f702f502f302f102ee02ec02ea02e802e602e402e202e002de02dc02da02d802d602d402d202d002ce02cc02ca04b204b002c802c602c402c202c002be02bc02ba02b802b602b402b202b002ae02ac02aa02a6049d02a402a302a1029f029c029a029802960294029202910290028e028c028a02880286028402820280027e027c027a02780276027402720270026e026c0472026a02680266026402620260025d025b02590257025502530251024f024d024b024902480247024502430241023f023d023b0237023502330231022f022d022b046702280226022402220220021e021c0216021402120210057d08120857020802020200095201fd01f901f701f401ef01e901e7094e01e0094c094a01dd01db01d801d601d201ce05d004690239023801c7021a021901c3043202180217042f01be020e020d020c01b901b701b501b301b101af01ae01ac01ab01aa01a801a601a401a201a0019e019c019a0198019601930191018f018d018b01890187018501830181017f017d0950094f0941017b01d00948094709460177093c093a0945094401cf093609340170016c016a0931092a092809260924092004220917016509150160015d091209110420069e090d015901580155015301cc01cb014d014b0149090a09080906014701450143014101400903013b013904120137090108ff08fd08fb013508f808f40133013108f2012e012d012b01290127012501230121011f0119068d0116011408ee03ff08ed08eb0112080908080110010f0683080508040802067d080008e607fe07fc07fa08e4067c07f807f7010a010808e108df067908dd08db08d908d708d508d3010608d101050104010100ff00fd00fb00f900f700f500f200ed00eb00e900e800e600e408cf00e008cd08cb00df00dd00db00d900d508c907f400d100d008c500ce00cd00cc00c907f008c207ee08c100c707ec07ea07e800c600c507e507e307e100c000bf00bd00bb00ba00b808b900b600b500b400b200b000ae00ad00aa07df065707de08b507dc08b207da07d807d608b108af00a600a500a400a200a0009f07d4009e009d009b00990095009407d107cf07cd07cc07ca07c907c707c507c307c007be07bc07ba07b808a207b608a0089f07b5089d0090008f07b2008d008c055107b0089b06450086064107ae07ac07aa008407a807a600830082007907a0079e079c079a0798079700760795089407930791078f08910074006d078c088f078b07890787088d0785006a088a07830781077d077b077907770855085308880772077008870886076c0068076a0067005b005900580056005400520050004e004c004b0048077f053e0775077407670766) (by decide +kernel) (by decide +kernel))
def z275 : Cubes := (q96xInput.drop 0)
theorem z275Ok : Cover pMidSeven .small 123 z275 :=
  (q96xDone.slice (offset:=0) (m:=123) (by decide +kernel)).apply (z249Ok.routeTo (v:=(q96xLeft.drop 0)) (code:=0x03f304df03f104dd04db04d903ef04d704d504d304d103ed04cf03eb03e904cd04cb03e703e503e303e103df03dd03db03d903d703d304c904c703d003cf03cd03cc03ca03c803c603c403c203c003bf03bd03bb03b903b703b503b303b103af03ad03ab03a903a703a503a303a1039f039d039b03990397039503930391038f038d038b03890387038503830381037f037d037b0379037703750373037104c6036f06ce04c404ba036c036a04b803680366036403620360035e035c035a03580356035403520350034e034c034a03480346034403420340033e033c033a03380336033403320330032e032c032a0328058503250584) (by decide +kernel) (by decide +kernel)) (z249Ok.routeTo (v:=(q96xRight.drop 0)) (code:=0x03f404e003f204de04dc04da03f004d804d604d404d203ee04d003ec03ea04ce04cc03e803e603e403e203e003de03dc03da03d803d404ca04c803d603d503ce03d203cb03c903c703c503c303c103d103be03bc03ba03b803b603b403b203b003ae03ac03aa03a803a603a403a203a0039e039c039a03980396039403920390038e038c038a03880386038403820380037e037c037a0378037603740372037005ac036e04c504bb036d036b04b903690367036503630361035f035d035b03590357035503530351034f034d034b03490347034503430341033f033d033b03390337033503330331032f032d032b0329032703260324) (by decide +kernel) (by decide +kernel))
def z276 : Cubes := (q108xInput.drop 477)
theorem z276Ok : Cover pMidSeven .small 35 z276 :=
  (q108xDone.slice (offset:=477) (m:=35) (by decide +kernel)).apply (z249Ok.routeTo (v:=(q108xLeft.drop 477)) (code:=0x0012052a0528000f082b082a06f4000800060828082700040003086505cc05cb0863081905ca051e051d086205e406d3086105b405130511058905d905d804fd04ec05d4085f) (by decide +kernel) (by decide +kernel)) (z249Ok.routeTo (v:=(q108xRight.drop 477)) (code:=0x052c052b05290010082c086c05ee05eb000706eb08690005081e086600000864081a06dd05e8051f058c0519051805e105b705b5058b0512058a050c050804fe04ed04e505d1) (by decide +kernel) (by decide +kernel))
def z277 : Cubes := (q109xInput.drop 0)
theorem z277Ok : Cover pMidSeven .small 146 z277 :=
  (q109xDone.slice (offset:=0) (m:=146) (by decide +kernel)).apply (z249Ok.routeTo (v:=(q109xLeft.drop 0)) (code:=0x081506cc085d085a095302a705cf05cd020a06c60205020306c401fe01fa01eb01ea01e406bc01e206ba01d4044a06b306b2017606b00174016d092e06ab06aa092b092106a7091c091a09190918016606a401630161015e015b015a041e090e01560150013e013c0694069308f50134012f011c0681067f010d010b0107067600ee0670066f00d6066a00ca08c30666066406620660065f00c300c1065d065a065908b6065506510096064d08a908a608a4064600890642063e063c007e007b007a0077006f054a006b0630062f062e088400620622005f005d06210045075c061e0540061d08800619003f072b084108400534083e083c0611087708720871060406030832001f001d05f905f7086e05f405f30703070205f1001605ef06fd06fc0013) (by decide +kernel) (by decide +kernel)) (z249Ok.routeTo (v:=(q109xRight.drop 0)) (code:=0x058606cd085e085b085902a806c705ce020b020606c5020401ff06c301fb06be06bd01e501e306bb01df06b806b60570017906b1093206af016e092f092d0169092c09220421091d091b056b06a606a5091306a3016206a206a0069f069d090f069a01510697013d0136056708f606920691011d06820680067e010c06780561067100e200e100d708c70668055e0667066508bf066108bc08bb00c2065e00af00ab05580656065208560556064c055408a5054f008a0085063f063d007f0896063806370070054b0549054705460544084f0625084e0882005e0049004605a305a20541053f061c061a084b072c084205360535083f083d0878083b0873083605310027083305fc001e052e0870086f059808310830082f05f2086d0593059205910014) (by decide +kernel) (by decide +kernel))
def z278 : Cubes := (q119xInput.drop 381)
theorem z278Ok : Cover pMidSeven .small 131 z278 :=
  (q119xDone.slice (offset:=381) (m:=131) (by decide +kernel)).apply (z249Ok.routeTo (v:=(q119xLeft.drop 381)) (code:=0x0485057a057901f201f106c006bf045f06b704390172017106ac01680167091e040f011b011a068f068c0117067700f300f000ef00d300d200a800a708aa07c1064b0092009100880087063a0080007d07a307a1007c078d00710634006e06320890077e062d062b06290069006607610760006300610060061b084d0618061606150614073a073907370735073307310613072a0728072606120720071e071c003307190839060f0718060c003207160714002f002e002b002a00280026002505ff0023002105fd070d05fa07090707001900180701070005f006f806f6000e000d06f206f0000c000906e0081c06de081b06db05e705b805c405be05b305bc05bb05ba0587) (by decide +kernel) (by decide +kernel)) (z249Ok.routeTo (v:=(q119xRight.drop 381)) (code:=0x06c80858081106c206c101ed01ec06b9044e06b406ae06ad042606a906a8056d069508ef069005a80407068b03fa06740673067208c8066d0654065305a607c20553064a064906440643063b0639089807a407a2089705a5063606350633054c063105a40889062c062a0628062708510883062606240623053b05a105a0059f053a0539073b05380738073607340732059e059d07290727059c0721071f071d0610059b059a0599060e060d060b07170715060a0609060606050713060206010600071205fe0530070e05fb070a070805f805f605970596059506f906f706f505ed06f306f105ec06ef0523059006df058f06dc058e05e305e205dc05db05da06d106d005d5) (by decide +kernel) (by decide +kernel))
def z279 : Cubes := (q120xInput.drop 0)
theorem z279Ok : Cover pMidSeven .small 4 z279 :=
  (q120xDone.slice (offset:=0) (m:=4) (by decide +kernel)).apply (z249Ok.routeTo (v:=(q120xLeft.drop 0)) (code:=0x05ab0583058206c9) (by decide +kernel) (by decide +kernel)) (z249Ok.routeTo (v:=(q120xRight.drop 0)) (code:=0x08160814081306ca) (by decide +kernel) (by decide +kernel))
def z280 : Cubes := (q130xInput.drop 362)
theorem z280Ok : Cover pMidSeven .small 129 z280 :=
  (q130xDone.slice (offset:=362) (m:=129) (by decide +kernel)).apply (z249Ok.routeTo (v:=(q130xLeft.drop 362)) (code:=0x04b70317031404b604b502ef04b404b3085c06cb048204810480047f047e047d029d047c047b047a0479047804770476047504740473025e0470046f046e046d046c046b046a04680466046504640463020901f501f004620461046001e101de01d901d304350434043304310430042e042d042c042b042a019404290428017804270173042504240423069c080e069b041d0699041c041b041a06980419041804170416041504140413069604110410040e040d040c06850806068403fe03fc03fb03f90675010203f803f703f603f507f6066c066b07f1066307eb0658007208500064084c071b0039071a083700290024082e001106e105c5051a05e0050304f7) (by decide +kernel) (by decide +kernel)) (z249Ok.routeTo (v:=(q130xRight.drop 362)) (code:=0x04c304c204c104c004bf04be04bd04bc05aa05a904ae04ad04ac04ab04aa04a904a804a704a604a504a404a304a204a104a0049f049e049b049a0499049804970496049504940493049204910490048f048d048c048b048a048904880487048604840483045e045d045c045b045a0459045804570456045504540453045204510450044f044d044c044b06b50810080f0449044804470446044504440443044204410440043f043e043d043c043b043a043804370436080d068e080c040b040904080406040504040403040204010400068a080b06890688080a068706860097064f064e075e075d00420620061f0041004007050017070405f5052205e6051404fa) (by decide +kernel) (by decide +kernel))
def z281 : Cubes := z250.append 207 z251
theorem z281Ok : Cover pMidSeven .small 463 z281 :=
  z250Ok.append z251Ok
def z282 : Cubes := z252.append 256 z253
theorem z282Ok : Cover pMidSeven .small 512 z282 :=
  z252Ok.append z253Ok
def z283 : Cubes := z254.append 25 z255
theorem z283Ok : Cover pMidSeven .small 119 z283 :=
  z254Ok.append z255Ok
def z284 : Cubes := z256.append 256 z257
theorem z284Ok : Cover pMidSeven .small 512 z284 :=
  z256Ok.append z257Ok
def z285 : Cubes := z258.append 256 z259
theorem z285Ok : Cover pMidSeven .small 512 z285 :=
  z258Ok.append z259Ok
def z286 : Cubes := z260.append 256 z261
theorem z286Ok : Cover pMidSeven .small 512 z286 :=
  z260Ok.append z261Ok
def z287 : Cubes := z262.append 115 z263
theorem z287Ok : Cover pMidSeven .small 181 z287 :=
  z262Ok.append z263Ok
def z288 : Cubes := z264.append 250 z265
theorem z288Ok : Cover pMidSeven .small 255 z288 :=
  z264Ok.append z265Ok
def z289 : Cubes := z266.append 52 z267
theorem z289Ok : Cover pMidSeven .small 99 z289 :=
  z266Ok.append z267Ok
def z290 : Cubes := z268.append 22 z269
theorem z290Ok : Cover pMidSeven .small 28 z290 :=
  z268Ok.append z269Ok
def z291 : Cubes := z270.append 4 z271
theorem z291Ok : Cover pMidSeven .small 6 z291 :=
  z270Ok.append z271Ok
def z292 : Cubes := z272.append 1 z273
theorem z292Ok : Cover pMidSeven .small 115 z292 :=
  z272Ok.append z273Ok
def z293 : Cubes := z274.append 512 z275
theorem z293Ok : Cover pMidSeven .small 635 z293 :=
  z274Ok.append z275Ok
def z294 : Cubes := z276.append 35 z277
theorem z294Ok : Cover pMidSeven .small 181 z294 :=
  z276Ok.append z277Ok
def z295 : Cubes := z278.append 131 z279
theorem z295Ok : Cover pMidSeven .small 135 z295 :=
  z278Ok.append z279Ok
def z296 : Cubes := z281.append 463 z282
theorem z296Ok : Cover pMidSeven .small 975 z296 :=
  z281Ok.append z282Ok
def z297 : Cubes := z283.append 119 z284
theorem z297Ok : Cover pMidSeven .small 631 z297 :=
  z283Ok.append z284Ok
def z298 : Cubes := z285.append 512 z286
theorem z298Ok : Cover pMidSeven .small 1024 z298 :=
  z285Ok.append z286Ok
def z299 : Cubes := z287.append 181 z288
theorem z299Ok : Cover pMidSeven .small 436 z299 :=
  z287Ok.append z288Ok
def z300 : Cubes := z289.append 99 z290
theorem z300Ok : Cover pMidSeven .small 127 z300 :=
  z289Ok.append z290Ok
def z301 : Cubes := z291.append 6 z292
theorem z301Ok : Cover pMidSeven .small 121 z301 :=
  z291Ok.append z292Ok
def z302 : Cubes := z293.append 635 z294
theorem z302Ok : Cover pMidSeven .small 816 z302 :=
  z293Ok.append z294Ok
def z303 : Cubes := z295.append 135 z280
theorem z303Ok : Cover pMidSeven .small 264 z303 :=
  z295Ok.append z280Ok
def z304 : Cubes := z296.append 975 z297
theorem z304Ok : Cover pMidSeven .small 1606 z304 :=
  z296Ok.append z297Ok
def z305 : Cubes := z298.append 1024 z299
theorem z305Ok : Cover pMidSeven .small 1460 z305 :=
  z298Ok.append z299Ok
def z306 : Cubes := z300.append 127 z301
theorem z306Ok : Cover pMidSeven .small 248 z306 :=
  z300Ok.append z301Ok
def z307 : Cubes := z302.append 816 z303
theorem z307Ok : Cover pMidSeven .small 1080 z307 :=
  z302Ok.append z303Ok
def z308 : Cubes := z304.append 1606 z305
theorem z308Ok : Cover pMidSeven .small 3066 z308 :=
  z304Ok.append z305Ok
def z309 : Cubes := z306.append 248 z307
theorem z309Ok : Cover pMidSeven .small 1328 z309 :=
  z306Ok.append z307Ok
def z310 : Cubes := z308.append 3066 z309
theorem z310Ok : Cover pMidSeven .small 4394 z310 :=
  z308Ok.append z309Ok
def z311 : Cubes := (q17xInput.drop 25)
theorem z311Ok : Cover pMidSeven .small 231 z311 :=
  (q17xDone.slice (a:=25) (m:=231) (by decide +kernel)).cover
def z312 : Cubes := q18xInput
theorem z312Ok : Cover pMidSeven .small 256 z312 :=
  q18xDone.cover
def z313 : Cubes := q19xInput
theorem z313Ok : Cover pMidSeven .small 256 z313 :=
  q19xDone.cover
def z314 : Cubes := (q20xInput.drop 0)
theorem z314Ok : Cover pMidSeven .small 169 z314 :=
  (q20xDone.slice (a:=0) (m:=169) (by decide +kernel)).cover
def z315 : Cubes := (q53xInput.drop 115)
theorem z315Ok : Cover pMidSeven .small 141 z315 :=
  (q53xDone.slice (a:=115) (m:=141) (by decide +kernel)).cover
def z316 : Cubes := q54xInput
theorem z316Ok : Cover pMidSeven .small 256 z316 :=
  q54xDone.cover
def z317 : Cubes := q55xInput
theorem z317Ok : Cover pMidSeven .small 256 z317 :=
  q55xDone.cover
def z318 : Cubes := q56xInput
theorem z318Ok : Cover pMidSeven .small 256 z318 :=
  q56xDone.cover
def z319 : Cubes := (q57xInput.drop 0)
theorem z319Ok : Cover pMidSeven .small 23 z319 :=
  (q57xDone.slice (a:=0) (m:=23) (by decide +kernel)).cover
def z320 : Cubes := (q62xInput.drop 250)
theorem z320Ok : Cover pMidSeven .small 6 z320 :=
  (q62xDone.slice (a:=250) (m:=6) (by decide +kernel)).cover
def z321 : Cubes := q63xInput
theorem z321Ok : Cover pMidSeven .small 256 z321 :=
  q63xDone.cover
def z322 : Cubes := q64xInput
theorem z322Ok : Cover pMidSeven .small 256 z322 :=
  q64xDone.cover
def z323 : Cubes := (q65xInput.drop 0)
theorem z323Ok : Cover pMidSeven .small 31 z323 :=
  (q65xDone.slice (a:=0) (m:=31) (by decide +kernel)).cover
def z324 : Cubes := (q77xInput.drop 52)
theorem z324Ok : Cover pMidSeven .small 66 z324 :=
  (q77xDone.slice (a:=52) (m:=66) (by decide +kernel)).cover
def z325 : Cubes := (q80xInput.drop 90)
theorem z325Ok : Cover pMidSeven .small 50 z325 :=
  (q80xDone.slice (a:=90) (m:=50) (by decide +kernel)).cover
def z326 : Cubes := (q82xInput.drop 246)
theorem z326Ok : Cover pMidSeven .small 10 z326 :=
  (q82xDone.slice (a:=246) (m:=10) (by decide +kernel)).cover
def z327 : Cubes := (q83xInput.drop 0)
theorem z327Ok : Cover pMidSeven .small 8 z327 :=
  (q83xDone.slice (a:=0) (m:=8) (by decide +kernel)).cover
def z328 : Cubes := (q85xInput.drop 4)
theorem z328Ok : Cover pMidSeven .small 3 z328 :=
  (q85xDone.slice (a:=4) (m:=3) (by decide +kernel)).cover
def z329 : Cubes := (q86xInput.drop 2)
theorem z329Ok : Cover pMidSeven .small 2 z329 :=
  (q86xDone.slice (a:=2) (m:=2) (by decide +kernel)).cover
def z330 : Cubes := (q87xInput.drop 1)
theorem z330Ok : Cover pMidSeven .small 1 z330 :=
  (q87xDone.slice (a:=1) (m:=1) (by decide +kernel)).cover
def z331 : Cubes := (q96xInput.drop 123)
theorem z331Ok : Cover pMidSeven .small 389 z331 :=
  (q96xDone.slice (offset:=123) (m:=389) (by decide +kernel)).apply (z310Ok.routeTo (v:=(q96xLeft.drop 123)) (code:=0x02cb02c702c602c402be02b702b502aa02a5029a0298029602940290028e0289028202800f1d027d027a0561055d055b05570555055305501021054705410f1a0f190506050404fe04f604ee04ec0bee04eb04e704e60f16027104e2026b02670bec0bea02560251024e024c024a0240023802320be60ec402290226022402220220021a021604b504b304ae04ac04aa0213020f101e101d0206020401ff01fc01fa0eb2047f047c04790477047101f50be401f00bdd01ee01eb01e80e9301e301e001dc01d401d20bda01cf01c901c301c1043e043d01bd043a01b904360434043201b601b401b1042d01af01ae0428042601ab01a901a501a30bd6019e019b0c2d01980c2c018e018b0189017d0c5904150bd20174016f016a01610bcb0bca03fb03f9015701560155015401520150014e014b01490147014501430141013f013d013b01390137013501330131012e012c012a0126012401220120011d011a01100ff40df8010d010500ff00f800f500f200f000ed00eb0bbb00e300e100df00d500d100cf00cd0bb503e900c500c200b800b100ad00a700a3009a009800940090008e0c270ba30ba10c250b9b0b990fc9107d107b0fc200810d1e1079007b0c2100780075106c0fb80070006e00690b900b8f0064006200600058005600530051004f004c004900440b880b850b820c1a0c190c160b7b0b790fac003f1061105f105d10590fa910550b710fa610b60fa410520038104c0fa200360b70003400330b6e00300b6d002d1047002b0029002510430020001d10400019103d0f9a00140f960cbe0b620b600c0f0b5d0b5a0b580b510f8f0b4e0b4d0b4c10360f8c0f8a0f89103210310cba1030000b0f870f850f830f820f8000070005000300000b480b400b390b370b350b300c060b270c9e0c9d10230c5f0c5d0b1e0b1c0b1a0c010b170b140b0e0b0c0c8f0b0a0b080b060bfe0b020afc0af90af70af50af30af10aee0aec0aea0ae50ae00ade0ad80ad60bf90bf80acb0ac90ac70ac50ac30c4e0c4c0c7f0c490c470c450c430c410abd0abb0ab90c3c0c770c760c750c360c340c320c300c740c73) (by decide +kernel) (by decide +kernel)) (z310Ok.routeTo (v:=(q96xRight.drop 123)) (code:=0x02cc02c802f402c502bf02b802b602ab02a6029b0299029702950291028f028a028302810563027e027b0562055e055c055805560554027910a805480542053e05140507050504ff04f704ef04ed02720f1804e80f1704e504e30f15026c026804c6025f02570252024f024d024b02410239023304be04bd022a0227022502230221021b021704b604b4021504ad04ab02140210020b0c7202070205020001fd01fb048c04fd047d047a0478047204610ed9045c04580e9d01ec01e9044d01e401e101dd01d501d3044b044801ca01c401c2043f020e01be01bc01ba04370435043301b701b501b2042e01b0042b0429042701ac01aa01a601a40bd7019f019c019a01990197018f018c018a017e0e4e046c040401c001bf016b0162015e015b042503fa015803f601a201a10153015101a0014c014a01480146014401420140013e013c013a0138013601340132012f012d012b0127012501230121011e018101110ff5010f010e0106010000f900f600f300f100ee00ec0bbc00e400e200e000d600d200d000ce0bb610cb00c600c300b900b200ae00a800a4009b009900950091008f0ba510860ba20ba00b9c0fca10850fc3107c107a0082008010ba007c1073007900760fb9106b0071006f006a0068006600650063006100590057005400520050004d004a00450b890b860b830b9f0b800b7d0b7c0b7a0fb5004010621060105e105a105710560fa80fa70fa510b410530039104d0fa3003700480047004600320031002f004310b2002c002a002610b10021001e0f9f001a103e0f9b00150f9700110b630b610b5f0b5e0b5b0b590b520f900f8e0f8d0010103710af0f8b10351033000f000e000d000c000a0f860f8410ae0f810008000600040001102f0b410b3a0b380b360b310b2f0b2810ab0c6610240c600c5e0b1f0b1d0b1b0b190b180b150b0f0b0d0f700b0b0b090b070b050b030afd0afa0af80af60af40af20aef0aed0aeb0ae60ae10adf0ad90ad70ad50ad20acc0aca0ac80ac60ac40c4f0c4d0c4b0c4a0c480c460c440c420abe0abc0aba0c3d0c830c820c810c370c350c330c310f6d0c2e) (by decide +kernel) (by decide +kernel))
def z332 : Cubes := (q97xInput.drop 0)
theorem z332Ok : Cover pMidSeven .small 211 z332 :=
  (q97xDone.slice (offset:=0) (m:=211) (by decide +kernel)).apply (z310Ok.routeTo (v:=(q97xLeft.drop 0)) (code:=0x03e603e10aaf0aa703dd03da0aa503d70aa10a9d0a9c0a990a980a9703c90a950a870a7e0a7c03c70a6d0a6203c50a590a570a5203bc0a300a2b0a210a1f0a0d0a0309f303b609e409da09d109d009bc03ad03a809b403a709ae03a503a303a109a10987098509830970096e096009540941093c093a0934092e09270924090e090808fd08fb08f508ef08ed08e708de038b08d3038408cb08c608c408c108b708b508b008ab089d089a089203790889037503730371036f036d036b03690367087c086308520849083f083d083b0835082b08250823081f0811080f080307f007c307c107bf07b207a907a30798035e035b07880357035503530351034c03490343033b0338076a075907520750074f074b07490748074407420740073b07380735073307310723071d071c070d06d906d006cf06c706c506bd06bc06ab06aa06a206a00697032e032d032b03250bf4032303210318031603130311030e0bf3030402fc02f802f20660065f065b065906540626060d05f005e40f5005db05d705d505d205d005c705c302e905b50f4a02e60bf205b20bf102e2059f058802d502d3056d02cd) (by decide +kernel) (by decide +kernel)) (z310Ok.routeTo (v:=(q97xRight.drop 0)) (code:=0x03e703e20ab003df03de03db03d903d803d203cf03ce03cd03cc03cb03ca0a960a880a7f0a7d0a6e0f690a6303c60a5a0a5803c103bd0a310a6f0a220a200a0e0a0409f40a5009e503bf09d203b203b103be03a90a4c03ba03a603b903a403a203990988098609840971096f0961095509420394093b0935092f09280925090f090908fe08fc08f608f008ee08e80393038c0388038508cc038208c508c208b808b6038108ac089e089b037b037a088a0376037403720370036e036c036a0368087d08640853084a0840083e083c0836082c08260824082008120810080407f107c407c207c007b307aa07a40799035f035c035a0358035603540776034d034a0344033c0339076b075a075308330832074c074a082f074507430741080a07390806073407320366071e07e9070e06da07ca078706c806c606be077f06ac035906a306a1032f0770076f032c033d03240f5603220336031703140312030f030d030502fd02f902f306610768065c065a0655062702ee0f5105e505dd06d805d805d605d305d105c805c405b60f4c02e802e702e50f4905b002e302e1058902d602d40f4102ce) (by decide +kernel) (by decide +kernel))
def z333 : Cubes := (q109xInput.drop 146)
theorem z333Ok : Cover pMidSeven .small 366 z333 :=
  (q109xDone.slice (offset:=146) (m:=366) (by decide +kernel)).apply (z310Ok.routeTo (v:=(q109xLeft.drop 146)) (code:=0x0956094c09450943093f093d092c092a091a08f308bf037f08950890088e087e087508730870086e086c086708650861085f085d085b0858085608540850084e084308410830081908170813080707fc07ea07d307cb07ae07ab07a7078f078d078a07850783077903500773033f075f075d075b07560754074d073607240721071f0719071507130711070f06cd06cb06c906c306c106b106af06ad06a706a5069e069c069a069803280326030606650663065706430641063f062c062a060a05be05bc05ba05a305a1058505830f4202c202c0029d029c02850545054304f404f204f0025d025c02590235023402300ec1022f022e022c0ebb0eb9021f021d04a2112110a5020901f801f301f20ea20ea10e9f01ef01d701d60e79110601c801c701c6043b04380e6610a30e64019501940192019110a0109e10fe10fc01820e4610f40e3710ee0e350e310e300e1d0e1c011c109901170116109610950ffc0ffb011301120dfe0dfc010c010801020101109200e710910dcf0dce0bb800d900d30dcb0dc90dbe0dbc0db90db700cb00ca0bb110c510c4108b0d9c0d9b108900bf00be00bb00ba0d7600b4108700a9009f0096008b0ba70ba60ba40b9d108410820087108000860085107e008400830d2a0d28007f107610720d0c106f007710b8007210690fb6005e005b0cfc0cfb0b8c0b8a0b840b810b7f0b7e0cf5106810b70ce600420cdd003e0cda10630b720cd4105b10580cce003a1051104f104e00350cca104a104810450b6b0cc6002700240022001f1041103f001700160f9810391038001300120b650b5c0b570b550b530cbc10340cb80cb70cb30cb10caf00020b46102b0c6a0c680c670b440ca70b420b3e0b3b0b340f7b0ca40b2e0b2b0b2910280f780c640c9b0c630c990c6110250c530f750b260b240b210c970c960b130c9210aa0c900c8e10a90c8c0b000c8b0afe0bfa0c880c870c860c500adc0ada0ad30ad00c7c0acd0c7b0c7a0c7d0abf0c400c3e0c3a0c380c2f) (by decide +kernel) (by decide +kernel)) (z310Ok.routeTo (v:=(q109xRight.drop 146)) (code:=0x0957094d094609440940093e092d092b091b08f408c008ae08960891088f087f087608740871086f086d0868086608620860085e085c0859085708550851084f084408420831081a08180814080807fd07eb07d407cc07af07ac07a80790078e078b07860784077a0f59077403400760075e075c07570755074e0737072507220720071a071607140712071006ce06cc06ca06c406c206b206b006ae06a806a6069f069d069b0699032903270307066606640658064406420640062d062b060b05bf05bd05bb05a405a205860584056e02c302c1029e0f2402860546054404f504f304f10efa0ef9025a02360ecb0ec30ec20ec00ebf0ebe04b90eba0eb8021e04a310a61120020a0eb10eac0eab0bde045a0ea00e9e0e840e830bd904410e6c0e6b0e6a043c04390bd50e6510a210130e5e11000e5c10a1109f018810fd01830bd001790bce0bcd0168016601650e1e10ec0e1b109a10050e0d10970bc20bc10bc00ff60e000dff0dfd0df701090deb0dea109300e80c2b0bba00e60c2a00da00d40dcc0dca0dbf0dbd0dba0db80db60db50bb20bae00c9108c0bac00c1108a0d8e0d8d0fdc0d880d770d75108800aa00a00097008c0ba80c280c260b9e0b981083008810810d2e0d2d107f0fc10d2c0d2b0d29107810770d0d10711070106e10b90073106a0fb7005f005c0b8e00550c200c1f0c1c0c1b0c180c170b760b75106710660cdf0cde0cdb10640b740b730cd50faa0cd10ccf10540ccc105010b30ccb0b6f104b104910460b6c104400280b6a002310420b690b68103c103b0b66103a0f950f9410b00c100f910c0c0b560b540cbd0cbb0b4b0b4a0cb40cb20cb00b490b470f7e0c6b0ca810ad0b450c0a0b430b3f0b3c0c080c070b3210ac0b2c0b2a10290ca00c650c9c0c9a10270c6210260c540c030c020b250b220b200f730c940b100bff0c910b040bfd0c8d0b010aff0c8a0bfb0f6f0afb0af00c510add0adb0ad40ad10acf0ace0ac20ac10c7e0ac00c790c3f0c3b0c390c80) (by decide +kernel) (by decide +kernel))
def z334 : Cubes := (q110xInput.drop 0)
theorem z334Ok : Cover pMidSeven .small 11 z334 :=
  (q110xDone.slice (offset:=0) (m:=11) (by decide +kernel)).apply (z310Ok.routeTo (v:=(q110xLeft.drop 0)) (code:=0x03e303d503d30a700a4e0a490f62098f098109680958) (by decide +kernel) (by decide +kernel)) (z310Ok.routeTo (v:=(q110xRight.drop 0)) (code:=0x03e403d603d40a710a4f0a4a039b0990098209690959) (by decide +kernel) (by decide +kernel))
def z335 : Cubes := (q120xInput.drop 4)
theorem z335Ok : Cover pMidSeven .small 508 z335 :=
  (q120xDone.slice (offset:=4) (m:=508) (by decide +kernel)).apply (z310Ok.routeTo (v:=(q120xLeft.drop 4)) (code:=0x0f2e0f2d02a20f2a0f280f2602a0029f0292028d0f22028b0f1f028702840f1b04cb0f130f120f110f0f0f0d0f0b0f09026302620f070f060f040f020f010eff0efe025e0efb0ef7025b02580ef30ef20ef10eef11290eed112802540eea02530ee702500ee40ee30ee10edf02480edc0246024402431126112411230ed60ed40ed3023e023c0ed00ecf023b0ecc0ec90ec80ec60ebc02191020020c0be502080eb40202101c01fe01f4111e111d0eb00eaf0eae111a0ead11180ea911170ea7111511130ea601f111100ea40ea30e9c0e9a0e980e970e950e9401e50e9001df0e8d0e8c0e8b0e8a01db0e8701d901d8110c110b11090e8111070e800e7f0e7d0e7b01cd0e780e760e740e730e710e7001cc11030e6e01cb0e6801c50bd40c5c0c5b1101019d10170e6210151014019601930190018d1011018710100e5810fb100d0e550e5401860e52018510f80184017f0c5a0c580c570e4d0e4c017a0e4a0e480e4710f710f50e45017810f20e420e4001770e3e0e3c01730170016e016c0e390e3810ef0e360e3301670e2e01640e2b0e2a0160015c0e280e260e250e23015a0e210e1f01280e1a0e1910eb0e1810ea10e90e140e120e110e0f1006011b01190e0c10e70e0b100310e510010e090e070e060fff0ffd0ffa01150ff90ff701140dfb0df910e30ff1010b0df6010a10df0df40107010410dc10db10da0def0dee010310d70dec0fef0de800fe10d40de610d20de50de40de20de00ddf0dde0ddd00fd0fe90dd900fb00fa0dd700f70dd50dd400f400ef00ea00e900e500dd00db00d70dcd10ce10cd0dc600cc0dc30dc20fe60fe40dbb10ca10c90db30db10daf0fe30dac0dab0daa10c80da810c60da600c80da30da100c70d9f00c40d9d0d9a0fdf0d9810c30d960d9400c00d920d910d9010bf0fdd0d8b00bd00bc10be0d870d860fd90d840d8310bc0fd70fd60d7e0d7c0fd500b70d7a00b600b50d730d7100b30fd20d6d0d6c10bb0fd00d690d670d650d630d610d600d5e00b000af00ac0d5900ab00a500a1009d009c0092008d0d540d530fcb0d500d4e0d4c0d4b0d4a0d480d460d440d420d400d3e0d3c00890d3a0d390d380fc70d360d350d330d310d300fc40d260d250d240d230d210d1f007e007d107510740fbe0fbd0fbc0d1a0d190d170d150fba0d120d100d0e0d0a0d080d06007a0d03006c006b0067005d0cfe005a0cfa004e0cf8004b0fb20fb10fb00cf70cf60cf40fae0cf20cf00cee0fad0ceb0ce90ce70ce40ce20ce0004110650cd80cd60fab0cd2003d003c003b0cc8002e0fa00cc4001c0f9e001b0cc100180f990cbf0f930f920b4f0f880cb50cae0cac00090c6d102d0f7f0c6c0c690b3d0ca50b330f7a0f790ca20c560c9f0c550c520b230f720b160c930b110c8910220f6e0c84) (by decide +kernel) (by decide +kernel)) (z310Ok.routeTo (v:=(q120xRight.drop 4)) (code:=0x0f2f02a30f2c0f2b0f290f2702a10f2502930f23028c0f210f2002880f1e054d04cc0f140bed02650f100f0e0f0c0f0a02640f080beb02610f050f0302600f000be90efd0efc0ef80ef60ef50ef40be80be70ef002550eee0eec0eeb11270ee90ee80ee60ee502490ee20ee00ede0edd0edb02450eda023f11250ed80ed70ed511220ed2023d0ed104c10ece0ecd0eca02310ec70ebd0eb704a504a4101f0eb60eb5020302010eb30be3111f0be20be1045e111c111b11190eaa0be00ea80bdf1116111411120ea51111110f045b04570e9b0e9904550e9604510e920e910e8f0e8e110e044c110d0e890e880e860e850bdc0e82110a0bdb110801d004450e7e0e7c0e7a0bd80e770e7504400e7211050e6f110411020e6d0e690e67101b101a0c7110190e63101810160e610e600e5f0e5d10ff0e5b10120e5a0e59100f100e0e570e5610fa0e5310f90e51100c0e500e4f0c700c6f0c6e0bd3017b0e4b04010e490bd103ff10f610f30e440e4310f10e410e3f01760e3d0e3b01710e3a016d0bcf016910f00bcc0e340e320e2f0e2d0e2c10ed0e29015d0bc90e270bc80e240e2201590e2001290bc7100a0bc610090e170e160e150e1310080e10100710e80e0e0bc50bc410e610040bc310020e0a0e0810000e050ffe0e040e030e020ff80e010ff20dfa10e410e20ff010e10df510e010de0df30df210dd0df10bbf0df010d90ded10d810d60de90fee0de710d50bbe10d30bbd0fed0de30de10fec0feb0fea0ddc0ddb0dda00fc0dd810d10dd610d010cf0dd30dd20fe80dd10bb900de00dc00d80bb70dc80dc710cc0dc50dc40fe70dc10fe50c290bb40bb30db40db20db00dae0dad0bb00fe20baf0da910c70da70da50da40da20da00fe10d9e0bad0bab0fe00d990baa0d970d950d9310c20fde10c110c00d8f0d8c0d8a0d890fdb0fda0ba90d8510bd0fd80d820d810d800d7f0d7d0d7b0fd40fd30d790d780d740d720d700d6f0d6e0fd10d6b0d6a0fcf0d680d660d640d620fce0d5f0d5d0d5c0d5b0d5a0d5800a600a2009e0d5700930d560d550fcc0d520d510d4f0d4d0b9a0c240d490d470d450d430d410d3f0d3d0d3b0b970fc80b960d370b950fc60d340d320fc50d2f0d270fc00c230c220d220d200fbf0d1d0b940b930b920b910d1c0d1b0fbb0d180d160d140d130d110d0f0d0b0d090d070d050d04006d0d020d010d000cff0cfd0b8d0cf90fb40fb30c1e0c1d0b780faf0b770c150c140cf30cf10cef0ced0cec0cea0ce80ce50ce30ce10cdc0c130cd90cd7105c0cd310b50cd00ccd0cc90cc70fa10cc50cc30cc20f9d0f9c0cc00c120c110c0e0c0d0b500cb90cb60c0b0cad0cab0caa102e102c0f7d0ca90ca60c090f7c0c050c040ca30ca10f770f760c980f740c000c950f710b120bfc0bf70bf60bf5) (by decide +kernel) (by decide +kernel))
def z336 : Cubes := (q121xInput.drop 0)
theorem z336Ok : Cover pMidSeven .small 167 z336 :=
  (q121xDone.slice (offset:=0) (m:=167) (by decide +kernel)).apply (z310Ok.routeTo (v:=(q121xLeft.drop 0)) (code:=0x0aad03e003d103d00a930a910a8f0a8d0a6c0a6a0a680a670a460a440f650a410a340a330a320a2e0a2c0a290a270a1d0a180a160a070a0509f709f509f009ee09ec09ea03b509e003b409dd09db09d809d609cb09c909c709c509bf09bd09b603aa039f09ac099f099b09990997099509930991098d098b0989097f097d09660964096209520950094e093809360932093009220920091e091c09180916091409120910090c090a08f108eb08e908d7038f08d60f610f600f5f08d2038308c908c708bd08bb08b9037e08a908a7037d08a408a20f5c08970893088008290827081507d507cd07c907c60f5b07bd07bb07b607b407b007a507a1079e079c0792077d03470f5806b90f57031c068a06850683030c0f54030a066f066b02fa02f50f4e0f4d0f470f460f450f4302c902bc02bb02b40f3d02b102b00f3b0f390f380f370f3602ad0f3302ac02a70f30) (by decide +kernel) (by decide +kernel)) (z310Ok.routeTo (v:=(q121xRight.drop 0)) (code:=0x0aae0aac0aa00a9f0a940a920a900a8e0f680a6b0a690f670a470a450a430a420a350f640f630a2f0a2d0a2a0a2803b80a190a170a080a0609f809f609f109ef09ed09eb09e209e109df09de09dc09d909d709cc09ca09c809c609c009be03ae03ab03a0039e0395099c099a0998099609940992098e098c098a0980097e09670965096309530951094f093909370933093109230921091f091d09190917091509130911090d090b08f208ec08ea03910390038e038a0389038703860f5e08ca08c808be08bc08ba08ad08aa08a808a608a508a30899089808940881082a0828081607d607ce036307c707c507be07bc07b707b507b107a607a2079f079d0f5a077e0348034206ba032a031d068b068606840f55030b0f530670066c02fb02f60f4f02ea0f4805b105aa056f02ca02bd0f3f0f3e02b302b20f3c0bf00f3a02af02ae0bef0f350f340f320f3102a4) (by decide +kernel) (by decide +kernel))
def z337 : Cubes := (q130xInput.drop 491)
theorem z337Ok : Cover pMidSeven .small 21 z337 :=
  (q130xDone.slice (offset:=491) (m:=21) (by decide +kernel)).apply (z310Ok.routeTo (v:=(q130xLeft.drop 491)) (code:=0x03ee011f03ed011810980ff3109403ea0dc003e8108e108d106d00740b870b640b2d0ae40ae30ae20c85) (by decide +kernel) (by decide +kernel)) (z310Ok.routeTo (v:=(q130xRight.drop 491)) (code:=0x040804070406017c109c100b109b03ec0dd003eb1090108f0fcd008a0b8b0b67102a0ae90ae80ae70c78) (by decide +kernel) (by decide +kernel))
def z338 : Cubes := q131xInput
theorem z338Ok : Cover pMidSeven .small 512 z338 :=
  q131xDone.apply (z310Ok.routeTo (v:=q131xLeft) (code:=0x0a660a650f660a640a610a600a5f0a5e0a5d0a5c0a5b0a5603c403c303c20a550a540a5303c00a5103bb0a4d09f209e909e809e709e609e309d509d403b309d309cf09ce09cd09c409c309c209c109bb09ba03b009b903ac09b509b309b209b109b009af09ad039d09ab039c09aa09a909a809a709a6039a09a509a409a309a203980397039609a0092909260907090609050904090309020901090008ff08fa08f908f808f7038d08d508d408d108d008cf08ce08cd0f5d08c308b408b308b208b1038008af08a108a0089f037c089c088d088c088b088808870378037708770872085a084d083408220821081e081d081c081b080e080d080c080b080907d207d107d007cf07c807ba07b907b807ad07a0079b079a036203610797079607950794079303600791078c035d0789078207810780077c077b0778035207770775034f034e034b07720346077103450341033e033a076e076d076c033707690758075107470746073f073e073a071b0718071706c006bf06bb06b806b706b606b506b406b306a906a40696069506940693069206910690068f068e068d068c0320031f031e031b0689031a068806870682068103190680067f067e0315067d0310067c067b067a0679067806770f5203090308067606750674067306720671066e066d066a06690303030203010668030002ff02fe066702f70662065e065d065606530652064d064c063e060905da05d905d405c605c505c205c105c005b905b805b70f4b05b405b305af05ae05ad05ac05ab05a905a805a705a605a502e405a0059e059d059c059b02e0059a02df02de02dd02dc0599059805970596059505940593059205910590058f02db058e058d058c058b058a0587058205810580057f057e057d02da02d9057c057b057a05790578057702d805760f44057502d7057405730572057105700f40056c056b02d2056a02d102d00569056802cf056702ba02b9056602a902a805650564027f027c0560055f055a055905520551054c0503050204fc04ea04e904e404e104e004df04de027004dd026f026e026d04dc026a04db04da04d904d804d704d604d504d404d304d204d1026904d0026604cf04ce04cd04ca04c904c804c704c504c40247024204c304c2023a04c0023704bf0ec5022d022b022804bc04bb04ba04b804b7021c021804b204b104b004af04a904a80212021104a704a6020d04a110a7047e046604650464046304620460045f045d04590456045401ed01ea045304520450044f01e7044e01e601e201de01da01d1044a0449044704460444044301ce044201bb0431043001b8042f01b3042c042a01ad0424042301a801a704220421109d018004050403040204000175017203fe03fd03fc0163015f03f803f703f5014f03f4014d03f303f203f1013003f003ef) (by decide +kernel) (by decide +kernel)) (z310Ok.routeTo (v:=q131xRight) (code:=0x0a8c0a8b0a8a0a890a860a850a840a830a820a810a800a7b0a7a03c80a790a780a770a760a750a740a730a720a480a400a3f0a3e0a3b0a3a0a260a250a240a230a1c0a1b0a1a0a0c0a0b0a0a0a090a020a010a0009ff0a4b0a3d0a3c0a390a380a370a360a1e09b809b703af0a150a140a130a120a110a100a0f09fe09fd09fc03b709fb09fa09f9099e099d097c097b097a097909780975097409730972096d096c096b096a08e608e508e408e308e208e108e008df09770976095f095e095d095c095b095a094b094a09490948094708dd08dc08db08da08d9039208d808860885088408830882084c084b0848084708460845083a083908380837082e087b087a087908780805086b086a086907d808020801080007ff07fe07fb07fa07f907f807f707f607f507f407f307f207d707ef07ee07ed07ec07e807e707e607e507e407e307e207e107e007df036507de07dd07dc07db07da07d90364082d076707650764076307620761073d0730072f0766072e072d072c072b072a072907280727072606d706d6070c070b070a07090708070707060705070407030702033507010700033406ff06fe06fd06fc06fb06fa06f906f806f706f606f506f4033306f306f206f106f006ef06ee06ed06ec06eb06ea06e906e806e706e606e506e406e306e206e1033206e006df06de033106dd06dc06db0330073c06d506d406d306d206d106510650064b064a064f064e0649064806470646064505cf063d063c063b063a0639063806370636063506340633063206310630062f062e0629062806250624062306220621062002f102f0061f02ef061e061d061c061b061a0619061806170616061506140613061206110610060f060e060c06080607060606050604060306020601060005ff05fe05fd05fc05fb05fa05f905f805f705f605f505f405f305f205f105ef05ee05ed05ec05eb02ed05ea05e905e805e705e602ec05e305e205e105e005df05de02eb05dc05ce05cd05cc05cb05ca05c9054f054b054a05490540053f053d053c053b053a05390538053702780536053505340533053205310530052f052e052d052c052b052a0529052805270526052505240523052205210520051f051e051d051c02770276051b051a051905180517051605150513051205110510050f050e050d050c02750274050b050a0509050804fb04fa0501050004f904f80273054e0f1c04a0049f049e049d049c049b049a0499049804970496049504940493049204910490048f048e048d048b048a048901f9048804870486048504840483048204810480047b04760475047404730470046f046e046d046b046a01f704690468046710a401f60420041f041e041d041c041b041a041904180417041604140413041204110410040f040e040d040c040b040a0409) (by decide +kernel) (by decide +kernel))
def z339 : Cubes := (q132xInput.drop 0)
theorem z339Ok : Cover pMidSeven .small 12 z339 :=
  (q132xDone.slice (offset:=0) (m:=12) (by decide +kernel)).apply (z310Ok.routeTo (v:=(q132xLeft.drop 0)) (code:=0x03e50aa603dc0f6c0aa40aa30f6b0aa20a9e0f6a0a9b0a9a) (by decide +kernel) (by decide +kernel)) (z310Ok.routeTo (v:=(q132xRight.drop 0)) (code:=0x0ab80ab70ab60ab50ab40ab30ab20ab10aab0aaa0aa90aa8) (by decide +kernel) (by decide +kernel))
def z340 : Cubes := z311.append 231 z312
theorem z340Ok : Cover pMidSeven .small 487 z340 :=
  z311Ok.append z312Ok
def z341 : Cubes := z313.append 256 z314
theorem z341Ok : Cover pMidSeven .small 425 z341 :=
  z313Ok.append z314Ok
def z342 : Cubes := z315.append 141 z316
theorem z342Ok : Cover pMidSeven .small 397 z342 :=
  z315Ok.append z316Ok
def z343 : Cubes := z317.append 256 z318
theorem z343Ok : Cover pMidSeven .small 512 z343 :=
  z317Ok.append z318Ok
def z344 : Cubes := z319.append 23 z320
theorem z344Ok : Cover pMidSeven .small 29 z344 :=
  z319Ok.append z320Ok
def z345 : Cubes := z321.append 256 z322
theorem z345Ok : Cover pMidSeven .small 512 z345 :=
  z321Ok.append z322Ok
def z346 : Cubes := z323.append 31 z324
theorem z346Ok : Cover pMidSeven .small 97 z346 :=
  z323Ok.append z324Ok
def z347 : Cubes := z325.append 50 z326
theorem z347Ok : Cover pMidSeven .small 60 z347 :=
  z325Ok.append z326Ok
def z348 : Cubes := z327.append 8 z328
theorem z348Ok : Cover pMidSeven .small 11 z348 :=
  z327Ok.append z328Ok
def z349 : Cubes := z329.append 2 z330
theorem z349Ok : Cover pMidSeven .small 3 z349 :=
  z329Ok.append z330Ok
def z350 : Cubes := z331.append 389 z332
theorem z350Ok : Cover pMidSeven .small 600 z350 :=
  z331Ok.append z332Ok
def z351 : Cubes := z333.append 366 z334
theorem z351Ok : Cover pMidSeven .small 377 z351 :=
  z333Ok.append z334Ok
def z352 : Cubes := z335.append 508 z336
theorem z352Ok : Cover pMidSeven .small 675 z352 :=
  z335Ok.append z336Ok
def z353 : Cubes := z337.append 21 z338
theorem z353Ok : Cover pMidSeven .small 533 z353 :=
  z337Ok.append z338Ok
def z354 : Cubes := z340.append 487 z341
theorem z354Ok : Cover pMidSeven .small 912 z354 :=
  z340Ok.append z341Ok
def z355 : Cubes := z342.append 397 z343
theorem z355Ok : Cover pMidSeven .small 909 z355 :=
  z342Ok.append z343Ok
def z356 : Cubes := z344.append 29 z345
theorem z356Ok : Cover pMidSeven .small 541 z356 :=
  z344Ok.append z345Ok
def z357 : Cubes := z346.append 97 z347
theorem z357Ok : Cover pMidSeven .small 157 z357 :=
  z346Ok.append z347Ok
def z358 : Cubes := z348.append 11 z349
theorem z358Ok : Cover pMidSeven .small 14 z358 :=
  z348Ok.append z349Ok
def z359 : Cubes := z350.append 600 z351
theorem z359Ok : Cover pMidSeven .small 977 z359 :=
  z350Ok.append z351Ok
def z360 : Cubes := z352.append 675 z353
theorem z360Ok : Cover pMidSeven .small 1208 z360 :=
  z352Ok.append z353Ok
def z361 : Cubes := z354.append 912 z355
theorem z361Ok : Cover pMidSeven .small 1821 z361 :=
  z354Ok.append z355Ok
def z362 : Cubes := z356.append 541 z357
theorem z362Ok : Cover pMidSeven .small 698 z362 :=
  z356Ok.append z357Ok
def z363 : Cubes := z358.append 14 z359
theorem z363Ok : Cover pMidSeven .small 991 z363 :=
  z358Ok.append z359Ok
def z364 : Cubes := z360.append 1208 z339
theorem z364Ok : Cover pMidSeven .small 1220 z364 :=
  z360Ok.append z339Ok
def z365 : Cubes := z361.append 1821 z362
theorem z365Ok : Cover pMidSeven .small 2519 z365 :=
  z361Ok.append z362Ok
def z366 : Cubes := z363.append 991 z364
theorem z366Ok : Cover pMidSeven .small 2211 z366 :=
  z363Ok.append z364Ok
def z367 : Cubes := z365.append 2519 z366
theorem z367Ok : Cover pMidSeven .small 4730 z367 :=
  z365Ok.append z366Ok
def z368 : Cubes := (q20xInput.drop 169)
theorem z368Ok : Cover pMidSeven .small 87 z368 :=
  (q20xDone.slice (a:=169) (m:=87) (by decide +kernel)).cover
def z369 : Cubes := q21xInput
theorem z369Ok : Cover pMidSeven .small 256 z369 :=
  q21xDone.cover
def z370 : Cubes := q22xInput
theorem z370Ok : Cover pMidSeven .small 256 z370 :=
  q22xDone.cover
def z371 : Cubes := (q23xInput.drop 0)
theorem z371Ok : Cover pMidSeven .small 151 z371 :=
  (q23xDone.slice (a:=0) (m:=151) (by decide +kernel)).cover
def z372 : Cubes := (q57xInput.drop 23)
theorem z372Ok : Cover pMidSeven .small 233 z372 :=
  (q57xDone.slice (a:=23) (m:=233) (by decide +kernel)).cover
def z373 : Cubes := (q58xInput.drop 0)
theorem z373Ok : Cover pMidSeven .small 119 z373 :=
  (q58xDone.slice (a:=0) (m:=119) (by decide +kernel)).cover
def z374 : Cubes := (q65xInput.drop 31)
theorem z374Ok : Cover pMidSeven .small 225 z374 :=
  (q65xDone.slice (a:=31) (m:=225) (by decide +kernel)).cover
def z375 : Cubes := q66xInput
theorem z375Ok : Cover pMidSeven .small 256 z375 :=
  q66xDone.cover
def z376 : Cubes := q67xInput
theorem z376Ok : Cover pMidSeven .small 256 z376 :=
  q67xDone.cover
def z377 : Cubes := (q68xInput.drop 0)
theorem z377Ok : Cover pMidSeven .small 9 z377 :=
  (q68xDone.slice (a:=0) (m:=9) (by decide +kernel)).cover
def z378 : Cubes := (q77xInput.drop 118)
theorem z378Ok : Cover pMidSeven .small 70 z378 :=
  (q77xDone.slice (a:=118) (m:=70) (by decide +kernel)).cover
def z379 : Cubes := (q80xInput.drop 140)
theorem z379Ok : Cover pMidSeven .small 70 z379 :=
  (q80xDone.slice (a:=140) (m:=70) (by decide +kernel)).cover
def z380 : Cubes := (q83xInput.drop 8)
theorem z380Ok : Cover pMidSeven .small 19 z380 :=
  (q83xDone.slice (a:=8) (m:=19) (by decide +kernel)).cover
def z381 : Cubes := (q84xInput.drop 14)
theorem z381Ok : Cover pMidSeven .small 1 z381 :=
  (q84xDone.slice (a:=14) (m:=1) (by decide +kernel)).cover
def z382 : Cubes := (q85xInput.drop 7)
theorem z382Ok : Cover pMidSeven .small 3 z382 :=
  (q85xDone.slice (a:=7) (m:=3) (by decide +kernel)).cover
def z383 : Cubes := (q86xInput.drop 4)
theorem z383Ok : Cover pMidSeven .small 3 z383 :=
  (q86xDone.slice (a:=4) (m:=3) (by decide +kernel)).cover
def z384 : Cubes := (q87xInput.drop 2)
theorem z384Ok : Cover pMidSeven .small 4 z384 :=
  (q87xDone.slice (a:=2) (m:=4) (by decide +kernel)).cover
def z385 : Cubes := (q90xInput.drop 0)
theorem z385Ok : Cover pMidSeven .small 1 z385 :=
  (q90xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z386 : Cubes := (q97xInput.drop 211)
theorem z386Ok : Cover pMidSeven .small 301 z386 :=
  (q97xDone.slice (offset:=211) (m:=301) (by decide +kernel)).apply (z367Ok.routeTo (v:=(q97xLeft.drop 211)) (code:=0x0b00014a0d180afd10950afc01480afb0af9109310910af801450141014010900af6013d013b03b60af30af20af10aef0137108b1089012e0d150d140f220f2109cb012901280ae4011b01110f070f0603ab099009090908090608fe0ada0ad80104010100fe00fc08fc00f900f700f40acf00f008fa08f908f800e800e600e400e000de00d800d400d200ce00cc0d0200cb00c9098f00c708f408f20ecf08f10ab900b800b600b10aae00a40cef009f009a08e4008e08df008b0089008708dc08db0ce2007c08da0aa100730aa00063005c005a08d00cce08cd0a97098b08c608c308c008be08bc08bb005108b908b508b10a8d004c0a8a08a90a840045003e003d08a408a3003900370cb6003600350a7b002f08a0089f0cb2089c0cb1089a0898089208900981088c088a088808860883087f0cad08780876086e086b08650861085d085b08580854084f0df40caa00230ca600200ca10c9e001d0a5f0c9a084508440841083f083e0012083d000c0a490c8a0c8708330831082f082d0976081e081c0a4408160811080f0809080007fe07fc07fa07f30a3c07f10a370dd20a33000207ec09d807e607e307e107df07db07d607ce096e07c607bf07b90dc409c807b80dc009c609d309c509cf09c107b6096707b507b307a70a1907a3079c0c580a130a12079207900a100c550c53078b07880786078107790776077307710770076e095e076a0768076607630761075f075b0758075707550750074e105c105b105a074909df09e3074607440a020a010739073809bf09e409bd09b909b709b509b3095b09f309f209aa09a809a509a309a1099f099d099b) (by decide +kernel) (by decide +kernel)) (z367Ok.routeTo (v:=(q97xRight.drop 211)) (code:=0x10bb014b10ba040b10b9017901780d170afa1094109201470146014201770af7013f013e013c0af5108f108e108d0af00138108c108a012f0d290d280b1e09de09cc016a0169011f011c011209dc09920ae1090a0f05108410810adb0ee60ad90105010200ff00fd00fb00fa00f8012d00f200f108fb0ace0ac600e900e700e500e100df00d900d500d300cf00cd0d03011a00ca0d0100c80ed008f310690cfc00c200b900b700b200ac00a508ee00a0009b1066008f008d008c008a00880aa510640ce3007d0e8500790074006f0064005d005b08d108cf08ce08cc08cb08c708c408c108bf08bd0085008408ba08b60e4f00670066004a0e130047004600570056003c003b003a00380055005400530031003008a1002d089d08ca089b08c50899089308910caf088d088b0889088708840880087a08790877086f08b208660862085e085c085908550cac0df50cb70044002200210de50de1001e001c0a5c0846001b0a560840001800130c8f000d000a0a480c88083408320830082e0c86081f081d0818081708120810080a080107ff07fd07fb07f4000607f20c800a340005000307ed000007e707e407e207e007dc07d707cf0dc707c707c00c790dc509d90a220dc109c709d409d109d009cd07c40c5f07bb07b407a80a1a07a4079d0c5907950794079307910a110c56078d078c078907870782077a0777077407720a09076f076d0a0707690767076407620760075c075e075d075a0751074f074d074c074b074a09e0074807470745073f073e0db709e109c00c4c09be09ba09b809b609b409b209ad09ac09ab09a909a609a409a209a0099e099c) (by decide +kernel) (by decide +kernel))
def z387 : Cubes := q98xInput
theorem z387Ok : Cover pMidSeven .small 512 z387 :=
  q98xDone.apply (z367Ok.routeTo (v:=q98xLeft) (code:=0x0be202c802c70bdf02c10d9b06900d99068c0d960d940d920d900d8f0d8d0d8906760672066f0669066706650fe911f811f611f40d860d8511f211f006540650064d0d8111ed11eb094c0d800fe309480fe10641064011e70fdf0d7f0d7e0fdd0bc711e50fda11e311e111df11dd0fd911da02b60d7b0d7a11d702b211cf02ac0d7511cc02a70bbd0fd711c811c702a302a1029a029511c30291028b062f062e0d730d720d71062b0d6f11bd0d6e060e060a11bb05f211b905ec05ea11b805e60d6d05e205d205d005ce05ca05bd0d6c0d6a0d6905b605b50d670d65028205a6094505a40d640d630d620d6011b411b3094411b20fd511b10943059c11ae11ac0d5f0d5d027e0d5c059611aa0d590d57027b11a511a40277027502730d560d550271119d026e0fd3119b0fd2119a119911970fd0119511930b911191118f026502640260118e025d025c025a02570255118c025009400fce0fcd0d5411831181117f117e0fcb117b117911771175024a0247117302430241023f0b8a0fc902350d53058e1171058b116f0582057e116e116c057a022c0573055d116a055405520545053a05340531052605240522051c0514051205100d4f11690d4c11680b8011670b7d0b7b04f704f504f40220021a04e9116311610d4a0d48021504e3093e093d0fc704e2093c0fc5093b04de115604dd1154115211500d46114e0211114a1148114711451144020d020b11421140093904d8113d113b11391137113511330b6e093804d50d441130112e112c112a112811241122111e0b6c093704d3111b0fc31117111511131111110f02040b69020001ff0d410fc0110d01f70b6301f201ed0fbe0fbc0fb90fb70fb50fb4110b0fb30b61093511080fb00fae0fac0faa0d3f0b5e0fa901e601e40fa50fa40fa30b5901e001dc01d9110701d611060b5501d301d104c604c2110404bc04bb04b304ab04a711020499110001cb049401c901c701c401c0048e048101ba047e0d3c047d046b10fd0454045201b4093304490d390932093110fa044510f710f510f310f110ef10ee01ae044410eb10e910e710e510e310e110e0092a0f9f092910d80f9c0f9a0f98092810d70f940f910f8f0f8a0f850f830f810f800b340b330f7e0f7c0f7a0f790b320f6d0f6b10d110d00d3401a30b2f0f6910ce0d320d300d2f10cc0b2d019f10ca019c01990b29043f043c043404320424041410c210c010be0188040d018510bc0180017c01730d27016c092003fa10b60b1603eb0b1303d810b503d710b410b310b20b1210af091d0f5d0f5c091a0f5a0f590f5809190f540f520f5009180b100f4b0d230d220d210d200917091610ac0f480f4710ab10aa0b0d10a90b0c10a70f4510a510a30f4410a10b090b08015f01590155091209100b04109a10990f310b01014f014e03cb) (by decide +kernel) (by decide +kernel)) (z367Ok.routeTo (v:=q98xRight) (code:=0x02ca02c90be10be002c20feb11fe0d9a0d980d970d950d930d9111fc0d8e0d8a0677067302be066a066806660fea11f911f711f50d870fe811f311f1065506510d830fe711ee11ec06480fe60fe406460fe2064211e911e80fe00fde11e60d7d063c0fdc0fdb11e411e211e011de11dc11db02b70d7c11d911d802b311d002ad0d7611cd02a811cb11ca11c902a602a402a2029b029611c40292028c068e11fd0d8c0d8b11fb11be0d7011fa0d880670060b11bc05f311ba05ed05eb11ef05e70d8405e3064e05d105cf05cb05be0d820d6b11b711b611b50d680d66028305a7063806370d790d7811d60d6111d511d4059f0fd811d311d2028111b011af11ad0d770d5e02b011ab05970d5b0d5a0d5811a811c60fd40278027602740d7411c50299119e0298119c026d11c211c111c011980fd1119611940290119211900266028f0261025f025e028e025b02580256118d0251024f0fcf118a11851184118211800fcc117d117c117a11781176024b024811740244024202400fca1172023611bf06320d52058c11700583057f0d51116d022f022d0574055e116b055505530546053b05350532052705250523051d0515051305110d500d4e0d4d0d4b05070b7e1166116504f804f602240221021b04ea1164116211600d4904e4115f0252024e0fc8115d115a0fc60b711158115711550fc4115311510d47114f0212114b114902101146020f020e020c1143114104d9113f113e113c113a11381136113404d704d611320d451131112f112d112b112911251123111f020904d4111d111c111a1118111611141112111002050202020102380d420fc1110e01f801f401f301ee0fbf0fbd0fba0fb80fb6110c0b62110a01ec11090fb20fb10faf0fad0fab0d400b5f0b5d01e701e50fa60b5a0d3e01e201e101dd01da01d801d70b5601d501d401d204c704c3110504bd01d004b404ac04a81103049a110101cc049501ca01c801c501c1048f048201bb0b4c0d3d0b4b046c10fe01b6045301b509340d3b0d3a04480b4310fb10f910f810f610f410f210f00b3b01af10ed10ec10ea10e810e610e410e20b3a10d90fa00b390f9e0f9d0f9b0f990f970f960f950f920f900f8b0f860f840f820b3601aa01a90f7f0f7d0f7b10d601a70f6e0f6c10d20b310d3501a410cf0f6a0f680d330d3110cd01a201a101a010cb019d019a01960440043d043504330425041510c310c110bf01890187018610bd0181017d01740171016d09210b4610fc044b0b1503e910df10de10dd0fa110dc10db10b110b009230f760f7510d30f740f730f7210ae0f550f530f5110c910c80f670d2e0d2d0d2c0d2b10ad0b0f0f4a0f4910c710c610c501940b28019310a80f4610a610a410a20b0a016101910190015a01560f39109d109c109b0f330f3201510150041d0413) (by decide +kernel) (by decide +kernel))
def z388 : Cubes := (q99xInput.drop 0)
theorem z388Ok : Cover pMidSeven .small 133 z388 :=
  (q99xDone.slice (offset:=0) (m:=133) (by decide +kernel)).apply (z367Ok.routeTo (v:=(q99xLeft.drop 0)) (code:=0x038c03890db50db303771263036c036a125f125a036503630361035f035a035803560352034e12581049104810461042103f103d03450344070310361250124e034206fc06fb06f91249124712451243033e06f406f30338033503331028032b03290326031f031d031b1026031912391238123712310312122c122a030e030c10231021101f101e101c06eb101a101910170daa10150da90da70da506d7101210100da306d006ce06c806c6100e100c100b100906c31007100506c006be12261224095806bc1221121f121d121b06b51004100206ac02f902f60fff121902ef12160ffa0954121109530ff70ff5120b0ff40fef12060fed0fec0d9c02d91204120111ff02ce02cc0be3) (by decide +kernel) (by decide +kernel)) (z367Ok.routeTo (v:=(q99xRight.drop 0)) (code:=0x038f038a12790db403781264036d036b1260125b0366036403620360035b035903570353034f1259104a0db2104710431040103e0720070412530db11251124f036806fd124d124b124a124812461244036706f5033c0339033603341242032c034b03270320031e031c1027031a123a03180daf12320313122d122b030f030d1024102210200dae101d0dad101b0dac10180dab101610140da80da606d8101310110da406d106cf122906c7100f100d0da2100a06c41008100606c106bf1227122506bd122312221220121e121c06b60da11003030302fa02f71000121a02f01217121306a2121206a00da00ff6120c0d9f0ff012070fee0d9e0d9d02da12051202120002cf02cd02cb) (by decide +kernel) (by decide +kernel))
def z389 : Cubes := (q110xInput.drop 11)
theorem z389Ok : Cover pMidSeven .small 501 z389 :=
  (q110xDone.slice (offset:=11) (m:=501) (by decide +kernel)).apply (z367Ok.routeTo (v:=(q110xLeft.drop 11)) (code:=0x0aea0ae9012601250f1d0f1b0124012301210f1801200ae5011d0d0e0d0d0f150f140f120f100f0e0f0d01190f0a01170116011401130ae3090c0f040ae00f030f020efe0efc0efa0ef80ef60adf107f0ade0ef2010b107e010a0ef10eef0eee107c0eec0eea0ee80adc107a0ee40ee30ee10edf107810770ad40ad20ad1107400f50acc0acb1072107100ee0ac70ac40ac300ea00e200dc00da0ac20ac100d6106d0ede00d10abd00d00abb106b0edc0edb0ed90ed70ed50ed30aba0ed100c600c40ecd0ecb0cfd0ec80ec60ec40ec200c30ab810680ebf0ebd00c100c000bf00be0eba0eb800bd0ab500bb00ba0eb40eb20eb00eae0eac00b500b40eaa0ea910670ea60ea40ea20ea00e9e00b30ab30e9a0e9800af0ab100ae0aaf00ab0e9400a900a800a608ec08eb08ea08e80e930cec00a1009d009c0aab0aaa0e910e900097009600950cea08e00aa70aa60092009000860ce80e8d0e8b0e890e8710650ce500820080007e0e830e820e800e7f0ce10e7d0e7c0e7a0e780e760e750e74007b0aa20e720e710e6f0e6d0e6b0e690cdb0e660e64007a0e610e5f0e5d0e5b0e590e5700780e54007600750e51007100700e4d0e4c0e4a0e480cd40e450e430a9f006d006b006a0e3f006800650a9d0cd20e3b0060005f005e0a9a0e3a0a980cd0005808d208c80ccd0a960a9508c20a9408b708b30e380ccc0a930e370e350e330e320a910e310e2f0e2e0e2c0e2b0e2900500e270e260cc80e230e210e1f0a900a8e0e1d0e1b0e19004e004d004b0e170e150e110e100e0e0e0c0e0a0cbd0cbc0e070a880cbb0a8710600a8500430a830e03004100400e020a800a7e0a7d0cb50dff00330032002e0dfe0a790a780a770dfb002a002900270025089608940df9088f0a730a72088e08850a700881087d087c087b0874087208710870086c086908670863085f0a6e085608530df80df70df60df20df10def0ded0a6c0dea00240de90de80ca50de70ca30a6a0a680ca20de4084a0a650a640c9d0c9b0a5d0a5b0c980de00a590a57001908420a550a54001600150c960c940a510c910a4f0c9000110ddc083a0ddb0a4c0a4b0dd800100837000e000b0c8c00080a4709db0835082b08290827082508230822105e0820081a0819080c0807080408020c8307f807f60dd30a3507ef0dcd00010a2b0c7a0a290dcb0c7709d709d609d5097007e80c7407dd07d90a2807d207d007cd0a2507ca07c807c507c307c10c6b07bc07ba0c690a200c650c630a1f0a1e09c207b70c60096507b107af07ad0dbe0c5c07ac07aa07a907a607a107a0079e079a0799078f0db90a0e0783077e077b0a0c0a0b0775076b0a060a050753073c073a09fd09fb09bb09fa09f8073609f009ee09ed09eb09e909e709a7) (by decide +kernel) (by decide +kernel)) (z367Ok.routeTo (v:=(q110xRight.drop 11)) (code:=0x0127090e0ae80ae70f1e0f1c0f1a0f1901220d0f0ae60f17011e1087090d0f160d0c0f130f110f0f10860f0c0f0b01180d0b011510850f090991039d0907108310820eff0efd0efb0ef90ef710800ef50ef40ef30add0903090209010ef0090008ff0eed0eeb0ee9107b0ee70ee508fd0ee20ee010790ad60ad50ad3107610750ad00acd00ef10730aca0ac90ac80ac500ed00eb00e300dd00db1070106f00d7106e0ac00abf0abe0abc106c08f60edd08f50eda0ed80ed60ed40ed20d00106a00c50ece0ecc0eca0ec90ec70ec50ec30ec10cf70cf60ec00ebe0ab70ab60cf50ebc0ebb0eb90cf40eb700bc0eb60eb50eb30eb10eaf0ead0ab40eab08f008ef0ea80ea70ea50ea30ea10e9f0e9d0e9c0e9b0e990ab20e970ab00e960e950cf100aa0cf000a708ed098e0aad08e908e7098d08e6009e08e50aac00990e920ceb00980aa908e308e208e10aa800940093009108de0ce90e8e0e8c0e8a0e880aa40e8600830081007f0e8408d90e81106308d80e7e08d70e7b0e790e7710620cde0aa30e7308d608d50e700e6e0e6c0e6a0e680e670e650e630e620e600e5e0e5c0e5a0e580e560e5500770e530e5200720e500e4e08d40e4b0e490e470e460e440e42006e006c0e410e400cd30a9e0e3e0e3d0e3c00610a9c0a9b0cd108d30a990e3900590ccf08c9098a098909880987098608b808b408b008af08ae08ad0e360e3408ac0a9208ab0e300ccb0e2d0cca0e2a0cc90e2808aa0e250e240e220e200cc50a8f0e1e0e1c0e1a0a8b0cc00e180cbf0e160e1208a80e0f0e0d0e0b0cbe0e090e080e060e0510610cba0a8608a700420e040a8208a60a8108a50a7f003f0e010e0000340a7c08a2089e0a7a002c0dfd0dfc002b0a7600280a750897089509820a74105f0cb009800a71097f0882087e0cae097e087508730a6f097d086d086a086808640860085a08570a6d0852085108500df30cab0df00dee0dec0deb0ca80ca70a6b084e0ca4084d084c0a690de60a67084b0a6608490a600c9c0a5e08480c9908470a5a0a58001a08430ddf0c9700170a530dde0c950c930c920a500ddd0a4e083c083b0a4d0dda0c8e0dd908390838000f0c8d0a4a00090dd600070836082c082a082808260824097508210a46081b0a45080d0808080508030c8407f90a4007f50a3607f00dce0a2d0a2c07ee07eb0dcc0dca0dc90c760c75097107e907e507de07da0c7207d30a270a2607cc07cb07c90a240a2307c2105d07bd0c6a0dc20a210c660c640c620dbf09c309690968096607b207b007ae0c5e0c5d0a1c07ab0a1b0a1807a20a17079f079b0a160a0f096007850784077f077c0a0d07780a0a0a08076507560754073d073b09fe09fc09bc09e209f9073709f109ef0db609ec09ea09e809e5) (by decide +kernel) (by decide +kernel))
def z390 : Cubes := (q111xInput.drop 0)
theorem z390Ok : Cover pMidSeven .small 186 z390 :=
  (q111xDone.slice (offset:=0) (m:=186) (by decide +kernel)).apply (z367Ok.routeTo (v:=(q111xLeft.drop 0)) (code:=0x038b0388105707301276127412721055037d0c2d10531051072b0c28104f104d1265072412610350104b10440713103b10391037125210341032103006fe102e102c102a032d0315123512330c070c0506de122806bb06b2030102f402f202ea02e802e502e30ff80bef0bee1210120e0beb0ff30ff1069702d3068806620bd206490bcb063f06390bc20bc111ce0fd606350bb8060405b90ba30ba10ba0027f05950b9c0b97027902690253024d023d023b0585050c05090222021e021c0218021604eb0b7804e5115904df04dc020a11190b680b670b6601fa01ef01e90fa80fa701b1092e044204410f930b380f8d01ad0b3701ac0f880f8701ab01a810d510d40f7001a601a5019b019710c40192018201720b1d0b1c016f016e0b1b0b1a0168091e0f5b0f560f4e0f4c0b0e0f4201600f400f3e109f0f3b015e015c015b0158015709130f370f350f340b05109710960f2f0f2d0f2b0f290f270b030f24015301520133013101300aec012b09c90aeb0f1f) (by decide +kernel) (by decide +kernel)) (z367Ok.routeTo (v:=(q111xRight.drop 0)) (code:=0x0c3c0c3b10580c390c351275127310560c30072e105410520c2b0c291050104e12660c2512620c22104c10450c1e103c103a10380c191035103310310c16102f102d102b032e03161236123406e806e10c040bff09570bf70bf502f502f302eb02e902e602e40ff906a1069f0bec120f120d0bea0ff20be70be40bda094f0660094d06450bc90bc302af02ae0bbf029c0636062c0bb10ba705a305a1059e0b9d09420594027a09410b9202540b8c023e023c0b860b830b820223021f021d02190217093f04e804e604e0093a0b6f0b6d0b6b01fd01fc01fb0b6501f00b600b5b01e30930092f092d092c092709260f8e0d360f8c09250f8909240b350f780f7709220f710f6f0b300b2b0b2a0f660b270b2009950f620f6101700f600f5f0f5e0b190993091b0f570f4f0f4d09150f4310a00f410f3f0f3d0f3c0f3a015d0b070b06109e09140f380f3603d3091110980f30090f0f2e0f2c0f2a0f280f260f2501540b020aee01320aed091f03b109ca10880f20) (by decide +kernel) (by decide +kernel))
def z391 : Cubes := (q121xInput.drop 167)
theorem z391Ok : Cover pMidSeven .small 330 z391 :=
  (q121xDone.slice (offset:=167) (m:=330) (by decide +kernel)).apply (z367Ok.routeTo (v:=(q121xLeft.drop 167)) (code:=0x073112780c37038203800c33037f126f0c31037b037a072c072a126c126a0725126912670723125d0c23035d0db0071b071a071710410c1d070f0c1b12571256125407020700124c06f810290331032f0c120c11123e123c032803250c0e0323122f0c0c102506ed0c0906e906e506db06d50bfd06ba0bfa06b806b306af100102f10ffe0ffd0bf30ffc0ffb02e712140bf106a3069d02dd12090be90be802d70be502c602c30bdc068b06870bd806820681067d067a067406630bd3065f065b065a06520bce064b0fe511ea0bcc0bca063e0bc602b802b50bc002ab02a902a0029e0297029406340bb70bb606220bb4061c0617060c06090bb005f005e405db05c705ba05b40ba40ba20b9f059a0b9b05920b9911a911a611a2027211a111a00b93026f026b026702630259118b11881186024602390237058d058a057d05750550054a052f050004f1115e0b76115b0b740b720213114c1126112002060fc201f901f50fbb01ea01e801de04d104ba04b504ae04a5049c049204780471045b04570b440b410b3f0b3c10da0d37019e042e04290410040e01760b1f03fb03f903ea0b110d240d1e0d1c0d1a03c903c80f230d120d100ae20f010f000d090d070d060d04010601000cfe0cfa0cf80cf20ced0e8f0ce60ce40cdf0cdc0cd90cd70cd50cc60cc30cc1004f0e140a89004900480cb30dfa0ca90ca00a630de3001f0c9f00140dd70c8b0c890dd5081408130dd4080e080b080607f70a3f0a3d0a3a0a3800040c7e0dd10c7c0a300dcf0a2e09da0c780c7307d507d407d10dc60c6e0c6d07be0dc30c6809d209c409ce07a50dbc0c5a0dbb0dba079807970796078e0c52078a0c500780077d076c07430742074107400c4910590c480c460db80735073409b109b009af09ae0c420c400c3e09e60c3d) (by decide +kernel) (by decide +kernel)) (z367Ok.routeTo (v:=(q121xRight.drop 167)) (code:=0x0c3a0c3812770c360c3412710c321270126e0c2f0c2e0c2c0c2a126d126b0c270c2612680c24125e125c035e071e0c210c200c1f034607100c1c070607050c1a12550c180c1706fa0c15099a0c140c1312411240123f123d0c100c0f123b0c0d1230122e030a0c0a06ec0c080c060c020c0106c20bfb06b90bf90bf80bf602f80bf402ee0956121802ec09550bf2121506a40bf00bed02de120a120806980be612030bde0bdd06910bdb0bd906830bd70bd6067e0bd50675095006610bd10bd00bcf0653094e0bcd094b094a094906430bc8063b0bc50bc411d10bbe02aa0bbc029f0bbb0bba0bb9062906230bb5061d0bb30618060d0bb205f10baf0bac05dc0baa0ba80ba605a805a2059d0b9e05930b9a027c0b9811a711a30b960b950b94119f0270026c0b900b8f0b8e0b8d118911870b8b023a0b890b880b870b8405760551054b05300b7c0b7a02140b77115c0b750b730b70114d112711210b6a01fe0b6401f6093601eb0b5c0b5804d20b5304b604af04a60b510b4e047904720b480b4704470b420b400b3d092b0d380b2c042f042a0b240b220d2a017503fc0b170b14091c0d250d1f0d1d0d1b03ca0aff012a0d130d1109dd090509040d0a0d08107d0d050ad703930cff0cfb0cf90cf30cee08dd0ce7098c0ce00cdd0cda0cd80cd60cc70cc40cc20a8c098509840cb90cb80cb40983097c097b097a0a620de20a610a52097909780977097408150a4309730c850a420a410c820c810a3e0a3b0a390a320c7f0a310c7d0c7b0dd00a2f0a2a0972096f0c710dc80c700c6f096d096c0c6c096b096a0c670c610a1d0c5b0dbd0964096309620c570a150a140c5409610c51095f0c4f0c4e0c4d0a040a030c4b0c4a0a00095d09ff0c47095c0c450c4409f709f609f509f40c430c410c3f095a0959) (by decide +kernel) (by decide +kernel))
def z392 : Cubes := (q132xInput.drop 12)
theorem z392Ok : Cover pMidSeven .small 402 z392 :=
  (q132xDone.slice (offset:=12) (m:=402) (by decide +kernel)).apply (z367Ok.routeTo (v:=(q132xLeft.drop 12)) (code:=0x0387038603830381037e037c03790726036e072203690721035c035503540351034d034c034a07070701034306ff03410340033f06f7033d06f6033703320330032a0324032203210317031406f20311031006c90bfe06c503050bfc030406b706b406b106b006ae06ad06ab030202fb02ed06a502e2069e02e1069c02e002df069b069a069902dc02db0696069502d802d602d502d402d202d102d002c502c402c002bf069409510bd40664065e065d065c0659065806570656064f0647064402b9063d063a02b402b102a5029d0293028d063306310630028a0289094605e905e80bae05e50bad05e10bab05e005df05de05dd05da05d905d805d705d605d505d405d305cd05cc05c905c805c605c505c405c305c205c105c005bf05a505a0059b0280027d05990598026a0268026205910590024c0249024502340233058f0589058805870586023202310230058405810b850580057c057b0579022e022b022a0533052e052d052c052b052a0529052805210520051f051e051b051a051905180517051604ec0b7904e704e104db04da0d4302080207020301f101df01db0b5704d004cf04ce04cd04cc04cb04ca04c904c804c504c404c10b5404c004bf04be04b904b804b701cf04b20b5204b104b004ad04aa04a904a404a304a204a104a001ce049f049e049d01cd049b0b500b4f049804970496049301c601c3049101c204900fa210ff0b4d044a0b4504460b3e01b004430b2e01980195043e043b043a043904380437043604310430042d0b260b25042c042b04280427018f04260423042204210420041f041e018e018d041c041b041a041904180417041604120411018c018b040f0b230b21018a01840183017f017e040c017b017a0f650f6410b810b70f63016b040703d603d501620b0b03d40d1903d203d103d003cf03ce03cd03cc03c703c603c50afe03c4014d03c303c203c1014c03c003bf03be01490144014303bd03bc03bb03ba03b903b8013a013903b70af403b503b401360135013403b303b2012c0d160f08010c039c039b0109039a039903980397010801070396039503940103039200f600f3039100ec039008f700b000ad00690062002607d80752) (by decide +kernel) (by decide +kernel)) (z367Ok.routeTo (v:=(q132xRight.drop 12)) (code:=0x038e038d0733073203850384072f072d0372072903710728037603750374037307270370036f071d07190718071607150714070e070d0709070803490348071f071c071203470711033b033a070c070b070a06f106ef0c0b06ee06ea06da06d906d60c0006d406d306d206cd06cc030b06aa06f0030906e706e606e4030806e306e206e006df030706dd06dc0c030306030006a906a806a702ff02fe06a602fd02fc06cb06ca0952069306920686068506840680067f067c067b0671068f068d068a0689064c02bd02bc02bb02ba064a06790678066e066d066c066b0947062806270626062506240620061f061e061b061a06190616061506140613061206110610060f0602060105fd05fc05fb05fa05f905f805f705f605f505f4062d05bc0ba905bb05b805b7062a05b3028705b205b105b005af05ae05ad02860285062106080607060606050288060305ac05ab060005ff05fe05ef05ee0ba505aa028405a90577057205710570056f056e056d056c0566056505640563053d053c05390538053705360578050f050e050d050b050a0b810508022902280227022602250b7f056b056a056905680567056205610560055f055c055b055a05590558055705560506050505040503054f054e054d054c05490548054705440543054205410540053f053e0502050104ff04fe04fd04fc04fb04fa04f904f304f204f004ef04ee04ed01bd01bf09990480047f047c0b4a047b047a0b4901b901b8048d048c048b048a04890488048704860485047704760475047404730470046f046e046d046a0469046804670466046504640463046204610460045f045e04840483045d045c01b7045a045904580456045504510450044f044e044d01b3044c01bc099601be0998099701b2040a0406040501660b1804040d26040304020401040003ff03fe03fd03f803f703f603f503f403f303f203f103f003ef03ee03ed03ec016503e803e703e603e503e403e303e203e103e003df03de03dd03dc03db016403da03d904090408016301670994011003b003af03ae03ad03ac03aa03a903a803a703a603a503a403a303a2010f03a103a0039f039e090b010e010d00a300a2005207ea0759) (by decide +kernel) (by decide +kernel))
def z393 : Cubes := z368.append 87 z369
theorem z393Ok : Cover pMidSeven .small 343 z393 :=
  z368Ok.append z369Ok
def z394 : Cubes := z370.append 256 z371
theorem z394Ok : Cover pMidSeven .small 407 z394 :=
  z370Ok.append z371Ok
def z395 : Cubes := z372.append 233 z373
theorem z395Ok : Cover pMidSeven .small 352 z395 :=
  z372Ok.append z373Ok
def z396 : Cubes := z374.append 225 z375
theorem z396Ok : Cover pMidSeven .small 481 z396 :=
  z374Ok.append z375Ok
def z397 : Cubes := z376.append 256 z377
theorem z397Ok : Cover pMidSeven .small 265 z397 :=
  z376Ok.append z377Ok
def z398 : Cubes := z378.append 70 z379
theorem z398Ok : Cover pMidSeven .small 140 z398 :=
  z378Ok.append z379Ok
def z399 : Cubes := z380.append 19 z381
theorem z399Ok : Cover pMidSeven .small 20 z399 :=
  z380Ok.append z381Ok
def z400 : Cubes := z382.append 3 z383
theorem z400Ok : Cover pMidSeven .small 6 z400 :=
  z382Ok.append z383Ok
def z401 : Cubes := z384.append 4 z385
theorem z401Ok : Cover pMidSeven .small 5 z401 :=
  z384Ok.append z385Ok
def z402 : Cubes := z386.append 301 z387
theorem z402Ok : Cover pMidSeven .small 813 z402 :=
  z386Ok.append z387Ok
def z403 : Cubes := z388.append 133 z389
theorem z403Ok : Cover pMidSeven .small 634 z403 :=
  z388Ok.append z389Ok
def z404 : Cubes := z390.append 186 z391
theorem z404Ok : Cover pMidSeven .small 516 z404 :=
  z390Ok.append z391Ok
def z405 : Cubes := z393.append 343 z394
theorem z405Ok : Cover pMidSeven .small 750 z405 :=
  z393Ok.append z394Ok
def z406 : Cubes := z395.append 352 z396
theorem z406Ok : Cover pMidSeven .small 833 z406 :=
  z395Ok.append z396Ok
def z407 : Cubes := z397.append 265 z398
theorem z407Ok : Cover pMidSeven .small 405 z407 :=
  z397Ok.append z398Ok
def z408 : Cubes := z399.append 20 z400
theorem z408Ok : Cover pMidSeven .small 26 z408 :=
  z399Ok.append z400Ok
def z409 : Cubes := z401.append 5 z402
theorem z409Ok : Cover pMidSeven .small 818 z409 :=
  z401Ok.append z402Ok
def z410 : Cubes := z403.append 634 z404
theorem z410Ok : Cover pMidSeven .small 1150 z410 :=
  z403Ok.append z404Ok
def z411 : Cubes := z405.append 750 z406
theorem z411Ok : Cover pMidSeven .small 1583 z411 :=
  z405Ok.append z406Ok
def z412 : Cubes := z407.append 405 z408
theorem z412Ok : Cover pMidSeven .small 431 z412 :=
  z407Ok.append z408Ok
def z413 : Cubes := z409.append 818 z410
theorem z413Ok : Cover pMidSeven .small 1968 z413 :=
  z409Ok.append z410Ok
def z414 : Cubes := z411.append 1583 z412
theorem z414Ok : Cover pMidSeven .small 2014 z414 :=
  z411Ok.append z412Ok
def z415 : Cubes := z413.append 1968 z392
theorem z415Ok : Cover pMidSeven .small 2370 z415 :=
  z413Ok.append z392Ok
def z416 : Cubes := z414.append 2014 z415
theorem z416Ok : Cover pMidSeven .small 4384 z416 :=
  z414Ok.append z415Ok
def z417 : Cubes := (q23xInput.drop 151)
theorem z417Ok : Cover pMidSeven .small 105 z417 :=
  (q23xDone.slice (a:=151) (m:=105) (by decide +kernel)).cover
def z418 : Cubes := q24xInput
theorem z418Ok : Cover pMidSeven .small 256 z418 :=
  q24xDone.cover
def z419 : Cubes := (q25xInput.drop 0)
theorem z419Ok : Cover pMidSeven .small 253 z419 :=
  (q25xDone.slice (a:=0) (m:=253) (by decide +kernel)).cover
def z420 : Cubes := (q58xInput.drop 119)
theorem z420Ok : Cover pMidSeven .small 107 z420 :=
  (q58xDone.slice (a:=119) (m:=107) (by decide +kernel)).cover
def z421 : Cubes := (q68xInput.drop 9)
theorem z421Ok : Cover pMidSeven .small 247 z421 :=
  (q68xDone.slice (a:=9) (m:=247) (by decide +kernel)).cover
def z422 : Cubes := q69xInput
theorem z422Ok : Cover pMidSeven .small 256 z422 :=
  q69xDone.cover
def z423 : Cubes := q70xInput
theorem z423Ok : Cover pMidSeven .small 256 z423 :=
  q70xDone.cover
def z424 : Cubes := (q71xInput.drop 0)
theorem z424Ok : Cover pMidSeven .small 151 z424 :=
  (q71xDone.slice (a:=0) (m:=151) (by decide +kernel)).cover
def z425 : Cubes := (q77xInput.drop 188)
theorem z425Ok : Cover pMidSeven .small 68 z425 :=
  (q77xDone.slice (a:=188) (m:=68) (by decide +kernel)).cover
def z426 : Cubes := (q78xInput.drop 0)
theorem z426Ok : Cover pMidSeven .small 20 z426 :=
  (q78xDone.slice (a:=0) (m:=20) (by decide +kernel)).cover
def z427 : Cubes := (q80xInput.drop 210)
theorem z427Ok : Cover pMidSeven .small 46 z427 :=
  (q80xDone.slice (a:=210) (m:=46) (by decide +kernel)).cover
def z428 : Cubes := (q81xInput.drop 0)
theorem z428Ok : Cover pMidSeven .small 51 z428 :=
  (q81xDone.slice (a:=0) (m:=51) (by decide +kernel)).cover
def z429 : Cubes := (q83xInput.drop 27)
theorem z429Ok : Cover pMidSeven .small 20 z429 :=
  (q83xDone.slice (a:=27) (m:=20) (by decide +kernel)).cover
def z430 : Cubes := (q84xInput.drop 15)
theorem z430Ok : Cover pMidSeven .small 6 z430 :=
  (q84xDone.slice (a:=15) (m:=6) (by decide +kernel)).cover
def z431 : Cubes := (q85xInput.drop 10)
theorem z431Ok : Cover pMidSeven .small 3 z431 :=
  (q85xDone.slice (a:=10) (m:=3) (by decide +kernel)).cover
def z432 : Cubes := (q86xInput.drop 7)
theorem z432Ok : Cover pMidSeven .small 1 z432 :=
  (q86xDone.slice (a:=7) (m:=1) (by decide +kernel)).cover
def z433 : Cubes := (q99xInput.drop 133)
theorem z433Ok : Cover pMidSeven .small 379 z433 :=
  (q99xDone.slice (offset:=133) (m:=379) (by decide +kernel)).apply (z416Ok.routeTo (v:=(q99xLeft.drop 133)) (code:=0x06730671066e066c066a066606640660065e065a06580656065406520073064c064b00710cee0649006e0cec0cea0ce806470ce50ce308b5006400620646005f08af0cd9005c0cd80cd60cd40cd206440ccf0ea10ccc0cca0cc806430cc60cc40cc20cc00cbf0e9e0cbc0cba0cb80cb60cb408aa00570cb30cb1005400520ca60f920ca208a80f910ca00c9e0c9c08a7004c08a606410640063e063c063b063906350632062a06280626062506210620061f061b061906170615089f060c0c95060b0609060806070605060306010c9205fd05fb05f905f705f505f3089e05f0089d05e805e7089c05e405e205e105e005df0045089905d705cf076905ce0c8e05ca0c8c0c8b0c8a0c8905c90c860c840c830c820c810c800c7e0c7c0c7a0c790c780e9b0c710c6e0c6c0c680c660c640e9508910c620c610c600c5f05c30c5c0c5a003a00340c580c560030002e05c205c10c540c520c500c4e00260c4c002405bf05bb05b905b7076505b005ae05ac05aa05a805a705a505a3059d059b059905980597059505930591087a058e058a0878058908770580075a0c3e05770c3b0c3a0571056f056b0c36056505630c33056105600c30055e0c2e0c2c0e920c2a0c280c270022055d055b05580c170c15055705540c110c0f0c0d0c0b0c090c080c060bfd05520e890bfb0550054e05480546054405420851052e05290bf705260bf30bef051f0e8508490514050e0e7d0e7c0e770e760be300040be10e7400000bdd07cc0bdb0bda0508050705050bd904f8083a074b04f304f00bd004eb04e904e40bc904dd04db04d904d80bc80e69074607c80bc408290bc104d104d004ce0bbf08240bbd0bbc04ca0bba0bb904c504c00bb204b904b7081c04b404b204b004ad07b307ab07a304ab04a90bae04a208140495049207a1079d0490080e048e048804840482079c079b07e10480073d0808080704790477079807960794046e046c046a04680467046604640462046107d9045c045a073c073b07fb0e560e5407d7078c073907380e4d07840b970e450b9507820780) (by decide +kernel) (by decide +kernel)) (z416Ok.routeTo (v:=(q99xRight.drop 133)) (code:=0x06740672066f066d066b066706650661065f065b065906570655065300740cf0007208b80cef064a006f0ced0ceb0ce90ce70ce60ce4006b00650063006100600cda0ea3005d005b0cd70cd50cd30cd10cd00cce0ccd0ccb0cc90cc70ea00cc50cc30cc10e9f0cbe0cbd0cbb0cb90cb70cb5005900580e9d0cb2005500530ca700510ca30050004f0ca10c9f0c9d004e004d004b06a906a8063f063d06a7063a0636069a062b0629067e067d067c067b067a061c061a06180616060e060d06630662060a065d065c06060604060205ff05fe05fc05fa05f805f605f4064f064e05ee05e9064d05e605e505e30ce000660046005e05d905d805d00ea206420cb00c8d0caf0cae0cad0cac0c880c870c850cab0caa0ca90ca80c7f0c7d0c7b0e9c0ca50ca40c720c6f0c6d0c690c670c650e96003d0c9b0c9a0c990c980c5e0c5d0c5b004a00490c590c570031002f0c55002d0e940c530c510c4f00270f90002505c005bc05ba05b8088205b105af05ad05ab05a9060005a605a4059e059c059a0c45087b0596059405920590058f058b087905d6058805810c3f087305780573087205720570056c086f05660564086b05620c320c31055f0c2f0c2d08680c2b0c29086700230c1f055c0c190c180c160c1305550c120c100c0e0c0c0c0a085a0c070bfe0e8a085608550551054f05490547054505430532052f052a0528052705210bf00520084b05180515050f0e7e00060e780be4083e00050be20bdf0001083c07cd0bdc0bf60509052305060bf404f9084604f50511051004ed04ec04ea04e504df04de04dc04da0be00bde07cb0bc607c90bc507c604d304d204e304cf04cd08250bbe04cc04cb0bbb04c904c604c104bc04ba04b804b604b504b304b104ae07b407ac07a404ac04aa081504a3049e0496049307a2079e04910498049704890485048307a0079f079a04810809047b047a08060478079907970795046f046d046b04690476047504650463047407da045d045b07fd07fc04580e570e550e52078d0b9e0b9d0e4e07850e460b960e4407830781) (by decide +kernel) (by decide +kernel))
def z434 : Cubes := q100xInput
theorem z434Ok : Cover pMidSeven .small 512 z434 :=
  q100xDone.apply (z416Ok.routeTo (v:=q100xLeft) (code:=0x024d024b0249024710da10d310d210d0023610cf023310cd0230072b0f31072910c504290228042507250f28072410be0223021e0dfe021710ba10b90204020101fd01fb01f910b610b401f201ef041904110722072110a610a2109e040904060f0d10961092040003fe071a108c071507120df101e601e510890a6e01d701ce0dee01cc01c701c50deb108201c0108101be107f107e107c107a03f501ba01b81078107301b1106f01ae01ac03f101aa03db03d9070e03d6106d106b1067070d070c070b10651063106103ca105f105d03c003bd01a601a40a290de501a30de3070907040700019e1054105309e7019a0dda0dd8019710520194019306fd018d0dd310511050018809c401830180017e104b03ae06fc10461044103d017903a9103410331031102f102d102903a4017403a2039f039d0171039a016f016d016a01681020101e016309ad0393038b038903870385037c03770372037006f706f506f406f30dcd0dcc0dca06ed0dc701580dc401520dbf014f10131012014b036406eb036206ea100f100d100b06e91009035b100210000ffe0ffc0ffa0ff80ff103540352034e0145034c034a03490141013f013d0fed01370fe7013301310fe6012d012803410124077c077b0db80db6094f0fdc0340033c033a03380334033306e806e306e206e106e006df06dc06db0db00ebb0dae0fd80dac0dab0da90da70eba0da4091b0da2091a011306d606d50d9f0d9d0d9b0d9a0d980d960eb80d940d92032506d2032203210fd40fd30fd20320031f0fce031e031d031b031a03180316031501100312030f010f030e010d010c0309010a01080107030401060104010202ff02fe0fc90fc80fc70fc50fc30fc10fc0090300ff0fbe00fd090200fb00f800f608fe08fd02fd02fc0fba0fb80fb602fb0fb200ef00ed00eb0d910d8f08f400e80fab0eb506ce07c20d8b0d8a0d880d860d840eb40d820d8100dc0d800d7e00d900d70d7d0d7b0d790d770d750d730d710d700d6e00cd0faa0eb207bc06cd06c90d6b0d690eb00eaf0d660d640d620d600d5f06c506c30d5d06c00eae06bf0d590eac0d560d540d520d5006bb06b900cb00ca00c800c600c400c30fa606b806b70fa20fa00eab08df06b606b508de0f9b08dc06b406b308d900bf00bd00bb00b900b700b506b200b200b000ae00ac00aa00a80d4e0d4c0d4a0d4900a400a00d470d450d4306b10d410f9608ce0d3b0d3a0d380d360d34009608c90093009106af0d310d2f0d2d0d2b0ea90d29008c0d270d250ea80d220ea70d1f0d1d0d170d150d1308be008500830d110d0f0d0e0d0c0d0a0d080d060d040d020f940d000cfe0cfc0f93007d0cfa0cf80cf7007a0078007506aa06a606a506a306a1069f069b069606940692068c068a068806850cf206830681067f067806760cf1) (by decide +kernel) (by decide +kernel)) (z416Ok.routeTo (v:=q100xRight) (code:=0x024e024c024a024810db02410240023c02370235023410ce023110cc10ca0e0510c6022c022904260e030f2910c010bf0224021f0dff02180216020d0205020201fe01fc01fa10b710b501f301f0042d0412072810b110c210a3109f042401ec109a10971093040103ff071b108d0df307130dfc0df0020a020001ff01d801cf01cd0a6601c801c60dec01c201c101bf01f610b310b2107d107b01ee01bb01b91079107401b2107001af01ad03f201ab03dc03da03d7106e0eeb106c106803d403d303d010661064106203cb1060105e03c103be01a701a50de70de60a280de40de20a1f0dde019f019d019c019b09e60ede0dd90198019601950dd60edb018e0dd4018b018a0189018701840181017f104c104a03ad10471045103e017a103710350ed310321030102e102a03a50175017303a0039e0172039b0170016e016b01691021101f016401620394038c038a03880386037d03780373037109a1099e0dd20dd10dce0ec70dcb0dc90dc801590dc5015309630150014e014d014c03650363101103611010100e100c035f100a1004100310010fff0ffd0ffb0ff90ff201470353034f0146034d0144014301420140013e0fee01380fe8013401320953012e0129034201250dba01210db90db7011d011c0380037f033b0339036f036e0db210150dd00dcf0fda0fd90dc30db10dc20dc10daf014a0dbd0dbc0daa0da80da60da501490da3011501140fd60da10da00d9e0d9c0eb90d990d970d950fd50d93035903230ff70ff60ff50ff40ff30fd10fd00fcf03470346031c0345031903440343031403130310013c010e013b013a030a010b0109030603050302010501030fcd0fcc0fe40fe30fe20fc60fc40fc2090e012c012b0fbf00fe00fc012a00f9012700f500f40fbd0fbc0fbb0fb90fb70fb50fb300f000ee00ec0faf0d9000ea00e90fdd0ec006cf0d8c0db50db40d890d870d850d830db3011b011a0eb30d7f00da00d800d60d7c0d7a0d780d760d740d7200d20d6f00ce07d607d507bd0d6d06ca0d6c0d6a0eb10d680d670d650d630d610fa906c606c40d5e0d5c0d5b0d5a0ead0d580d570d550d530d5106bc06ba00cc02f300c900c700c50fa80fa70fa50fa40fa30fa10f9f00c20f9e0f9d0f9c0eaa08dd00c108db08da00c000be00bc00ba00b800b600b400b300b100af00ad00ab00a90d4f0d4d0d4b0f9a00a500a10d480d460d440f980d420d3f08cf0d3c08cd0d390d370d3500970095009400920f950d320d300d2e0d2c0d2a008e008d0d280d260d240d230d210d200d1e0d180d160d140088008600840d120d100ea60d0d0d0b0d090d070d050d0300810d010cff0cfd0080007e0cfb0cf9007c007b0079007606ab0cf60cf506a406a206a0069c069706950693068d068b06890cf30ea5068406820680067906770675) (by decide +kernel) (by decide +kernel))
def z435 : Cubes := (q101xInput.drop 0)
theorem z435Ok : Cover pMidSeven .small 44 z435 :=
  (q101xDone.slice (offset:=0) (m:=44) (by decide +kernel)).apply (z416Ok.routeTo (v:=(q101xLeft.drop 0)) (code:=0x02ec0e430b9302d702bb0b85111202a902a702a402a0029c029211051104028e028902870b6911020b671101027c027702750e2010fa072f10f0043c0f5010eb025c043902570b2902530e150f4b02500f480e130e1110df) (by decide +kernel) (by decide +kernel)) (z416Ok.routeTo (v:=(q101xRight.drop 0)) (code:=0x02ed0b9402ea02d802bc0b860b8402aa02a802a502a1029d02b311060b6c028f028a02880b8311100b680f6802a302a2029e10fb026b0e1910f1026010ef10ec025d025b025810e802540e160f4c10e70f490e140e1210e0) (by decide +kernel) (by decide +kernel))
def z436 : Cubes := (q111xInput.drop 186)
theorem z436Ok : Cover pMidSeven .small 326 z436 :=
  (q111xDone.slice (offset:=186) (m:=326) (by decide +kernel)).apply (z416Ok.routeTo (v:=(q111xLeft.drop 186)) (code:=0x09d809d6019009d409d209d009cd09cc018f09c909c7018c09c509c109bf018203a11022016601600368015c015b0ecb10170ec909990997099509940990098e098c0ec8098909870985098409820980097d097b015a097709750157097209700156096c10140ec6015101260fe10ec10fdf0fde01220120011e06e609450943094106de0ebc093e093c093a093609350933092b092909270925092309210920091e09190918091609140100090500f708ff08f500e608ef00de00dd00db00d400d300d100cf08e806cc08e508e406c108d300980090008f0d3308c408c0008b008900870082007f0077069d06980690068e0668065008b60cdd08ad08ac005a005606370631062f062d0624061d08a10613061108a005f105ef05ec05ea05dc05da05d305cc089700430041003f0c700e9805c50893002905bd05b60880087f087d05a1059f058c058605840876075b057c075808740579075505740c37086e086d0c3408690e900e8e08630020001f0559001b085d00160015085900130011000d000a0e8b054c054a0540053e053c053b08540853053605330530052b0524084e051d051b0e830e820beb051608450e810e800e7f050a0e7a0e79000307cf07ce0503050104ff04fd083b04fa04f708390bd70bd608360e710e7004e704e60e6f04e20e6d0832083104d50e6b07ca082d082c07ba082b07c70bc30bc207c507c408270823074304be08210e650e630e620bb10e5f081d07b707b507b107af07ad07a907a707a50bb008180e5d081604a604a4049f0e5904990ba90810048d07df047e047c045f07dd0802080007fe07dc0456045407f90452045007f70ba20e500ba007f607f40790078e07e2078b078a07880e4b07860e4907eb0e470b9a0b9807e907e7077e07e507e3) (by decide +kernel) (by decide +kernel)) (z416Ok.routeTo (v:=(q111xRight.drop 186)) (code:=0x09d909d70eda09d509d309d109ce0ed909cb09ca09c809c60ed8104f09c009be0a35102309ae016106fb015d06fa099d0eca099b099a0998099610160991098f098d06f206ef0988098606ee09830981097e097c097909780976097409730971096e096d096b0964096209aa101d0fe0101c101b09510950011f06e7094609440942094006dd093f093d093b093706d80934092c092a09280926092409220fd7091f06d406d309170915090909060901090008f600e707c308ee08ed08ec00d508eb08ea00d008e908e606cb06c806c206b008ca08c708c606ae08c506ac08bf008a08bd08bc08bb08ba069e06990691068f0669065106480cde08ae064508ab08a9063807720630062e0771061e076e06140612060f05f2076b05ed05eb05dd05db05d405cd05cb0e990894004005c805c705c605c4002a05be076405b505b4087e05a205a0058d058705850582075c057d0759057b057a07560754087005690568086c086a0c1d0e8f0e8d08610860055a001c055600170e8c055300140012000e08570752054d054b0541053f053d075005390538053705340531052c0525084f051e051c0bee0bed0bec084705130be90be7050d050b0e7b0be5083d00020e7505040502050004fe04fc04fb0e7304f6083808370f8f0e720bd404e8074a0bcf08330e6e04e104d704d60830082f082e04d407bb0bc7082a0e6807b90e6708280bc004c4074404bf04bd0bb50e640820081f0e60081e07b807b607b207b007ae07aa07a807a608190e5e08170baf04a704a504a00bac049a0813048f080d07e0047f047d046007d80f8e080107ff04590457045507fa0453045107f80ba30e510ba10e4f07db0791078f07ee07de07ed07890e4c07870e4a07ec0e480b9b0b9907ea07e8077f07e607e4) (by decide +kernel) (by decide +kernel))
def z437 : Cubes := (q112xInput.drop 0)
theorem z437Ok : Cover pMidSeven .small 194 z437 :=
  (q112xDone.slice (offset:=0) (m:=194) (by decide +kernel)).apply (z416Ok.routeTo (v:=(q112xLeft.drop 0)) (code:=0x02e802e702db02d90f8b111c0f870f8502cf0f8302c502c302c202bd11180f7f0f7c0f79111402b10b8a0b890b880b8702a6029f029b04480f6f0b790f6d11080f6a0b710284028202801100027d0f66027902760f640f6210fe0f5e0b620b610b5e0f5c10f7026902660264043f043d04370b280b260b250f470b230f450b2210e10f400b1902460f3e0b1402420b0f023d0b0c10d10238023207260add0ad70ad60f2210bc0ad10ad00f200acd0acb0ac9021b02190214021202100ac8020e0f1d020b0ac60f1b020304170413040704020aa1109110900a960a94108e01e801e70f030a870a860f010a840a830a820a7f0efe0a7e0a7b01df0a790a760a740a710a7001de108801d501d40a6a0a6901d101d00ef70a630ef50a610a5f0a5d0a5b0a5801cb01ca0ef40a5501c90a530a5101c30a5003de0a3b0a390a370a360a200a1e0ee70ee510590a1c0a1b0a160a140ee30a100a0e01a101a010570a080a0009fa0ee109f509f409f109ef09ed105509ea09e909e309e2019909e009df09dd09da) (by decide +kernel) (by decide +kernel)) (z416Ok.routeTo (v:=(q112xRight.drop 0)) (code:=0x111f111e02dc02da0f8c0f8a0f880f86111b0f8402c602c40b9002be044c0f800f7d0f7a0b8b02b202b002af02ae02ad1111110e110d07370b7a02950f6e11090b7204470285028302810f67027e0b66027a0b650f650f630f600f5f026f026e026c0f5d0b570b560b5502650b410732025602520b270f4d0b240f4610e6072e10e20f410f3f10dc0b150f3d10d50b100b0e0b0d0f3c02390b2a07270ade0ad80f230ad310bd0f21021d0ace0f1f0acc0aca021c021a021502130211020f0ac70f1e020c02090ac40ac304180ab204080aa901e90a9f07180f080a95108f0a8d07140f0407110f020a8501e401e301e20f000eff0efd0a7c0efb0a7a0a770a750a720efa0a6f0ef901d60a6b01d30ef801d20a680a650a640ef610860a600a5e0a5c108510840a570a5610830a5401c40a520ef30ef20a3d03d10a3a03c603c507050ee80a1d0ee603b007010ee40a170a150a120ee20a0f0a0b0a0a06fe0a090a0109fb09f709f60ee009f209f009ee09ec09eb0edf09e40edd0edc09e1019209de09db) (by decide +kernel) (by decide +kernel))
def z438 : Cubes := (q121xInput.drop 497)
theorem z438Ok : Cover pMidSeven .small 15 z438 :=
  (q121xDone.slice (offset:=497) (m:=15) (by decide +kernel)).apply (z416Ok.routeTo (v:=(q121xLeft.drop 497)) (code:=0x080b048a04860ba6047204710470045e0e53044f07930b9f07f00792044e) (by decide +kernel) (by decide +kernel)) (z416Ok.routeTo (v:=(q121xRight.drop 497)) (code:=0x080c080a0487073e080508040ba50803073a07f507f307f207f107ef0b9c) (by decide +kernel) (by decide +kernel))
def z439 : Cubes := (q122xInput.drop 0)
theorem z439Ok : Cover pMidSeven .small 477 z439 :=
  (q122xDone.slice (offset:=0) (m:=477) (by decide +kernel)).apply (z416Ok.routeTo (v:=(q122xLeft.drop 0)) (code:=0x0e4202d20e3e0e3d02ce02cb02ca0b8f02b902b80b8d0b8c02b602b40f7811130b82110f110c0f700e290b75110a029402930b730b6f0b6d0b6b028b02780b640274027202700b5f0b5c0e1f0b5a0b5910f802670444044210f60e1a10f510f30b3a10f20b360b340b320b300b2e0261043b10ed10e90f4a024f0b210e0e10e30e0c0b1d10de10dd024510d8024310d610d4023f023e023b023a0436043504330432022d0afc10cb0afa0af80af610c810c70af210c3042b0428022b0aec10c10ae90e020ae60ae40adb0ad90ad4022202200acf02080207020601f801f50420041f041d041c04160415040f10b010ae0ab0040c10ac10ab10a910a7040b10a410a001ed040a04050aab0403109c109b1098109403fb0aa00df703f90a980df50a920a9003f8108b0a8b0a8001e101e0108a0a7301db01da01d910870a670ded0a590a4e01bd1077107503f301b4107101b00eee0a440a4303eb03ea0eed0eec03e70a3c10690a3801a903b801a803b5105c0a270a260a2503b3105a03b10a2107020ddf0a1801a20a0c10580a060a040a0209fd09f809f30ddb0dd709dc0dd5018601850ed7104d104809bd10431041103f03ab017d103b0ed5103a10380ed409b703a7102b102810261024017803a60176016c09ac0ed00ecf036b015f0369015e06f810190367099c0992098b098a097f097a0dc0096909670155015409610960095f095e095d0ec5100710050ec40148035609590fef0feb0fe90139013601350dbb0130012f094e0ebf06e40947093909380931092f092e0dad011701160112011109110eb70fca090a0fb408fa08f800f300f200f10d8e0fad0fac06d106d008f108f007c107c007bf07be08e308e208e100a700a600a300a208d4009f08d2009e009d009c009b009a009908c808c308c10d1b0d190cf406860070006d006c006a0069006800670ea40cdf0cdc0cdb08b00c97062308a4062208a206100c940c93004800470c9105d505d205d100440c770c750c7300420c6b0c6a0c63003e003c003b00390038003700360889003500330032002c002b00280883088105b305b20e930c480c470c46087c0c440c430583057f057e087505760575056e056d056a056708650c250c230c210c200c1e00210c1b0c1a001e001d001a001900180c040c020010000f000c000b00090bfa053a0535052d052208500bf1084c0e870e86051a051905170bea05120008000708420be6083f0bd804f404f204f104ef04ee08340bce0bcc04e00bca0e6a082604c804c7082204c304c20bb304bb04af081a0e5c04a804a1049d049c049b0ba80494080f048c048b) (by decide +kernel) (by decide +kernel)) (z416Ok.routeTo (v:=(q122xRight.drop 0)) (code:=0x0b92111d0e3f0b91111a02cc11190e3311170b8e11160e31111502b502ac02ab0e300b81073607350b780b76110b0b74110707340b700b6e11030b6a0e2110ff0b6310fd10fc026d0b5d0b5b0e1e10f90b5802680b460f5507330b400b3f10f407310b3707300b350b330b310b2f0b2d0e1810ee10ea025110e50e0f0b2010e40e0d0e0b072d0b1a0b1610d910d70b130e070b120b110f3b0b0b0f340aff0f320afe0afd072c0afb072a0e040af710c9042c0af310c40af10f2c0af00aed0aeb02250ae807230ae50adc0ada0ad50ad210bb0dfd0f1c0ac510b80dfb0ac20f140ab80f130ab70ab50ab30720040e10af040d071f10ad0aae10aa10a80f0e10a510a10aad0aac071e0404071d109d0aaa10991095071c03fa0a9e07190a990a970a930a91071703f707160a810efc0a7d0a780def01dc0a6d0a6c0710070f0a620a5a10800a4c0a4a10760a490a4610720a4503f003ef03ec0a410a4003e903e80a3f03d5106a03ce0a2c0a2b0a2a070a03b40708105b0de1070703b207060a2207030a1a0a190a110a0d06ff0a070a050a0309fe09f90ddc105609e5019109cf09c309c203af104e104903ac09bc1042104009ba09b9103c03aa09b8103903a8103609b6102c09b41027102509b209b109b009af0398036d036c09a609a409a309a206f9101a06f61018099306f106f006ec0dc6096f096a0968096609650dbe03660360035e035d035c10081006035a095c0357095a0ff00fec0fea09570956095509540fe509520fdb032a06e5094806da06d90932093006d7092d091d091c09130912032403000fcb090b08fc08fb08f908f70fb10fb00fae00e500e300e100e000df07d407d307d207d107d006c706be06bd08d80f9908d708d608d50f970d4008d108d00d3e0d3d08cc08cb077906ad08c20d1c0d1a0778068708b70ce20ce108b408b308b208b107770776077507740773062c08a5077008a3076f0c96076d076c089b089a076a0c9008980c8f08960e9a0c760c7408950e970768076708920890088f088e088d088c088b088a088808870886088508840c4d076607630c4b0c4a07620c4907610760075f075e075d0c420c410c4007570c3d0c3c08710c390c380c3508660c260c240c2208640e9108620c1c0753085f085e0c14085c085b0c050c030c010c000bff08580bfc07510bf908520bf80bf5074f0bf2084d0e88074e084a0e840848074d0be808440843050c08410840074c0bd50bd308350bd20bd1074907480bcd0e6c0bcb074707450bb80bb707420bb60e660bb40e61081b074107400e5b0bad0e5a0bab0baa08120811073f0e580ba7) (by decide +kernel) (by decide +kernel))
def z440 : Cubes := (q132xInput.drop 414)
theorem z440Ok : Cover pMidSeven .small 98 z440 :=
  (q132xDone.slice (offset:=414) (m:=98) (by decide +kernel)).apply (z416Ok.routeTo (v:=(q132xLeft.drop 414)) (code:=0x01b701b601b50a480eef0a4701b303d203cf03cd03cc03c903c803c703c403c303c203bf0a240de00a230a130ddd09ff09fc09e809bb0ed6017c017b09b50ed209b3017703a3039c01670ed10165037e037b037a037909ab03760375037409a0099f0ecc0358035503510350095b034b03480ec30ec2095801230332031709100311030d030c030b0308030703030301090f0eb60101090d090c09080907090400fa02fa02f900e400e208f30d8d08f202f208e002f102f002ef02ee0670062705de0ba4) (by decide +kernel) (by decide +kernel)) (z416Ok.routeTo (v:=(q132xRight.drop 414)) (code:=0x03fc01eb01ea0f110f100ab4041403ee03ed0a3e03e603e503e403e303e203e103e003dd0a3403bc0a330a320de90de80a310a300a420a2f03bb03ba0a2e0eea0a2d03b903df03d803b70ee903b6039903970396039503920391038f038e09a909a809a70390038d0384038303820381036a0ece0ecd09a5077d0337033f033e033d03310330032f032e032d032c032b094d0ebe0329094c094b094a0ebd09490328032703360335032601190118077a02f808e702f702f602f502f408b9063406330473) (by decide +kernel) (by decide +kernel))
def z441 : Cubes := (q133xInput.drop 0)
theorem z441Ok : Cover pMidSeven .small 147 z441 :=
  (q133xDone.slice (offset:=0) (m:=147) (by decide +kernel)).apply (z416Ok.routeTo (v:=(q133xLeft.drop 0)) (code:=0x02e902d602d502d402d302d102d00f890e3c0e3b02cd02c902c802c702bf0e360e350e340f7e0e320f7b02ba02b70e2c0e2b0e2a0b770e280e270f6c0e260f6b0e2502910e240e230e220f690290028d028c027f027b0f61027302710b60026a0b3e0b3d0b3c0b3b0b390f540b380f530f520f51025f0b2c0b2b0f4f025e043a025a025904380f4e02550e100f440b1f0b1e0f430b1c0f420e0a0e090b1b0b180e080b170244022f0af90f300f2f0af50af40f2e0f2d042a022a04270aee0aea022604210f270f260ae70ae30e010ae20ae10f250ae00adf0f240e0002210f1a01f701f401f104100ab10aaf0f0f0f0a0a9d0a9c0a9b0f090df60a9a0a8f0a8e0f070df40a8c0a8a0df20f060a890a880f0501dd0a4f0a4d0ef103f60ef001bc0a4b0dea03f4) (by decide +kernel) (by decide +kernel)) (z416Ok.routeTo (v:=(q133xRight.drop 0)) (code:=0x02eb02e602e502e202e102e002df0f8d0e410e4002de02dd02e402e302c10e3a0e390e380f820e370f81044d02c00f770e2f0b800b7f0b7e0e2e0f750b7d0f740e2d044b0b7c0f720b7b0f71044a02960449029a02860f76029902980f7302970b530b520b510b500f590b4f0b4e0f580e1d0f5604430b450b440b4304410b4204400263043e0f5b04460b540f5a0b4d0b4c0f570b4b0e170e1c0b4a0b490b480e1b0b47044502620b0a0b090f380b000f370f360f350434043104300f3a0b08042304220f2b0b070b060b050f390b040b030b020b010e060aef0f2a02270f33022e042f042e0ac10aba0f180f170ac00abf0abe0abd0dfa0abc0abb0aa80aa70f0c0df80aa60f190aa50aa40aa30aa20f0b03fd0ab90f160f15041e0f12041b0ab60df9041a) (by decide +kernel) (by decide +kernel))
def z442 : Cubes := z417.append 105 z418
theorem z442Ok : Cover pMidSeven .small 361 z442 :=
  z417Ok.append z418Ok
def z443 : Cubes := z419.append 253 z420
theorem z443Ok : Cover pMidSeven .small 360 z443 :=
  z419Ok.append z420Ok
def z444 : Cubes := z421.append 247 z422
theorem z444Ok : Cover pMidSeven .small 503 z444 :=
  z421Ok.append z422Ok
def z445 : Cubes := z423.append 256 z424
theorem z445Ok : Cover pMidSeven .small 407 z445 :=
  z423Ok.append z424Ok
def z446 : Cubes := z425.append 68 z426
theorem z446Ok : Cover pMidSeven .small 88 z446 :=
  z425Ok.append z426Ok
def z447 : Cubes := z427.append 46 z428
theorem z447Ok : Cover pMidSeven .small 97 z447 :=
  z427Ok.append z428Ok
def z448 : Cubes := z429.append 20 z430
theorem z448Ok : Cover pMidSeven .small 26 z448 :=
  z429Ok.append z430Ok
def z449 : Cubes := z431.append 3 z432
theorem z449Ok : Cover pMidSeven .small 4 z449 :=
  z431Ok.append z432Ok
def z450 : Cubes := z433.append 379 z434
theorem z450Ok : Cover pMidSeven .small 891 z450 :=
  z433Ok.append z434Ok
def z451 : Cubes := z435.append 44 z436
theorem z451Ok : Cover pMidSeven .small 370 z451 :=
  z435Ok.append z436Ok
def z452 : Cubes := z437.append 194 z438
theorem z452Ok : Cover pMidSeven .small 209 z452 :=
  z437Ok.append z438Ok
def z453 : Cubes := z439.append 477 z440
theorem z453Ok : Cover pMidSeven .small 575 z453 :=
  z439Ok.append z440Ok
def z454 : Cubes := z442.append 361 z443
theorem z454Ok : Cover pMidSeven .small 721 z454 :=
  z442Ok.append z443Ok
def z455 : Cubes := z444.append 503 z445
theorem z455Ok : Cover pMidSeven .small 910 z455 :=
  z444Ok.append z445Ok
def z456 : Cubes := z446.append 88 z447
theorem z456Ok : Cover pMidSeven .small 185 z456 :=
  z446Ok.append z447Ok
def z457 : Cubes := z448.append 26 z449
theorem z457Ok : Cover pMidSeven .small 30 z457 :=
  z448Ok.append z449Ok
def z458 : Cubes := z450.append 891 z451
theorem z458Ok : Cover pMidSeven .small 1261 z458 :=
  z450Ok.append z451Ok
def z459 : Cubes := z452.append 209 z453
theorem z459Ok : Cover pMidSeven .small 784 z459 :=
  z452Ok.append z453Ok
def z460 : Cubes := z454.append 721 z455
theorem z460Ok : Cover pMidSeven .small 1631 z460 :=
  z454Ok.append z455Ok
def z461 : Cubes := z456.append 185 z457
theorem z461Ok : Cover pMidSeven .small 215 z461 :=
  z456Ok.append z457Ok
def z462 : Cubes := z458.append 1261 z459
theorem z462Ok : Cover pMidSeven .small 2045 z462 :=
  z458Ok.append z459Ok
def z463 : Cubes := z460.append 1631 z461
theorem z463Ok : Cover pMidSeven .small 1846 z463 :=
  z460Ok.append z461Ok
def z464 : Cubes := z462.append 2045 z441
theorem z464Ok : Cover pMidSeven .small 2192 z464 :=
  z462Ok.append z441Ok
def z465 : Cubes := z463.append 1846 z464
theorem z465Ok : Cover pMidSeven .small 4038 z465 :=
  z463Ok.append z464Ok
def z466 : Cubes := (q25xInput.drop 253)
theorem z466Ok : Cover pMidSeven .small 3 z466 :=
  (q25xDone.slice (a:=253) (m:=3) (by decide +kernel)).cover
def z467 : Cubes := q26xInput
theorem z467Ok : Cover pMidSeven .small 256 z467 :=
  q26xDone.cover
def z468 : Cubes := q27xInput
theorem z468Ok : Cover pMidSeven .small 256 z468 :=
  q27xDone.cover
def z469 : Cubes := (q28xInput.drop 0)
theorem z469Ok : Cover pMidSeven .small 32 z469 :=
  (q28xDone.slice (a:=0) (m:=32) (by decide +kernel)).cover
def z470 : Cubes := (q58xInput.drop 226)
theorem z470Ok : Cover pMidSeven .small 30 z470 :=
  (q58xDone.slice (a:=226) (m:=30) (by decide +kernel)).cover
def z471 : Cubes := (q59xInput.drop 0)
theorem z471Ok : Cover pMidSeven .small 29 z471 :=
  (q59xDone.slice (a:=0) (m:=29) (by decide +kernel)).cover
def z472 : Cubes := (q71xInput.drop 151)
theorem z472Ok : Cover pMidSeven .small 105 z472 :=
  (q71xDone.slice (a:=151) (m:=105) (by decide +kernel)).cover
def z473 : Cubes := q72xInput
theorem z473Ok : Cover pMidSeven .small 256 z473 :=
  q72xDone.cover
def z474 : Cubes := (q73xInput.drop 0)
theorem z474Ok : Cover pMidSeven .small 241 z474 :=
  (q73xDone.slice (a:=0) (m:=241) (by decide +kernel)).cover
def z475 : Cubes := (q78xInput.drop 20)
theorem z475Ok : Cover pMidSeven .small 97 z475 :=
  (q78xDone.slice (a:=20) (m:=97) (by decide +kernel)).cover
def z476 : Cubes := (q81xInput.drop 51)
theorem z476Ok : Cover pMidSeven .small 65 z476 :=
  (q81xDone.slice (a:=51) (m:=65) (by decide +kernel)).cover
def z477 : Cubes := (q83xInput.drop 47)
theorem z477Ok : Cover pMidSeven .small 23 z477 :=
  (q83xDone.slice (a:=47) (m:=23) (by decide +kernel)).cover
def z478 : Cubes := (q85xInput.drop 13)
theorem z478Ok : Cover pMidSeven .small 5 z478 :=
  (q85xDone.slice (a:=13) (m:=5) (by decide +kernel)).cover
def z479 : Cubes := (q87xInput.drop 6)
theorem z479Ok : Cover pMidSeven .small 1 z479 :=
  (q87xDone.slice (a:=6) (m:=1) (by decide +kernel)).cover
def z480 : Cubes := (q88xInput.drop 0)
theorem z480Ok : Cover pMidSeven .small 1 z480 :=
  (q88xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z481 : Cubes := (q90xInput.drop 1)
theorem z481Ok : Cover pMidSeven .small 1 z481 :=
  (q90xDone.slice (a:=1) (m:=1) (by decide +kernel)).cover
def z482 : Cubes := (q101xInput.drop 44)
theorem z482Ok : Cover pMidSeven .small 468 z482 :=
  (q101xDone.slice (offset:=44) (m:=468) (by decide +kernel)).apply (z465Ok.routeTo (v:=(q101xLeft.drop 44)) (code:=0x014b014901390137062d062b029c029a01350297062506230c0c061c061a06160614060a012e060701250120011a01150112010f0bec0beb0ef609cc09cb010105ff05fd05fb05f905f705f505f300fe027d027b00fd00fb05f105ef05ed05eb05ea05e705e505e405e105df00f705d405d105cd05cb05c905c605c305c105bf05be05bc05ba05b505b200f005b005ae05ac05aa05a805a605a400de05a10da500d700d400ce00cd00cb00c900c800c700c50edf0ede059e059d00c400c000be059b00b900b600b10bc2072905900587058305790577057505730571056f056605640562055c055a055505530551054f054d054805460542053f053d053a053705350533052d052905250522051e051c051a050e00a9050d00a0050c05090505050304ff04fc04fa0096008e008900870d9500830d900d8e0d8c0080007c0077007500730bb700710d85006604f104ef04ed04ea04e704e208bf04d204cd04cb04c904c60d8304c004b804b604b404b104a8049c049a049600610490005b00590d800052004e088c00470040003a0038047c047a0478047604730b9f0d76046a04670b990b980d7004590d6f0451044d069b044a04430b970b940442043904380435043100320430002f0d6c0b920b910d69042c04290428042704250d660d650b8c00290b8a0d620d61002300200d53001c001a0417069504140b830d4f0d4d0d4b07f7040f040d040b040807f40b80040403fe07e90d480b7d0b7c03f20b7703e503df0d4003dc0b740b720b7103d903d603d303cf03cd03cb07ce0d3b0d390b6f0b6d0d3203c6001403c003bf0b660d2e0b630d2c0d2b0d29000a000803bc03b803b403ad03aa06820b5c0b5a0b590b570b5607b40b5403a30b520b500d1f0b4f0b4d0b4c039a03970395038f0b480b450b420387000403860001038506800382079c0b400b3e0b3c03790d14067b0b3a0b390b370d130b350d1103750d0f0b330b2f0d0a03680366036303620b2c0678035c035a071d0710067607180b240b220674035406730d0603500d03066f0b18034603430341066e033403320707076f0b10070106ff06f9066a06f506f306f106ef032b03280b0903250b0803210b070cf90318031603140313030e0669030c030a06680307030306e606df0667066602fc02fa02f8073302f50732075206d606d406d206d006c902ee02ea02e802e6073502e40afe02e202e002de02da02d602d402d207310730072f072e06620af707420741072d0af30af1072c0aef0ce802d106c60aed06c30660073c0ae80ae60ae306bf06bb) (by decide +kernel) (by decide +kernel)) (z465Ok.routeTo (v:=(q101xRight.drop 44)) (code:=0x014c014a013a0138062e062c029d029b02980134062606240c0d061d061b061706150c01012f060801260121011b0116011301100bed010c01090be801060102062805fe05fc05fa029e05f605f402800299027c027a00fc062205f0061005ec060f05e805e6060e05e205e0012a05d505d205ce05cc05ca05c705c4060605c0060105bd05bb05b6027500f105b105af05ad05ab05a905a70270011105a20da600d800d500cf010e00cc00ca026c026b00c60da30da2095e0edd010700c100bf059c00ff00b700b20bc3072a0591058805d3057a05780576057405720570056705650563055d055b0556055405520550054e0549054705430540053e053b053805360534052e052a05260523051f051d051b050f00aa00a200a10266050a05060504050004fd04fb0097008f008a00880d9600840d910d8f0d8d0081007d0078007600740bb800720d86006704f204f004ee04eb04e808c20bad04d304ce04cc04ca04c704c404c104b904b704b504b204a9049d049b049700620491005c005a0d810053004f088d00480041003b0039047d047b047904770ba00bac0b9e04be04680b9a0d7104a308a8045304a2044e044c084804440ba80b950494043a048a0489004d004c003100300ed20b930d6b0d6a042d042a002e048404260d670b8e002b002a0b8b0d630819003600210b87001d001b04180d7204150b840d500b820d4c07f807f6040e040c084708460b8107ee03ff0b7f0d490b7e0d4703f30b7803e603e00d4103dd0d3f0b730d3e03da03d703d403d003ce03cc00170d3c0d3a0d380b6e0b6903c70015001300120b670d2f0b640d2d0b62000c000b000903bd03b903b503ae03ab07b60b5d0b5b0d270b580d260b550d2503a40d220b510d200d1d0b4e0d1c039b0398039603900b490b460b43000600050003000203a9038403830b530d240b3f0b3d039f0d1b0b3b0b4b0b4a0b380d1a0b360d1203940d100b340d0c0d0b03930367038e038d07a20d090000035b07220b28078707190b250b23078103550b210d0703510d040b190d010347034403420337077103330b160b150b110702070006fa0b0b06f606f406f206f0032c0cfd0b0a07690cfc03220cfb0cfa031903270315031f030f0b03030d031a030903170304076506e706da030202fd02fb02f9073402f60754075306d706d506d306d106ca02ef02eb02e902e7074902e50cec02e302e102df02db02d702d502d30ed10afd0afc0afb0afa0af80af60af50af40ceb0af20af00cea0ce906c806c70aee06c40aea0ce50ae90ae70ae406c006bc) (by decide +kernel) (by decide +kernel))
def z483 : Cubes := (q102xInput.drop 0)
theorem z483Ok : Cover pMidSeven .small 92 z483 :=
  (q102xDone.slice (offset:=0) (m:=92) (by decide +kernel)).apply (z465Ok.routeTo (v:=(q102xLeft.drop 0)) (code:=0x0adc0fc5025e025c0257024e0ce10fc30fc10ce00ecf0cdf0fc00fbf0ecd0fbd0cdd0fbc0cdb0fbb024b0eca02490fba0fb80cd90cd8024302410cd70fb10ec80ec60faf0ec30cd00cce022a02260acd0f9e0cc20cc0021702150cb50aba02010aaf0aad01f501f301f201f001ee01ec01ea01e801e501e30aa80aa601d401ca0c8a0c880c860a910a8a01b001ac02c401a601a201a00a780c720c6f0c6d0a720642017102b902b602b206350167015e015902af015002ac) (by decide +kernel) (by decide +kernel)) (z465Ok.routeTo (v:=(q102xRight.drop 0)) (code:=0x02650262025f025d0258024f0ce20fc40fc20ed00ce40ce3025b025a0ece0fbe0cde0cdc0ecc024c02590ecb024a02480fb90cda0245024402420fb70fb20fb00ec7023402330cd10ccf022b0227022202210ccd0cc1021802160cb6020302020212021001f601f4020c01f101ef01ed01eb01e901e601e401df020a01d50f650c8b0c890c8701bd01b201b101cd02c501cb01a301a10c740c730c820c6e01930643017202ba02b702b30c400187015f015a01530151014f) (by decide +kernel) (by decide +kernel))
def z484 : Cubes := (q112xInput.drop 194)
theorem z484Ok : Cover pMidSeven .small 318 z484 :=
  (q112xDone.slice (offset:=194) (m:=318) (by decide +kernel)).apply (z465Ok.routeTo (v:=(q112xLeft.drop 194)) (code:=0x0c09060c060b0dd90dd80dd209f109ee09e10f000efd09dd09d801220dbd01170114010a01050104060009c105ee09ba0bdf09b90db70db105d605cf0daf0278099e099d099509940993098400e100e0096c0da40da000bc0957095500b805990598094b09420d9c07170716071507130592058d05840581057f057d057b056a056805580557054b093c09350d9700ab09230ed8091a090c090b00900d930d8a007a0d890bb50d8704f4006f006e006b006a0064006304ec04e304e004de08c108c004da04d808be0bab0baa08b808b708b404bc04ba08b306a00ba908ab08a9089d089c0d7e0d7c0d7b0d780890004a0049004608890888004300420475085f085e085d046f085c046c046b04660465045d045b084f084c0454044f0845044704360d6d002d002c0d60002800260d5e0d5c0d5a0d580d560d5400190018041d041b069607ff0d51041204100692040a069004050402040003fc07e703f603f003ee0b7a03ec03ea0d4407e103e307cd00160b6c0b6b0d3303c40d3003c10010000e000d03be03ba03b707be0b5e07b903ac07b703a703a603a207b0038a0d180d170b470d1607a807a600070723071e0380037f037b0378067d079607920791036e0b310d0d036403610360078b035d0711070e071c071b071a070c070a0783078203560780077e07790d05034d034c0b1e0d020b1a0345033f033e033c03380709070306fd06fb06f7066c0cfe032e032d032903200b060cf8031d031c031b06ed06eb06e9076303100cf607610cf40cf2030b0308075e030506e406e006dd06db06d8075a0b010b0002f702f302f106cf06cd06cb0cee074e074c074a02dc02d8074607440ce6073d0aeb0ae1073806c106bd0adf0add06b906b7) (by decide +kernel) (by decide +kernel)) (z465Ok.routeTo (v:=(q112xRight.drop 194)) (code:=0x09ff060d06af0dda09fb0dd302a206030f070f060efe09de0efa09d70dbe011809cf010b0be70be606ae028606a805db05da05d90db80db205d705d00db005f805b805b7028809c2028709850bcb096f05a00dbc0da100bd09580956094e00b000af094c09430d9d0941072507240714059306a6058505820580057e057c056b056906a4093f054c0d9905450d980524009f04fe04f904f7009200910d940d8b007b08ef0bb60d8804f50bb108dc0baf08cc0bae08c606a308c404e104df04dd04dc04db04d904d704d60d8404c304c208b504bd04bb04e906a104ab04aa04a4048d048c0d7f0d7d04880d790d77004b088e0ba50486048508710870069d04740472047104700ed30b9c085708550854045e045c045a0456045504500449044804370d6e0d680d640818081700270d5f0d5d0d5b0d590d570d550802080106980800069704190b850d4e0411069307fe069107f10403040103fd03f803f703f103ef07e403ed03eb0b790b7503e403c90d370d360d350d3403c50d3103c20011000f0d2a068803bb0b6003b603b003af068407b803a8068307b30d23038b0d190389038807a90d1507a707a507a4079e0381079b037c0798067e067a03710370036f0b320b300365078d078c035f035e0712070f0b2707890785070d070b0359035803570d08077f034f0b1f034e067107780b1c0b1b077603400775033d07730335070406fe06fc06f8066d0b0c076c076b032a0768031e0b0507670cf7076606ee06ec06ea031203110b0407620cf50cf307600cf1075f030606e506e106de06dc06d90cf003010300075502f402f202f006ce06cc0cef074f074d074b02dd02d9074707450ce7073e0aec073a0739073606be0ae00ade06ba06b8) (by decide +kernel) (by decide +kernel))
def z485 : Cubes := (q113xInput.drop 0)
theorem z485Ok : Cover pMidSeven .small 131 z485 :=
  (q113xDone.slice (offset:=0) (m:=131) (by decide +kernel)).apply (z465Ok.routeTo (v:=(q113xLeft.drop 0)) (code:=0x02600254025202500ad90246023e0ad80ec10ad60ebd0fa80ebb0eb90cc50ac90ac70cba0cb90eb10f9a0ead0ea80cb1065a02080f820f810ab80e950ab40ca50e930e920e8f0ca40e860e8401e001dd01dc0aa501da0aa40e7c02cc0e700f6301c90e6f0a9a0f610e6d01c601c40e650f5501b60e5a0f510a7c01a4019d019b0e45064c0a7501990e390e34018f018e018c018a0e320a6f0c590e310c530a62017f01770f2b0a4f0f2a0f290a4b0a490f250f230a4601690a430a4101680c430c4106340c3b0e0d0a3c0c2a01660a3a0a380a330e020dff0a270a260a1a01520f100a180a170a14014d0143013e013d013b02a30f0a0f080c0e06210620061e0c0b0a000c0a) (by decide +kernel) (by decide +kernel)) (z465Ok.routeTo (v:=(q113xRight.drop 0)) (code:=0x0261025502530251024d0247023f02d00ec20ad70ebe0fa90fa70eba0fa60aca0ac80cc60ebc0fab0faa0f970cb30cb2065b0abf0ab901ff01fe0ab60ab506580e9c0ac10e900f7b0e870e8501e101de0aa70e960f840f8306560a9d0a9b0f640655065406530f620e6e01c701c50e660f680a9e0e5b0e590a7d01a5019e019c0a86064d019a06440e3a0e3501900a70018d018b0e3301890c5a0c580e300f330a610a810a50063e02bc0a4c0f280a4a0f260f24016a0a450a440a4206360a3f0c4206b40f1d0f1c0c2c0c2b0a3b0f190a3906300a320e000a51063f0f270a190f220a480f210f0f0a130144013f0a0c013c062a0a060f09062706b206b0061f061206110ddc) (by decide +kernel) (by decide +kernel))
def z486 : Cubes := (q122xInput.drop 477)
theorem z486Ok : Cover pMidSeven .small 35 z486 :=
  (q122xDone.slice (offset:=477) (m:=35) (by decide +kernel)).apply (z465Ok.routeTo (v:=(q122xLeft.drop 477)) (code:=0x034b03490348033b0339033603300d00070807060705076e076d0cff0b0d0326032306e8075c06e306e2075902ff02fe07560ced075107500aff0af9074006c5073b0ae206c2) (by decide +kernel) (by decide +kernel)) (z465Ok.routeTo (v:=(q122xRight.drop 477)) (code:=0x0777034a0b170774033a07720331032f07700b140b130b120b0f066b0b0e076a03240764075d075b0b020665075807570664066302ed02ec074807430661073f0ae5065f0737) (by decide +kernel) (by decide +kernel))
def z487 : Cubes := q123xInput
theorem z487Ok : Cover pMidSeven .small 512 z487 :=
  q123xDone.apply (z465Ok.routeTo (v:=q123xLeft) (code:=0x09f609f5013009f3012d012b09f009ef09ed09eb0dce09e90dca09e809e609e409e20eff0129029609dc09db0128012401230dc509d60ef80dc3011f09d3011e09d1011c09ce09cd0be909c9010301000290028d028c028a02830281027e05f209c00be50dba09bf09be0db90be309bc0be20be10be00bdd09b709b60bda0db50db40bd90bd709b50bd40bd209b309b109af00f809ac00f609aa09a909a809a70bcf09a609a409a209a0099f0dae05b3099b09990998099602740990098f098d098c00f500f4098909880987098602720eed026e00ef0982098100ee00ec0ee9097f0dac097c0ee8097909770ee60bcd0ee40ee300eb00ea097300e900e800e600e500e400e2096e00df00dc00da096a09680daa0da80da7096500d900d60962096000d300d100d0059f0edb095c0bc7095b059a09590bc5095300ba0950094f00b400b30949094700ae0bc100ad00ac0bbf0d9b0d9a094005960594058e058b05890bbe056c0560055e0bbd0bbc093d093a09380936054409330bbb09310930092e092c092a0531052f052b0527052005180516051405120511051000a700a60927092500a500a3009d009b009a00980eda092109200ed9091d091b050109180916091509130912091100950093090e090d008d008c0907008b090409020086008508ff08fd08fc08fb08f908f708f50bb90082007f007e007908ed08eb08e9007008e608e508e30bb208e108df08dd006d08d908d708d508d30bb0006c08cf08cd08ca00690068006504e604e408c308bc04d404d104cf04c804c508b604b004ae08b104ad04ac08ae08ac04a704a504a1049f08a5049e049808a30492005f005e005d08a1089f0d82089b0899089808960058005700560055005400500ba6088f0ba4088a0886088408820880087e0ba3087b087908770045087408730044086e003f086b0869003d003c00370483048208640480047f047e0860046e0d750d730859046d04690b9b046404620460045f0850045804570452044b084904460445084108400441043f043e043c083c043b083a0839083800340033042f042e042b083308320b9008310830082e082c082b08290827082508230821081f0b8d0b88081c081a081508130812081000250024080c0022001f0809080808060804001e041a041607fc041307f904090d4a0407040607f007ef07ec03fb03fa03f903f503f40d460d4503e903e80d430d4203e703e203e103de03db03d803d503d203d107d607d50b7007d307d207d00d3d07cc07cb07c90b6807c707c507c307c107c00b6107bd07bc0d2803b303b203b103a503a103a0039e039d0d210d1e039c0399039107aa0b4407210720071f079d037e0b41037a07970377037603740372036d0d0e036b036a03690b2d0b2b0b2907880b26078403530352077a0b200b1d) (by decide +kernel) (by decide +kernel)) (z465Ok.routeTo (v:=q123xRight) (code:=0x0bef0bee09f40dd109f2012c060506040dcf09ec09ea0dcd0dcb060209e709e509e30dc709e009df0efc0efb029509da09d90dc60ef90dc40ef709d509d409d20dbf09d00293010d0bea09ca09c809c709c609c509c409c302840282027f0ef506ab06aa06a905e905e309bd0be405de09bb05dd05dc0bde09b80bdc0bdb0db605d80db30bd80bd60bd50bd309b409b209b009ae09ad09ab05c805c50bd105c20bd00bce09a509a309a105b9027705b4099c099a0276099709920ef40ef3098e0ef2098b098a0ef10ef00eef0eee05a50271026f09830eec0eeb098000ed0eea05a3097e097d097b097a09780ee70dab0ee50bcc0976097509740972097100e70ee2097000e30bca096d00dd00db096b096909670da909660ee1096409630bc90961095f00d20bc80ee00edc00c300c2072b00bb095a0bc60954095209510bc400b5094d094a0948094609450bc0094407280727072606a705970595058f058c058a06a5056d0561055f0559054a093e093b0939093709340541053c09320539092f092d092b05320530052c0528052105190517051505130929092800a8026802670926092400a4009e009c050b0099050809220507091f091e091c05020919091704f809140ed70ed609100094090f0ed5090a09090908090609050903090109000d9208fe04f60bba08fa08f808f608f408f308f208f108f008ee08ec08ea08e808e70bb408e40bb308e208e008de08db08da08d808d608d408d208d108d008ce08cb08c908c808c708c504e506a208bd04d508bb04d008ba08b904bf08b204af069f08b008af0ed408ad08aa04a608a704a008a608a4049904950493006008a2048f048e08a0089e0ba7089a048b08970895089408930892089100510d7a069e0487088b0887088508830881087f087d087c087a0878087608750ba20872086f086d086c086a003e086808670866086504810863086208610ba1085b0b9d0d74085a08580856069c08530463046108520851084e084d084b084a069a0844084308420b96083f0440083e043d083d083b043404330432003508370836083508340699042404230b8f0422082f082d0421082a08280826082408220820081e0b89081d081b0816081404200811080f080e080d080b080a041f041e0807080508030b8607fd069407fb07fa07f5068f07f307f2068e068d07ed07eb07ea07e807e607e50b7b068c07e307e20b76068b07e007df07de07dd07dc07db07da07d907d807d703ca068a07d4068907d107cf03c80b6a07ca07c803c307c607c407c20b6507bf06870686068507bb07ba0b5f07b507b207b107af07ae068107ad07ac07ab0392038c07a307a107a0079f067f079a037d0799067c079507940793037307900679036c078f078e0b2e078a0b2a067707860675077d077c077b06720670) (by decide +kernel) (by decide +kernel))
def z488 : Cubes := (q124xInput.drop 0)
theorem z488Ok : Cover pMidSeven .small 380 z488 :=
  (q124xDone.slice (offset:=0) (m:=380) (by decide +kernel)).apply (z465Ok.routeTo (v:=(q124xLeft.drop 0)) (code:=0x0ada023c023a02380fb50fb40fb30ec90ec40cd20ad50ccc022f022e022c0ad20ccb022902280fae0fad0fac0ad00fa40eb70cc40fa30eb60fa00acf0f9f0f9d0acc021f0cbf0cbd0f9b0eb2021e021d021c021b0f990eaf021a02190eac0ac20eaa0f9602130211020e020d0ea40ea30f950f930ea10f910f8f0e9f0e9d0f8e0e9a0ac002070abe0e970abd020602050abb02040caa0ca90ca80ca70f800e940e910f7c0ab00aae0f780f770e8d0f760ca10aac01fd0f730e8a0e8901fc0aab01fa01f901f70c9c0c9a01e70c9901d701d60e7e0e7d0f710f700f6f0e790f6e0f6c0aa00e760a9f01d101d00a9c0e720f660f5f0f5d0a990f5a0e6c0e6b0c940c930a980e6901c80a970c910e670c8e0c8c0a9401c30a9301c101c00e6401bf01be01bb01ba0a8e0a8d01b70f5401b501b402cb02ca02c80a870f520e580e560f4f0e540a850a840a8301ad02c60e4d0e4c0e4a0a800a7f0a7e01ab0c7b0f4e0c7a0a7b0f4d0f4b0f4a0f480e420e410c770e3f0c760f450c750a7a0e3e0e3d0f420a790f410f3f0f3d0c710c700c6c0c6a0c680e380c650a740c6301980f3c0196019501940c5f0c5d01910a710c560c540c510c4f0a6e01880c4c0c4b0a6b0186018501830e2f0f390a680a670f360a650a6401820180017e0f31017c017b01790e2c0f2e0a5f0a5e0e280a5c01750173016e02bf0a560a550a530a520c470a4d0c4502b5016c0e190e180a400e160f200e140e130f1e0e120e110c440e100c3e0e0f0e0e0c3c0c390c380a3d0e0b0c350e0a0e080f1b0f1a0e060c310e050c2e0c2d0e030c280a360a35016501630c240c220c200c1e0e010c1b0a310c190c1701620a2e01610160015d0c140a2a015b01570a280a250a240df90df80a230f16015601550df20a210a200a1e0a1c0dee0a1b0dec0deb015402ab014e01480a1101460f0e01450a0f0f0c0142014001360a0b02a902a802a702a60f0b0a050f0402a0029f0ddf06180dde0f020ddd0f010c070c050c040c020c000bfe0bfc0bfb09fc0bfa0dd709f90bf60bf50bf30bf20bf00dd40131) (by decide +kernel) (by decide +kernel)) (z465Ok.routeTo (v:=(q124xRight.drop 0)) (code:=0x0adb023d023b02390fb60cd60cd50cd40ec50cd302310ad402300ad3022d0ec00ebf0ad10cca0cc90cc80cc70eb80fa5065e065d0cc30fa20fa10eb50ace0eb40eb30acb0f9c0cbe0ac60cbc0ac50cbb0ac40eb00cb80cb70f980eae0cb40ac30eab0ea90ea70cb0020f0caf065c0cad0ea20f940f920ea00f9006590e9e0e9b0f8d0f8c0f8b0f8a0f890f880f870abc0f860f850cab0ab70ab30ab20ca60f7f0f7e0f7d0ab10f7a0f790e8e0ca30ca20f750f740e8c0e8b0ca00c9f0c9e0e8801fb0aaa01f80c9d0c9b0aa901e201d80f7206570aa30aa20aa10e7b0e7a0e780f6d0f6b0e770f6a0f6902cd0c970f670e710f600f5e0f5c0f5b0c960f590c950e6a0c920f580f570e680a960c900c8f0c8d0a950c850c8401c20c830c810a920c8001bc0a900a8f0f5601b80a8c0a8b0f530a890c7f0a880652065106500e570f500e550e530e510e500a820c7d064f064e0e4b0e490e480e4702c3019f0e46064b064a0e440f4c0e430f490c7906490c780e400f470f460f440f43064806470e3c064606450f400f3e0a770a760e3b0c6b0c690c670c660e370c640c620c6101970e360a730c600c5e0c5c0c5b0c570c550c520c500c4e0a6d0c4d0a6c0c4a0a6a0a6901840f3b0f3a0f380f370a660f350f340a6301810f320a60017d0f30017a0e2d0f2f0f2d0f2c0e290a5d0a5b0a5a0a590a57064106400a540e1e0c480a4e0c460a4702b4063d063c063b0e170e15063a06390f1f0638063706b606b50c3f06330a3e0c3d0c3a0e0c0c3706320c3606310e090c340e070c330c320c300c2f0e040a370c290c270c260a3401640c250c230c210c1f0c1d0c1c0c1a0a300c180a2f0c160a2d0a2c0a2b0c150c130a2901580dfd0dfc0dfb0dfa0f180f170df50f150a220df3062f0df00a1f0a1d0f140f130ded0f120f110a160a150a120de70a100c110c100f0d0a0e0a0d01410c0f02aa0a0a0a090a080a07062902a10f050a040a0306b106190a020f0306130a010c080c060ddb0c0306090bff0bfd09fe09fd09fa0bf90bf80bf709f80bf40dd60bf10dd509f7) (by decide +kernel) (by decide +kernel))
def z489 : Cubes := (q133xInput.drop 147)
theorem z489Ok : Cover pMidSeven .small 83 z489 :=
  (q133xDone.slice (offset:=147) (m:=83) (by decide +kernel)).apply (z465Ok.routeTo (v:=(q133xLeft.drop 147)) (code:=0x026302400235023202200214020b0e990e980cac01db0c9801d90e750e740e7301cf01ce01b90e630e6201b30e520e4f0e4e0c7c02c201920e2e017801760e2b0e2a01740170016f016d0e1f0e1d02bb02b8015c0dfe0df70df60df40df10def0dea0de90de802b00c1202ae02ad01470dd00dcc0dc90dc8012702940dc20dc10dc0011d01190108028902850991027300f300f2026d0dad095d0d9f0d9e056e026904b3041c) (by decide +kernel) (by decide +kernel)) (z465Ok.routeTo (v:=(q133xRight.drop 147)) (code:=0x02640256023702360223022502240ea60ea502cf02000cae02090e820e810e8002ce01d201cc0e830e7f01d30e610e600e5f0c7e02c701aa0e5e02c901af0e5d0e5c01a901ae01a801a70e260e2502c00a58016b0e270e240e230e220e210e200e1c0e1b0e1a02c10c4902be02bd02b10de60de50de40de302a502a40de20de10de00133013206b302920291028f028e00fa0279028b0dbb00f906ad06ac0586026a04f30d52) (by decide +kernel) (by decide +kernel))
def z490 : Cubes := z466.append 3 z467
theorem z490Ok : Cover pMidSeven .small 259 z490 :=
  z466Ok.append z467Ok
def z491 : Cubes := z468.append 256 z469
theorem z491Ok : Cover pMidSeven .small 288 z491 :=
  z468Ok.append z469Ok
def z492 : Cubes := z470.append 30 z471
theorem z492Ok : Cover pMidSeven .small 59 z492 :=
  z470Ok.append z471Ok
def z493 : Cubes := z472.append 105 z473
theorem z493Ok : Cover pMidSeven .small 361 z493 :=
  z472Ok.append z473Ok
def z494 : Cubes := z474.append 241 z475
theorem z494Ok : Cover pMidSeven .small 338 z494 :=
  z474Ok.append z475Ok
def z495 : Cubes := z476.append 65 z477
theorem z495Ok : Cover pMidSeven .small 88 z495 :=
  z476Ok.append z477Ok
def z496 : Cubes := z478.append 5 z479
theorem z496Ok : Cover pMidSeven .small 6 z496 :=
  z478Ok.append z479Ok
def z497 : Cubes := z480.append 1 z481
theorem z497Ok : Cover pMidSeven .small 2 z497 :=
  z480Ok.append z481Ok
def z498 : Cubes := z482.append 468 z483
theorem z498Ok : Cover pMidSeven .small 560 z498 :=
  z482Ok.append z483Ok
def z499 : Cubes := z484.append 318 z485
theorem z499Ok : Cover pMidSeven .small 449 z499 :=
  z484Ok.append z485Ok
def z500 : Cubes := z486.append 35 z487
theorem z500Ok : Cover pMidSeven .small 547 z500 :=
  z486Ok.append z487Ok
def z501 : Cubes := z488.append 380 z489
theorem z501Ok : Cover pMidSeven .small 463 z501 :=
  z488Ok.append z489Ok
def z502 : Cubes := z490.append 259 z491
theorem z502Ok : Cover pMidSeven .small 547 z502 :=
  z490Ok.append z491Ok
def z503 : Cubes := z492.append 59 z493
theorem z503Ok : Cover pMidSeven .small 420 z503 :=
  z492Ok.append z493Ok
def z504 : Cubes := z494.append 338 z495
theorem z504Ok : Cover pMidSeven .small 426 z504 :=
  z494Ok.append z495Ok
def z505 : Cubes := z496.append 6 z497
theorem z505Ok : Cover pMidSeven .small 8 z505 :=
  z496Ok.append z497Ok
def z506 : Cubes := z498.append 560 z499
theorem z506Ok : Cover pMidSeven .small 1009 z506 :=
  z498Ok.append z499Ok
def z507 : Cubes := z500.append 547 z501
theorem z507Ok : Cover pMidSeven .small 1010 z507 :=
  z500Ok.append z501Ok
def z508 : Cubes := z502.append 547 z503
theorem z508Ok : Cover pMidSeven .small 967 z508 :=
  z502Ok.append z503Ok
def z509 : Cubes := z504.append 426 z505
theorem z509Ok : Cover pMidSeven .small 434 z509 :=
  z504Ok.append z505Ok
def z510 : Cubes := z506.append 1009 z507
theorem z510Ok : Cover pMidSeven .small 2019 z510 :=
  z506Ok.append z507Ok
def z511 : Cubes := z508.append 967 z509
theorem z511Ok : Cover pMidSeven .small 1401 z511 :=
  z508Ok.append z509Ok
def z512 : Cubes := z511.append 1401 z510
theorem z512Ok : Cover pMidSeven .small 3420 z512 :=
  z511Ok.append z510Ok
def z513 : Cubes := (q28xInput.drop 32)
theorem z513Ok : Cover pMidSeven .small 224 z513 :=
  (q28xDone.slice (a:=32) (m:=224) (by decide +kernel)).cover
def z514 : Cubes := (q29xInput.drop 0)
theorem z514Ok : Cover pMidSeven .small 211 z514 :=
  (q29xDone.slice (a:=0) (m:=211) (by decide +kernel)).cover
def z515 : Cubes := (q59xInput.drop 29)
theorem z515Ok : Cover pMidSeven .small 3 z515 :=
  (q59xDone.slice (a:=29) (m:=3) (by decide +kernel)).cover
def z516 : Cubes := (q73xInput.drop 241)
theorem z516Ok : Cover pMidSeven .small 15 z516 :=
  (q73xDone.slice (a:=241) (m:=15) (by decide +kernel)).cover
def z517 : Cubes := q74xInput
theorem z517Ok : Cover pMidSeven .small 256 z517 :=
  q74xDone.cover
def z518 : Cubes := (q75xInput.drop 0)
theorem z518Ok : Cover pMidSeven .small 13 z518 :=
  (q75xDone.slice (a:=0) (m:=13) (by decide +kernel)).cover
def z519 : Cubes := (q78xInput.drop 117)
theorem z519Ok : Cover pMidSeven .small 105 z519 :=
  (q78xDone.slice (a:=117) (m:=105) (by decide +kernel)).cover
def z520 : Cubes := (q81xInput.drop 116)
theorem z520Ok : Cover pMidSeven .small 33 z520 :=
  (q81xDone.slice (a:=116) (m:=33) (by decide +kernel)).cover
def z521 : Cubes := (q83xInput.drop 70)
theorem z521Ok : Cover pMidSeven .small 18 z521 :=
  (q83xDone.slice (a:=70) (m:=18) (by decide +kernel)).cover
def z522 : Cubes := (q85xInput.drop 18)
theorem z522Ok : Cover pMidSeven .small 2 z522 :=
  (q85xDone.slice (a:=18) (m:=2) (by decide +kernel)).cover
def z523 : Cubes := (q102xInput.drop 92)
theorem z523Ok : Cover pMidSeven .small 420 z523 :=
  (q102xDone.slice (offset:=92) (m:=420) (by decide +kernel)).apply (z512Ok.routeTo (v:=(q102xLeft.drop 92)) (code:=0x0c510c4f0c4d0c4b049e049d0c420926075a0c400c3f0c3d0c3b0c390c3709240d40018f0c340c32092209210920018b018901870c1b0c19017d0d380173016f016d016b01690167075402500497090c0510049504930491048e04840480090b090a090909080bf7090709060bf40bf30bf2090409020be50be40bd407510bd00750015a015901530bb80bb7015208f208f1014a0148014701430140074a013d013b0139013701350131012f012d012901270125011f011d011b0119023e046f046d046b0469046508e808e608e4045f0b9b0b99010d010b08d60734010801040102010000fe00fb00f900f700f400ea00e800e600e400e200e00453023300dc00db044b044904460444050a043e043c0715043604340b0600cd00ca00c800c60229022700c000bd00bb00b900b800b600b400b208bd00ad08b806ea009d009b009708b30ae4042104180416008f04120410040f08aa050708a606dc0ad9040906da0505040703f603f0008a03ef008906be03ee06b903ea007d007b00770073006f00670066006500620061005f005d005b03e9089506aa06a905030a84005406a703e500490554088808860884088103d6087803cf004603c5004300420040003a03be0871086e00380030002e03bd03bc068403b803b5067e086608640861085f03b303af03ad085e085a03a80857039b03990391038c038b002900270385002504f20024065f037f065b09f10376037304ed084104eb036a0838083609d9083309d5035f035c0353034f034d034b034909c909c80013082c034000100338000b0009061f061e0004033509b8081f04dd06160614032a032003190315031303120311000105ff05670564030a05fc0305080c04d50806080402fa02f502f102ec02e802e302de05e207fe02dc02d807fc05de056007f502d404ce098e07ef098d07ec02cf02cd02c902bc055002b502b3054d055d07e5055b054707e002b002ae054605c4054405420541053f053d053b02ac02a902a7097c05bd07d80298029605ba07d607d507d405360293029207d305b607d1028c07cd028702850283028102800276027504c207c807c6052f052d052c052a097707c20274026d052805240269097307b8059e059d05980597096e05830582096d051d057f07af07ae051a07ab07aa07a9) (by decide +kernel) (by decide +kernel)) (z512Ok.routeTo (v:=(q102xRight.drop 92)) (code:=0x0c520c500c4e0c4c049f01930c430927075b0c4109250c3e0c3c0c3a0c380c36019101900c350c330923018e018d018c018a01880c1c0c1a017e017501740170016e016c016a0198025202510164090d04a1049604940492048f0bfa0758091e091d091c0bf90bf8091b0c2f0c2e0c2d0c2c090509030c290c280c2601830d32015f0177017601540c0f0d37017208f3014e014b0149017101440141013f013e013c013a0138013601320130012e012a012801260120011e011c011a023f0470046e046c046a074208e908e708e5073b08e30b9a010e010c0735010a010901050103010100ff00fc00fa00f800f500eb00e900e700e500e300e107280d1700dd022d0463071f044704450443045e043d08ca0437043500cf00ce00cb00c900c70239022800fd00be00bc00ba022600b700b500b30b6800ae06eb009f009e009c00df08b4057004220419041700da0413041106e408ab08c908a706dd06db040a071008a5040803f706c106c006bf089e06fe08be06ba089c007e007c00ab00a70070006800a600a400a300a20060005e005c0af308b506e8009608940093005500530427004a0559088908870885088203d7087903d0004703c6068e068d0041003b08720a4d086f00390031002f088b03e103ba03b903b6067f087e08650862086003db03b003ae0877085b03a9085803c2039a0392066b0a10003c002803860026086d003706600a0a0022001a037703740a2808420a1e036b0839083709da083409d60360035d03540350034e034c034a065909fa0014082d034100110339000c0015000700060005061d00030820081b06170615032b0321031a0316031409aa08180002000005680565030b081c030609a305f50807080502fb031d02f202ed02e902e402df05e305e102dd02d9080f0562056107f602d505da07f207f007ee07ed02d002ce02ca02bd055302b602b4054e055e055f055c055a097e02b102af05c605c50545054305c30540053e053c02ad02aa05c102a402a307d9029902970295053a05390538053702a602a507db07d207da029f07d7029a02860284028205750277053407c9097b07c70530052e0535052b07c407c305aa026e05290525026a07bb07b902710270026c026b0588052705260523052207b107b0096a051b07ac05790519) (by decide +kernel) (by decide +kernel))
def z524 : Cubes := (q103xInput.drop 0)
theorem z524Ok : Cover pMidSeven .small 130 z524 :=
  (q103xDone.slice (offset:=0) (m:=130) (by decide +kernel)).apply (z512Ok.routeTo (v:=(q103xLeft.drop 0)) (code:=0x021c021a0968096702140965078d020b09630d0509620d030d010cff0200078409600cfd01fe0cfb0cfa0cf80cf601fa095f0cf3095d095b0cf101f7077e09590ce50ce30ce1095709550cdf0cdd0cdb01ef01ec01eb0cd40d5504b70cd20cd10cd00ccf0cce0cc80cc70d5409500cc6077901d60d52094f094d0cbe0cbd094b0cbb0cba0cb904b209480cb7094709460cb60cb50cb30cb10caf0cad0cab0ca90ca70ca60776077509450ca4094401c609410d510940093e0d4f0ca004b001b801b301b104ac093a093709350c8e0c8c0c8a0c880c860c8404ab09330c820c800c7d0c7b0c7a0c7801ac0c7701a90c750d490c720c700515075f075e04a504a404a20c57) (by decide +kernel) (by decide +kernel)) (z512Ok.routeTo (v:=(q103xRight.drop 0)) (code:=0x021d021b096907a607a307a2021602150d5a0205078b0d040d020d000201078509610cfe01ff0cfc01fd0cf90cf70d590cf50cf4095e095c0cf201f8077f095a0ce60ce40ce2095809560ce00cde0cdc01f001ed0d5601e401de0cf00cef0cee0ced0cec0ceb0cc90ce90ce80d570ce701d801d7077b0954094e0cda0cd9094c0cbc0cd80cd7094a09490cb8095309520cd60cd50cb40cb20cb00cae0cac0caa0ca801cc01e201e10cd30ca50ca301c7094201c30d50093f01be0ca104b101b901b401b204ad093b093809360c8f0c8d0c8b0c890c870c8501af09340c830c810c7e0c7c09320c7901ad01ab01aa0c7601a80d470c7101b7019501940928093904a30c58) (by decide +kernel) (by decide +kernel))
def z525 : Cubes := (q113xInput.drop 131)
theorem z525Ok : Cover pMidSeven .small 381 z525 :=
  (q113xDone.slice (offset:=131) (m:=381) (by decide +kernel)).apply (z512Ok.routeTo (v:=(q113xLeft.drop 131)) (code:=0x006b00690a8e0a8c0a8b0a8a0a8806a80a850a820a800a7e0a7c0a7a00570056005103e6004e004d004b06a506a40a7604fd0a74069f0a71069d03dc069b069a0a6e087d087c069803d806950a6c0a6b0a690a670a6503cd0a630a6103c906910a5f0a5e00440a5c0a5b0a5a03bf0a580a560a540a5308730a510a4f003e003d068a0a4c06880a4a0a480a460a440a420a400a3e003600350a3b0a39003406860033003203bb0a340a32068206800a2c0a2a03b4067c067a0a2603b10a250a24085d06780a2103a506740a1f0a1c03a10a1b06700a180a160a14039d039c0397002d0395066c0a13038e08550a11002b002a066a066806660a0d0664038706620383038106610a080a070a050a030a0109ff0854065d0023065c065a09fb09f809f609f5084d09f4084b00210020001e001d001b09f0084a09ed09ec0653001800160d0904ef0650064f09e8084009e7064b064a064809e509e304e309e0083b09de09dd036603630362063f063e063d09d7036109d2035a035909d10357035609d0063603550634063309cc03510348034609cb0345062f062d062c082e034309c409c2062a033e033c09c1082a082908280628000e000d06260625000a09bd062408260621000806200336061c082109b9061b09b6061904da09b40611032e032d09b2060f09b0060e09ae09ad060a0329060803270326031e031c031b03170813081206030601060009a6030e05fe05fd030705fb09a205f80303080a09a105f305f209a005ef05ee099e030002fe02fd099b05ea02fc099805e902f902ef02e702e602e107ff02da05e007fd056305df07fa05dc07f8055107f3099005d802d3098b098a02d205d302cb07ea02c302c002bf02be07e602b802b7054f05cc0982054b05c907e304c8097f097d05be05bb02a0029d029b05b905b805b7028e02890288027e057405b1027b07ca05b00278097805ac097505ab057105a805a707bf05a505a305a107bd05a00266026502630261025f059b059a059907b6059307b50590058e07b4058c058a0576052005840581051e057d096c) (by decide +kernel) (by decide +kernel)) (z512Ok.routeTo (v:=(q113xRight.drop 131)) (code:=0x006c006a0a8f0a8d089308920a890a870a860a830a810a7f0a7d0a7b00580a7900520050004f0a78004c06a603e40a7704fe08830a730a72069e069c0a700a6f069906a303e303e203df0d0a0a6d087a0a6a0a680a6603ce0a640a6206930a6003c703c403c30a5d068f03c103c00a590a570a55068c08740a520a50003f068b0a4e087006890a4b0a490a470a450a430a410a3f0a3d06870a3c0a3a0a380a3706850a3604fb0a350a33068304f70a2d0a2b067d0a29067b0a2703b20a310a3003ac06790a22067504fa0a2f0a1d03a206710a1a0a190a170a15039e066e03980396066d03930390038f0a12038d002c038a0a0f066906670a0e066503880a0c0384038203800a09037e0a060a040a020a0009fe065e085309fd037b09fc09f909f7084f084e084c09f3065709f2001f0656001c037a09ef09ee0655065400190017084704f009e90843064e04ec064d064c0652037504ea09e404e40644083c09df0642036703720371064009db083209d8063c09d3035b063b063a0358063906380637063509cf09ce09cd0352063203470631063009c5062e082f062b0344034209c3082b033f033d0629033b09c0033a0012000f0627033709bf082709be09bc06230622082509bb08240333033209ba04df09b7081e04db06130612032f061009b3081909b109af060d060c060b060909ac03280607031f09ab060603180814060409a90602031009a7030f030904d90308080e05fa05f905f704d605f605f4080905f105f0099f05ed030102ff099d04d305eb099a0999030d030c02f005e705e602e202e002db02d702d607fb0994099305dd07f9055207f40991098f05d7098c05d404cb02d105d205d1098802c105d0098702bb0986098502b205cd0983054c05ca07e404c907e105c005bf05bc02a1029e029c029402910290028f028a05b3027f027d0573027c0572027a0279097904c109760974027305a9026f07c005a605a405a207be07bc02670577026402620260059c025e09700595059405920591058f058d096f058b05780521058507b3051f057e057c) (by decide +kernel) (by decide +kernel))
def z526 : Cubes := (q114xInput.drop 0)
theorem z526Ok : Cover pMidSeven .small 383 z526 :=
  (q114xDone.slice (offset:=0) (m:=383) (by decide +kernel)).apply (z512Ok.routeTo (v:=(q114xLeft.drop 0)) (code:=0x022107a4021209640790078f078e020c020a0204020201f401f201e901e701e501df09510ccc0cca0d530cc30cc10cbf04b4025d01d201d101ca0771076f076d09430c9e0c9a0c980c950d4c0d4b01b50c920c910c9007690c7f076601a60d480c740c730c690d450c640c600c5d0d410760092c092a0c5904a60c550c530c480c460c440c300c2a018601840c250c240c230d3f0c210c1f0c1d01800c170d3c0c150c140c120d3a0c0d0c0b049a0165090e0c030c020c00048b048704850bfd0bfb0482048107530bf50bf00bef0bed0beb0be90be70be60be201620be008ff0bde0bdc0bda0bd801610bd50bd30bd1015d015c0d310bce0bcd0bcc0bca0d2f0bc80bc60bc50d2d0d2c0bc10bbf0bbd0bbc0d290d260bba0d240bb50bb30bb1014c0133012c012b012301210118047907480471046707400ba508eb08ea073f0ba4073c0ba20ba00b9e0b9c0b970b960b940b920b900b8e0b8d0b8b073a0b88011601150d230b850b830b810b800d210d200b7c0b7b0b770d1f0b740b720b700b6f0d1b0b6d08d801110736011000f60d18072e0b6600f100f000ee00ec072c072b0b5f0451044c0b5c0b5b04420441071e071d0b59071a0b5807170b560b54043a08cd0b500b4f0b4d0b4b0b490b4708cb0b4407160b4107120b400b3e0b3d0b3b0b3908c8070d070a0b360b350b330b310b2e0b2c0b280b260706070307010b240b230b200b1e0b1d0b1b0b190b170b150b130b110b0f0b0d0b0b00d700d20b0800d100d00b040b0206fd0aff06fb0afc0afa06fa06f60af806f406f206f00d0f0af60d0d0af406ec00a00af10aef0aed009a06e900980ae900950ae60094056f0ae2055704260adf08ae06e608ac08a908a806e306e206e006de0ad706d706d508a30ad50ad40ad206d20ad10ad006cf0ace0acd0acb0aca06cd06cb04050ac90ac80ac706c80ac506c50ac30ac10abf0abd0abb0ab903f303f10ab70ab50ab30ab10aaf06bc06bb03eb0aac0aaa0aa80aa600860aa40aa20aa0008300820a9e0a9d0a9c00810a9a0a9806b106b008970a9406af0a91008006ad0079) (by decide +kernel) (by decide +kernel)) (z512Ok.routeTo (v:=(q114xRight.drop 0)) (code:=0x07a807a50794096607a107a007960795078c05180d5801f501f301ea01e801e601e004b60ccd0ccb0cc50cc40cc20cc004b504b305170516077307720770076e0ca20c9f0c9b0c990d4e0d4d0c9301b604ae0c9d0c9c01b00768076701a70c970c960c940c6a0c660c650c610c5e0c5b01970196092b0c6b05130c560c540c490c470c450c310c2b0c2701850c680c670d440d430c220c200c1e0c180c5f0c5c0c160d3b0c130c11049c0d36049b0511090f0c0404900c01048c048804860bfe0bfc0483050f047f0bf60bf1047e0bee0bec0bea0be809010be30be10900047d0bdf0bdd0bdb0bd90bd70bd608fe0bd2015e0bcf0c0c0c0a0c080d350bcb0d300bc90bc70d2e0bc40bc30bc20bc00bbe0d2b0d2a0c050bbb0bb90bb60bb40bb2014d013407490bb0012401220244047a050e0478046808ec0462050c04610460073e073d0ba30ba10b9f0b9d0b9808e20b950b930b910b8f08e10b8c0b8a0b8901170b870baa0b860b840b820d220b7f0b7e0b7d0ba80b780b760b750b730b710d1d0d1c0b6e0b6c0d1a0b6b0d1907430730072f0b67072d0b6500ef00ed045804570b60045208d2050b04480b5a08d00440043f071c071b071907180b570b55043b04390b5108cc0b4e0b4c0b4a0b480b460b450b430b42071307110b3f070f0b3c0b3a0b38072a070b0b3707090b340b320b2f0b2d0b290b270727070407020b250b5e0b210b1f0d100b1c0b1a0b180b160b140b120b100b0e0b0c00d80b0a0b0906ff0b070b050b030b010b000afe0afd0afb0af907220b5d06f506f306f10af708bc0d0e0af5044d00a10af20af00aee0aec0aeb00990aea0ae80ae70ae506e70ae3056c0ae10ae0042404230414040e040d040c040b06e106df06d906d806d606d40ad608a20ad306d308a106d106d00acf06ce0acc08a00425042008ad0add0adc06ca0ac606c706c60ac40ac20ac00abe0abc0aba03f403f20ab80ab60ab40ab20ab006bd0aae03ec0aad0aab0aa90aa700870aa50aa30aa106b606b50a9f06b4089806b30a9b0a9906b20a970a960a950a930a9206ae0a90007a) (by decide +kernel) (by decide +kernel))
def z527 : Cubes := (q124xInput.drop 380)
theorem z527Ok : Cover pMidSeven .small 132 z527 :=
  (q124xDone.slice (offset:=380) (m:=132) (by decide +kernel)).apply (z512Ok.routeTo (v:=(q124xLeft.drop 380)) (code:=0x03d303d1004803ca03c800450875086b086903b7086808670a2e0a23085c0a2003ab03aa03a603a3067303a0039f039403890a0b037c085208500848037909eb084409ea06510370036f09e6064706460645036d036c09e209e103690368036409dc083509d4035e09ca09c60334082209b5033103300618032c03240322081708150810056609a5030409a403020808099c02f702f602f302ee02ea08020801099709960995099207f705db05d905d605d502cc02c702c602c502c402c202ba02b90984054a0549054807e205c707df07de05c202a802a2028d07cf07ce028b07cc07cb05330532053107c5027202680972097107ba07b7058905870586051c07b2057b096b07ad) (by decide +kernel) (by decide +kernel)) (z512Ok.routeTo (v:=(q124xRight.drop 380)) (code:=0x03d403d203cc03cb069206900876086c086a068104f904f8086304f604f506770676085903a703a404f40672066f0856066304f3037d06580851084908460845037804f104ee0649083f083e04e904e804e7036e083d04e604e50643083a0365064104e20831083004e109c7082304e004de061a081d04dc081a0325032306050816081109a804d8080d04d7080b04d405ec02f805e802f4080302eb02e504d2080005e505e404d104d004cf04cd07f104cc07eb02c807e907e8098907e705cf05ce04ca098105cb098005c804c704c604c502ab07dd07dc07d005b504c405b405b204c305af097a05ae05ad07c1059f04c004bf04be059604bd04bc04bb058004ba04b904b8057a) (by decide +kernel) (by decide +kernel))
def z528 : Cubes := (q125xInput.drop 0)
theorem z528Ok : Cover pMidSeven .small 220 z528 :=
  (q125xDone.slice (offset:=0) (m:=220) (by decide +kernel)).apply (z512Ok.routeTo (v:=(q125xLeft.drop 0)) (code:=0x0d5b02190217079e079c02130799079707920211020f020d0d070d06020607890787020301fc01fb078101f901f101ee01da01d901d001cf01cd01cb01c801c401c001bf01bc01bb093d0d4a01ae093001a401a301a201a0019e019d0c6c092e019a025b092d0c5a04a809290c4a075c0192091f09190181017f0d3d017a0179017804980c090915091307560911091007550bff0489016308fd08fc0d28015b074e08f808f7074d08f50157015601550150014f01420476047508f0047208ee02430242074408ed0741045c045b08e008df08dd08db073808d901130112010f010701060732073108d508d3045504540d160450044e072502310230022c07200b5208ce0714043308c70430042f08c608c508c308c20d1400d90707042c042a070008c100d500d308bf00cc00c500c400c200c106ef00af00ac00aa00a8042808b908b6055808b208b008af05560ade041e0092041b041a0090008e008c0adb0ada0ad808a404060404089f0402040003ff03fd06c203fb03f9008b0d0b089d0088089a00850084007f0078007600740071006d006303e803e705550890088e088c03e003dd088a0a7506a106a0087f087b03da03d903d5) (by decide +kernel) (by decide +kernel)) (z512Ok.routeTo (v:=(q125xRight.drop 0)) (code:=0x0d0807a70218079f079d079b079a0798079307910210020e020902080207078a07880786078307820cea0780077d077c01db077a0778077701ce0774076c01c501c1076b01bd076a04af093c0765093101a50d46076401a1019f076304aa092f076207610d42051404a904a704a0075d07590512091a01820d3e0918017b07570d3904990917091609140d3409120c070d33048d048a0752047c047b08fb074f08fa08f90d270d2508f60158074c074b015108f4024b047707470474047308ef07460745023d04660464045d0739045a045908de08dc0d1e08da0114073708d7023c07330b6a0b6900f308d40456072908d10726044f0232072407230721044a0b5308cf0438070e04320431070c042e042d08c407080d150d130d120705042b04290d1100d600d408c006fc06f906f800c306f700b100b006ee06ed00a908bb08ba08b7056e056d08b1056b056a0509041f041d041c06e500910415008d05080d0c0506050406cc06c9040306c4040106c303fe022303fc03fa03f803f503ed06b8089b089906b7089606ac06ab00750072006e0064005a005905690891088f088d06a203de05020501050004ff088004fc069706960694) (by decide +kernel) (by decide +kernel))
def z529 : Cubes := (q133xInput.drop 230)
theorem z529Ok : Cover pMidSeven .small 44 z529 :=
  (q133xDone.slice (offset:=230) (m:=44) (by decide +kernel)).apply (z512Ok.routeTo (v:=(q133xLeft.drop 230)) (code:=0x0220021e01e301dc01c901c201ba0c630c620199025a017c0c100c060253024f024e01600146024d0145024c0ba90ba70ba6024102400b7a0b79023b023a0238023700f2022f022e0b300b2b0b2a0b2200bf0225022400a5) (by decide +kernel) (by decide +kernel)) (z512Ok.routeTo (v:=(q133xRight.drop 230)) (code:=0x0222021f01f601dd01d501d401d30c6f0c6e019b025c019c0c6d0c0e025902560255016602580257016802540baf0bae0bad024a02490bac0bab0248024702460245050d023602350b640b630b620b61022b0234022a00de) (by decide +kernel) (by decide +kernel))
def z530 : Cubes := z513.append 224 z514
theorem z530Ok : Cover pMidSeven .small 435 z530 :=
  z513Ok.append z514Ok
def z531 : Cubes := z515.append 3 z516
theorem z531Ok : Cover pMidSeven .small 18 z531 :=
  z515Ok.append z516Ok
def z532 : Cubes := z517.append 256 z518
theorem z532Ok : Cover pMidSeven .small 269 z532 :=
  z517Ok.append z518Ok
def z533 : Cubes := z519.append 105 z520
theorem z533Ok : Cover pMidSeven .small 138 z533 :=
  z519Ok.append z520Ok
def z534 : Cubes := z521.append 18 z522
theorem z534Ok : Cover pMidSeven .small 20 z534 :=
  z521Ok.append z522Ok
def z535 : Cubes := z523.append 420 z524
theorem z535Ok : Cover pMidSeven .small 550 z535 :=
  z523Ok.append z524Ok
def z536 : Cubes := z525.append 381 z526
theorem z536Ok : Cover pMidSeven .small 764 z536 :=
  z525Ok.append z526Ok
def z537 : Cubes := z527.append 132 z528
theorem z537Ok : Cover pMidSeven .small 352 z537 :=
  z527Ok.append z528Ok
def z538 : Cubes := z530.append 435 z531
theorem z538Ok : Cover pMidSeven .small 453 z538 :=
  z530Ok.append z531Ok
def z539 : Cubes := z532.append 269 z533
theorem z539Ok : Cover pMidSeven .small 407 z539 :=
  z532Ok.append z533Ok
def z540 : Cubes := z534.append 20 z535
theorem z540Ok : Cover pMidSeven .small 570 z540 :=
  z534Ok.append z535Ok
def z541 : Cubes := z536.append 764 z537
theorem z541Ok : Cover pMidSeven .small 1116 z541 :=
  z536Ok.append z537Ok
def z542 : Cubes := z538.append 453 z539
theorem z542Ok : Cover pMidSeven .small 860 z542 :=
  z538Ok.append z539Ok
def z543 : Cubes := z540.append 570 z541
theorem z543Ok : Cover pMidSeven .small 1686 z543 :=
  z540Ok.append z541Ok
def z544 : Cubes := z542.append 860 z543
theorem z544Ok : Cover pMidSeven .small 2546 z544 :=
  z542Ok.append z543Ok
def z545 : Cubes := z544.append 2546 z529
theorem z545Ok : Cover pMidSeven .small 2590 z545 :=
  z544Ok.append z529Ok
def z546 : Cubes := (q29xInput.drop 211)
theorem z546Ok : Cover pMidSeven .small 45 z546 :=
  (q29xDone.slice (a:=211) (m:=45) (by decide +kernel)).cover
def z547 : Cubes := (q30xInput.drop 0)
theorem z547Ok : Cover pMidSeven .small 249 z547 :=
  (q30xDone.slice (a:=0) (m:=249) (by decide +kernel)).cover
def z548 : Cubes := (q75xInput.drop 13)
theorem z548Ok : Cover pMidSeven .small 159 z548 :=
  (q75xDone.slice (a:=13) (m:=159) (by decide +kernel)).cover
def z549 : Cubes := (q78xInput.drop 222)
theorem z549Ok : Cover pMidSeven .small 34 z549 :=
  (q78xDone.slice (a:=222) (m:=34) (by decide +kernel)).cover
def z550 : Cubes := (q79xInput.drop 0)
theorem z550Ok : Cover pMidSeven .small 34 z550 :=
  (q79xDone.slice (a:=0) (m:=34) (by decide +kernel)).cover
def z551 : Cubes := (q81xInput.drop 149)
theorem z551Ok : Cover pMidSeven .small 33 z551 :=
  (q81xDone.slice (a:=149) (m:=33) (by decide +kernel)).cover
def z552 : Cubes := (q83xInput.drop 88)
theorem z552Ok : Cover pMidSeven .small 18 z552 :=
  (q83xDone.slice (a:=88) (m:=18) (by decide +kernel)).cover
def z553 : Cubes := (q84xInput.drop 21)
theorem z553Ok : Cover pMidSeven .small 1 z553 :=
  (q84xDone.slice (a:=21) (m:=1) (by decide +kernel)).cover
def z554 : Cubes := (q88xInput.drop 1)
theorem z554Ok : Cover pMidSeven .small 2 z554 :=
  (q88xDone.slice (a:=1) (m:=2) (by decide +kernel)).cover
def z555 : Cubes := (q103xInput.drop 130)
theorem z555Ok : Cover pMidSeven .small 382 z555 :=
  (q103xDone.slice (offset:=130) (m:=382) (by decide +kernel)).apply (z545Ok.routeTo (v:=(q103xLeft.drop 130)) (code:=0x046009330738073707360734073207310730072f072d072c072a07290931072807270930092e0724072207210720071f071e071c071a07180716006d07140457092c092b092a00680453006102a602a502a402a3044d005500540053004f004d004b004a004900480047004500430710070f070d070b070a092300410708070607050703003f003e07020700092106fe04410359035706fb02a1043c06f706f306f206f009190917043a06e806e702990297029602950034003206e506e406e30437029406e006de06dc090f06d906d706d506d4002f002d002b00290027029106d106d0042f090e06cd06cb06c9090d06c706c506c306c1042e042d0021030506be028f06bc042506bb0302042406b806b30907090402880286028406a906a806a606a4027f002008fe0419069e069c069a06980415027b027a001c001a068e068c068a0688068606820680067e067c06790011067108f708f50274066f066e066d066c066a066908f2066708ed066608ec08eb0407066308e7066108e6026f026e026c026a065d065c04010658040006550654065302650651064f064d064c026403fe03fd03fc025f025d025c025b064a0649025908e0064503f70643064206410640063f0258063c063a063903f5063603f30635063406320630062e000800040254000202f402520250024e06240622062103e8061b06190249024702430241061403e6023f023c08d506110610060e03e1060d023803dd023502ed060608cf060105ff05fd05fc022f05f4022d08cb08ca022b03d3022508c6021f03d1021c021a0361035e02e902e702e605e505e405e305e2020d020b05df05de03c1020a020301fe01fd05da01f801f405d705d501ed05d401ea01e805d303b9035c05d205d108ad02df01e502de01e203ad03ab034f01de01dc03a903a801d701d505cb05ca05c901d205c701cd01ca01c601c505c505c3039a08a708a605c208a4039301c005bb05ba01bd05af038105ac01b602db02da02d902d8038005a905a805a705a605a5089702d602d502d4033d059a059905980896033c0893) (by decide +kernel) (by decide +kernel)) (z545Ok.routeTo (v:=(q103xRight.drop 130)) (code:=0x0934096009f6078f078e07350733077e077d077c072e0932072b077b095c077a04860726092f072507230779077807770485071d071b07190717009e092d006c0955095409530091092909f2076d0952005700560090008f008e008d0050004e004c008c008b076c008a0046004407650764070e070c07630762007a070907070922070400400077003b007606ff003a0039094f035a092002a206f906f806f4091a06f106ef091806e90916043909130298003800350438003306e60912091106e206e1091006df06dd06db06da06d806d604340433002e002c002a0028029204310430002606cf06ce06cc06ca06c8002506c606c406c2002400230022042c06bf0290090a04260909029d06ba06b906b406b2090502890287028506aa08ff06a706a506a306a206a106a0069f069d069b06990416001f001e001d001b068f068d068b0689068706830681067f067d0014001206bd090c08f6028e042306b706b60409066b06ad09020901041c06ac06ab0900028a066408e80662066002700282026d026b069508fd027d08e20268069304140692069106520650064e03ff027c0690041302610260025e0279001906850684025a08fa06460644067806770676067503f6063e063d063b067400100637000b08f8067206330631062f000e00050255000308de02530251024f0625062308d9024d061c061a024a024802440242061502400613023d08d6061208d4060f000108d3060c0237023608d2060706050602060005fe0233023005f5022e08cc03d5022c0227022608c70220021e021d021b0362035f020f03c705f905f805f705f603d6020e020c05f308c90229022802040222022101fa0211021005ec05d601ee08b401eb01e905e803c9035d05e705e608ae03b401e601e401e303ae03ac035001df01dd08ac08ab01d801d605cc08aa01d401d301cf01ce01cb01c7039d039c05c4039b08a8039801c408a501c201c105bc01bf01be05b005b701ba01b705b6038605b505b4089f01b901b805b3038505b2089805b1059c059b034005ae05ad0383033f033e0894) (by decide +kernel) (by decide +kernel))
def z556 : Cubes := (q104xInput.drop 0)
theorem z556Ok : Cover pMidSeven .small 364 z556 :=
  (q104xDone.slice (offset:=0) (m:=364) (by decide +kernel)).apply (z545Ok.routeTo (v:=(q104xLeft.drop 0)) (code:=0x0a1d0a1c059501a1088e088c019a0196058d01920190018e01810885017e08820a1b0178017602d1087e087c087a02d002cf08780877017308750a19087308710a180a1709cd086e086c09cc016201600533086702cc02cb08640863015a01580156086109ca09c809c4014f014d014b014902c802c6085f085d0a1509c003350334085809bd09bc02c302c208530143013f013d084a0848084609b7084409b409b3013701350130012a012804f4012501230121011f011d011b0119011702bd02ba083d083c09b009ae09ad09ac09aa0a100a0f0a0d0331083a0839032e032d04e80838083708360833083102b304e6082f02b102b0082d082b0829082708260825082408220820081e081c0a0c01060105081a081801030817081609a408140813081208110810080e080c080a080809a309a209a10100099f099e099d099b080508030802080100fb00f800f704c900f400f00a0a0a0800ed00e900e804c500e700e504c400e404c204c100e304bf04be04bd00e207fe04bb00e100e000df00dd00db00d904b800d800d700d600d200d000ce00ca07f9099509930a070a0509900a0304b4032807f407f207f007ee07ec07ea07e807e607e407e207e0098b098a098907dc07da07d807d70a0107d609860985098307d207d007ce07cc098204a904a804a500c3098009ff00bb00b807c707c507c3049b00b000ac00aa00a800a607c1097a07c0097409fa07bd02ac02aa07ba07b807b607b407b207b007ae07ac07aa07a807a6079e096c079d096a079b079909670966079709f707950964078c078a078807860784095f078200a40781077f00a0095a0482095809f50775009900970095009309560770076e095107690767076600870086008400820080007e007c036d0760094e094c075e075d075b09490948046e094500730469075507540467094004640753093f0750074f074e074d074b0749074707450744093e07420740073f093d073e093c073c073b0739093909380937) (by decide +kernel) (by decide +kernel)) (z545Ok.routeTo (v:=(q104xRight.drop 0)) (code:=0x01ab01aa01a901a20890088d01a0019f0889019e0888018f057e0886017f0883017c017901770880087f087d087b056b08790559088408760881017b08740872016e01680870086f086d086b016301610869086802cd08660865015c015b015901570862086009c909c50150014e014c014a02c902c709c2085e0a1609c10146051a085902c4085608550516085401440140013e084b08490847084509b609b50a12013801360131012b012901270126012401220120011e011c011a011802be02bb085c085b083b09af09bf085a09ab09a90a130a0e014509be085702c102b5050f0852085108500834083202c009b8083002b2082e084f082c082a0828084e084d084c08230821081f081d013c013b013a081b081901040843084209a5081508410840083f083e080f080d080b08090a1109b209b1013409a008070806099c099a0804099800fc012f00f9012e00f600f5012c0a0b0a0900ee00ea011604c6011500e604f304c304f204f104c0011401130112011107ff04bc0110010f010e00de00dc00da010d010c010b010a00d300d100cf00cb07fa0996099409920a0609910a0407f807f607f507f307f107ef07ed07eb07e907e707e507e307e1098c07df07de07dd07db07d909880a02098707d507d4098407d307d107cf07cd07cb00c700c600c500c409810a0000bc00b9097c07c607c4049c00b100ad00ab00a900a707c2097b0979097509fb07be02ae02ab07bb07b907b707b507b3097007af07ad07ab07a907a7096e096d096b079c0969079a096809f9079809f807960965078d078b0789078707850783095e00a5095d078000a1095b0483095904810479009a00980096009409570771076f076b076a0768008900880473008500830081007f007d00750471036c036a07bf0978075c09770976046f09730944096f07a507a40941048a048907a3046107a207a107a0079f074c074a0748074607940963074307410793096207920791073d093b073a093a09610790) (by decide +kernel) (by decide +kernel))
def z557 : Cubes := (q114xInput.drop 383)
theorem z557Ok : Cover pMidSeven .small 129 z557 :=
  (q114xDone.slice (offset:=383) (m:=129) (by decide +kernel)).apply (z545Ok.routeTo (v:=(q114xLeft.drop 383)) (code:=0x092404470042003d003c02a0029e043e043d06fa043b04350432090b042206b504210420041f09060283041708fc0411040f027600170013040c08f3040a02fd08f008ee08e90665027308e50404040308e3026203f803f4000c000902f6062a036702f108da061d08d808d703e503e4023903dc03db03da060303d908cd05f0021708c408c303d00214021305ed036003c803c608be03c3020803c0020508bb08b803be01f503bd08b501ef03ba035608b203b703b60353035105cd02e103b3036f03b103af03aa01d903a603a40349039408a208a108a003440343034203880341089e089c05aa037e037c05a405a205a0059d037b0379037605960892033b0370) (by decide +kernel) (by decide +kernel)) (z545Ok.routeTo (v:=(q114xRight.drop 383)) (code:=0x09250448044504440443030c029f043f091b0308091f043602930304042b06c0042a04290908041e04280418027804120410027708f9040d0275067002ff02fe08f408ef08ea02fb040b0406040508e40402026306470257025603f102f7062b03ed02f203eb061e08df062c023e023b023a0609023408d0060402ec03d80219021808c505ef0216021503cd03cc03ca08c108c003c503c402090207020603bf08b901f701f601f308b601f001ec01e708b308b108b00354035205ce02e201e101e003b203b001db01da03a701cc034a039508a3038e038d0345038a038905b803840382089d05ab037f037d089a05a305a1059e0899037a08950597037403730371) (by decide +kernel) (by decide +kernel))
def z558 : Cubes := (q115xInput.drop 0)
theorem z558Ok : Cover pMidSeven .small 166 z558 :=
  (q115xDone.slice (offset:=0) (m:=166) (by decide +kernel)).apply (z545Ok.routeTo (v:=(q115xLeft.drop 0)) (code:=0x01ad09f001a501a401a30592059009ed09ea09e809e6019909e4019401930191058909e10586018b0581058009df09de018501830182057c09dc05730570056e056d056c017d056705640560055a0557055505540553055009d709d60172054a054805460544054209d4053f053e01710170016f016d09d0016c0539016b09ce0167016602ce0535015f052e052c052a05280526052405220521051d051b09c609c3051805140512051009bb050e050d050b05090507050509b90502050004fc04f801330132010804ed02b604ea04e902b409a804e404dc09a604d704d504d304ce00fd00f200cc04b204b1098d04ac04aa00c200c100c000bf04a009fe00be049e00b500b40325049202a9048f0321048e097107b1009d009c047e047d009b047a009209500078094d075f035b094a075a046c031d046b031b0468046209360935006904510927044e0926) (by decide +kernel) (by decide +kernel)) (z545Ok.routeTo (v:=(q115xRight.drop 0)) (code:=0x01ae09f101a8059409ef0593059109ee09eb09e909ec09e709e5019509e3058c058a09e2058b05830582058809e0057f018608870587057d09dd05740579056f09db09da056a056805650561055b05580556056605630562054d054c09d5054b05490547054505430541054009d309d2053d053c09d1055e09d909d809cf0538055d055c0537086a0534052f052d052b052905270525052309cb051e051c09c702ca051905150513051102c5033209ba050c050a0508050605040503050104fd04f904f604f50109033004eb02bc02b902b704e704e504dd04db04d804d604d404cf099904f000cd04b302af04b004ad04ab04a404a304a204a104b5098f049f09fd00b609fc032602ad07bc049003220320048d048c0480047f04940493047c047b0478007b00790074036b094b047002a802a7031e0942031c0315031309470946045401b40943044f044a) (by decide +kernel) (by decide +kernel))
def z559 : Cubes := (q125xInput.drop 220)
theorem z559Ok : Cover pMidSeven .small 243 z559 :=
  (q125xDone.slice (offset:=220) (m:=243) (by decide +kernel)).apply (z545Ok.routeTo (v:=(q125xLeft.drop 220)) (code:=0x01b101ac01a6019d019b088a058f058e0585058401890187057a01800577057605750571017a0a1a01740551054e053a0169016405320530015e015d015401510147051704fe01420141013904ee04ec09a704e204e004de04d90102010100ff00fe04cb00fa00f300ef00eb032c080007fd04b900d500d4098e04ae04a6049d07c907c800b300b200af00ae049509720491048b00a300a2009f07760774077204760474047201b50071006f046a07590758075707560465046307520751045e045c045a0458006e006b006a01b3006600650064006300620450005e005c005a0058005200510449044604420440035806fd06fc091e091d091c06f606f5029c06ec06ea029b029a003600310030042706b0028d028c028b06ae028102800696027e001808fb00160015000f08f1040802720271065a026902670266064b064808e103f9000d000a00070006062d03ee062808dd08dc08db03ea03e9061f024c024b0246024503e2036603650364060b060a08d10232023108ce03d703d40224022305f100000363021205eb05e908c208bf05e105e002020201020001ff01fc01fb05d901f901f203bb035505cf03b508af01d101d001c901c8034e034d034c034b05c608a905c101c305c005bf05bd01bc034805b90347034601bb089b059f037703750372) (by decide +kernel) (by decide +kernel)) (z545Ok.routeTo (v:=(q125xRight.drop 220)) (code:=0x01b2089101a7088f019c088b01980197033a018c018a0188057b057803390338033705720569055f01750552054f053b016a0536033605310520051f015501520a14033304ff04fb04fa04f704ef032f083504e304e104df04da04d204d104d004cd04cc04ca04c804c700ec0997032b04ba07fc04b704b607f704af04a700b7097d0327049a049904980497049603240323031f04880487048409f409f30773047704750761046d00720070031a03190318031703160466031403120311045f045d045b04590715045607130455006709280712071104520060005f005d005b0059044c044b0310030f070103690368030e030d030b030a03090307030606ee06ed06eb09150914003706d306d2030306b1041d090306af0301041b041a06970694040e0300067b067a0673066802fc065f065e065b06590657065603fb02fa02f903fa063803f203f003ef02f802f5062902f303ec062702f0062606200618061703e7061603e303e003df03de02ef02ee060805fb05fa02eb02ea022a08c803d205f203cf03ce05ee03cb05ea02e802e503c208bd08bc05dd05dc08ba05db08b702e405d803bc01f103b805d002e302e005c803a503a303a203a103a0039f039e02dd0399039703960392036e05be03910390038f038c038b038702dc02d7037802d302d2) (by decide +kernel) (by decide +kernel))
def z560 : Cubes := (q133xInput.drop 274)
theorem z560Ok : Cover pMidSeven .small 11 z560 :=
  (q133xDone.slice (offset:=274) (m:=11) (by decide +kernel)).apply (z545Ok.routeTo (v:=(q133xLeft.drop 274)) (code:=0x01af01840153012d02b800f107ca097f00bd097e00ba) (by decide +kernel) (by decide +kernel)) (z545Ok.routeTo (v:=(q133xRight.drop 274)) (code:=0x01b0018d0165014802bf0107032a07fb032900c900c8) (by decide +kernel) (by decide +kernel))
def z561 : Cubes := z546.append 45 z547
theorem z561Ok : Cover pMidSeven .small 294 z561 :=
  z546Ok.append z547Ok
def z562 : Cubes := z548.append 159 z549
theorem z562Ok : Cover pMidSeven .small 193 z562 :=
  z548Ok.append z549Ok
def z563 : Cubes := z550.append 34 z551
theorem z563Ok : Cover pMidSeven .small 67 z563 :=
  z550Ok.append z551Ok
def z564 : Cubes := z552.append 18 z553
theorem z564Ok : Cover pMidSeven .small 19 z564 :=
  z552Ok.append z553Ok
def z565 : Cubes := z554.append 2 z555
theorem z565Ok : Cover pMidSeven .small 384 z565 :=
  z554Ok.append z555Ok
def z566 : Cubes := z556.append 364 z557
theorem z566Ok : Cover pMidSeven .small 493 z566 :=
  z556Ok.append z557Ok
def z567 : Cubes := z558.append 166 z559
theorem z567Ok : Cover pMidSeven .small 409 z567 :=
  z558Ok.append z559Ok
def z568 : Cubes := z561.append 294 z562
theorem z568Ok : Cover pMidSeven .small 487 z568 :=
  z561Ok.append z562Ok
def z569 : Cubes := z563.append 67 z564
theorem z569Ok : Cover pMidSeven .small 86 z569 :=
  z563Ok.append z564Ok
def z570 : Cubes := z565.append 384 z566
theorem z570Ok : Cover pMidSeven .small 877 z570 :=
  z565Ok.append z566Ok
def z571 : Cubes := z567.append 409 z560
theorem z571Ok : Cover pMidSeven .small 420 z571 :=
  z567Ok.append z560Ok
def z572 : Cubes := z568.append 487 z569
theorem z572Ok : Cover pMidSeven .small 573 z572 :=
  z568Ok.append z569Ok
def z573 : Cubes := z570.append 877 z571
theorem z573Ok : Cover pMidSeven .small 1297 z573 :=
  z570Ok.append z571Ok
def z574 : Cubes := z572.append 573 z573
theorem z574Ok : Cover pMidSeven .small 1870 z574 :=
  z572Ok.append z573Ok
def z575 : Cubes := (q30xInput.drop 249)
theorem z575Ok : Cover pMidSeven .small 7 z575 :=
  (q30xDone.slice (a:=249) (m:=7) (by decide +kernel)).cover
def z576 : Cubes := (q31xInput.drop 0)
theorem z576Ok : Cover pMidSeven .small 174 z576 :=
  (q31xDone.slice (a:=0) (m:=174) (by decide +kernel)).cover
def z577 : Cubes := (q75xInput.drop 172)
theorem z577Ok : Cover pMidSeven .small 68 z577 :=
  (q75xDone.slice (a:=172) (m:=68) (by decide +kernel)).cover
def z578 : Cubes := (q79xInput.drop 34)
theorem z578Ok : Cover pMidSeven .small 40 z578 :=
  (q79xDone.slice (a:=34) (m:=40) (by decide +kernel)).cover
def z579 : Cubes := (q81xInput.drop 182)
theorem z579Ok : Cover pMidSeven .small 22 z579 :=
  (q81xDone.slice (a:=182) (m:=22) (by decide +kernel)).cover
def z580 : Cubes := (q83xInput.drop 106)
theorem z580Ok : Cover pMidSeven .small 23 z580 :=
  (q83xDone.slice (a:=106) (m:=23) (by decide +kernel)).cover
def z581 : Cubes := (q84xInput.drop 22)
theorem z581Ok : Cover pMidSeven .small 2 z581 :=
  (q84xDone.slice (a:=22) (m:=2) (by decide +kernel)).cover
def z582 : Cubes := (q88xInput.drop 3)
theorem z582Ok : Cover pMidSeven .small 1 z582 :=
  (q88xDone.slice (a:=3) (m:=1) (by decide +kernel)).cover
def z583 : Cubes := (q104xInput.drop 364)
theorem z583Ok : Cover pMidSeven .small 148 z583 :=
  (q104xDone.slice (offset:=364) (m:=148) (by decide +kernel)).apply (z574Ok.routeTo (v:=(q104xLeft.drop 364)) (code:=0x0045004301b50041003f003c023702350229022802260225022306c901eb06c705a305a106c4036a059f06c106bf06bc034d002d022101e701e6059a0333059606b701a806b4001e001c01e506ae00160012058d01e201e005890586058506a901a305840582058106a706a50194018e057f000d06a000070004057b01d601d501d4018a0697057606920574018606900180017e0231068a056f056e056c068701770174029f056905670168067c01ce0561067a055e06780160015e015c055b015b028b06770676055a0559015906720152067106700151055802840283055301490148066c054f021802790277013f054905470215013d05450138066801360134021002650260025d0541065c025a0658053e053b020b012701c705380654023c053202470246) (by decide +kernel) (by decide +kernel)) (z574Ok.routeTo (v:=(q104xRight.drop 364)) (code:=0x0046006206cd005d005c0059003b023606cc037306cb0372022406ca05a406c806c605a206c5036b06c306c206c006bd059d002e0222059c0337059b059706ba06b8002406b5001f001d059206af001700130310058c06b606ac0587059506aa01a406b3058306a806b206a60195018f058f000e06ad00110005069c02c9057a057902c70698069406930575018706910181017f0232068b05700689056d0688017801750681056a05680169067d0179056b0685055f06790173015f055d055c0172015a0683068206750674016d067301530564067e016a056305550554028201630162055105500219027a02780276054a05480216013e05460139066901370135021106610660065f065e065d065b0540053f053c020f0128053a065505370536053302570539) (by decide +kernel) (by decide +kernel))
def z584 : Cubes := (q105xInput.drop 0)
theorem z584Ok : Cover pMidSeven .small 98 z584 :=
  (q105xDone.slice (offset:=0) (m:=98) (by decide +kernel)).apply (z574Ok.routeTo (v:=(q105xLeft.drop 0)) (code:=0x07420121064f011c064e0740064c064b0646073e064401130111010b01c401c1010100ff00f600f400e900e700e500e300e100df00da00d700d200d000ce00cc04f200c800c600c404ef04e904e800bc04d400b700b404c9020105e9071a009b047904770098070907070095009400920090008f008d045f008a01f905da05d90746074406fd007c007a0078042006fa05c500750071006f00690066005e005a05ba05b905b805b705b606ec06ea06e806e405af06df06dd06d906d706d001ec004705a5) (by decide +kernel) (by decide +kernel)) (z574Ok.routeTo (v:=(q105xRight.drop 0)) (code:=0x01230122074d011d07410120064d011e073f011a052201140112010c051e01c2010a010000f700f500ea00e800e600e400e200e000db00d800d300d100cf00cd00cb00c900c700c505ff0502050100bd00ba00b800b504ee01bf05fa05e6009c047a0478070b070a070800b300b20093009100b1008e00b0008b01be05db07060747074506fe007d007b0079042106fb05c6007600720070006a0067005f005b023901f303e005ca05c906f906eb06e906e505b006f606de06da06d806d106ce006305a6) (by decide +kernel) (by decide +kernel))
def z585 : Cubes := (q115xInput.drop 166)
theorem z585Ok : Cover pMidSeven .small 230 z585 :=
  (q115xDone.slice (offset:=166) (m:=230) (by decide +kernel)).apply (z574Ok.routeTo (v:=(q115xLeft.drop 166)) (code:=0x01240526011b0207052405230645073d073b06430739010d073407320731063101060511050f0626062500fe00fc00fb00dd060b04fe0728072504f704f604f4074b00d405fe04e3071e04de04dd04d9071d00c0074a020304bc071b05ea04b905e805e704b104af0718049c049b049a04990490048f048c048b00a700a6070f00a0047e047d047c047b01fa0456045304430442043404330085043106ff042201bc01bb05c8041f04140413040e040d06f703fd03fc03fa00740073006e006d06f105bd006405bb01ba05b203d503d303ca03c903be03bd03bc039c06dc039a039806db06d506d406d20391038f004f004e004b05a8038403820049022705a00369034a002c002b033d06bb033803340593001b05900019001801e3030e030c030b0307030601de01a60196019106a202e1000c069d01d7018b069901d10577069502b7068d017b00010233068c022f017a02ae02aa068602a602a502a30684016e029b067f01660164021f022e022d022c067b056002960291028e028c0157014e014c014a01450143021e027d022b021c066b066a027402170271026f06660132021406640662021201c8026106590656020c01290254023d025202500249020a024102090651052a0529) (by decide +kernel) (by decide +kernel)) (z574Ok.routeTo (v:=(q115xRight.drop 166)) (code:=0x0125052705250208064a064906480647073c0520073a051d051c073306340736051601c30510062c062b061800fd050800de060c01c004fd0726050505040503072904f304e70721071f04ed04ec04eb04ea04d5072205ec04bd05eb04ba020004c8074904b204b004ae04c704c604c504c404c304c204c104c00710048304bf047f071c04be070e070d05dc045d0454045a04590458045704320743070005cc01bd01f601f405c70427042606fc042506f80424042303fb03f803f703f603f506f2006505bc005805b301ef03d605b103e203e103df03de03dd03dc06ef039b03db06ee06d606ed06d303920390038b038a004c06cf03850383037a023401ea0371034b0345034401e8033a0339033c01a706b106b0058e031301e4058b030d058a06ab058801df030f019702e2019006a1069f069e01d802c802c601d205780696068f068e017c0002000002b2023001d001cf02ab02a702b102b002a402af016f016b0680016701650220029a056202990298029701cd0161028f028d0158014f014d014b014601440142027e066d021d054c054b027502730272027006670133013106650663021301c90262065a0657020d012a0126023e02530251052f024506520240023f052b0650) (by decide +kernel) (by decide +kernel))
def z586 : Cubes := (q125xInput.drop 463)
theorem z586Ok : Cover pMidSeven .small 49 z586 :=
  (q125xDone.slice (offset:=463) (m:=49) (by decide +kernel)).apply (z574Ok.routeTo (v:=(q125xLeft.drop 463)) (code:=0x0170029d016c056502940292015d015601550154015002860556066f066e014701410140027f027b021b021a013c013b0544026a013a02670266022a0130012f012e012d012c012b0258020e0255024e024d024b0534053105300248052e0242052c) (by decide +kernel) (by decide +kernel)) (z574Ok.routeTo (v:=(q125xRight.drop 463)) (code:=0x02a0029e029c0566029502930290028a0289028802870557028501cc01cb02810280055201ca027c054e054d026e026d026c026b026902680543054202640263025f025e025c025b0259053d0256024f0535024c024a01c6065301c502440243052d) (by decide +kernel) (by decide +kernel))
def z587 : Cubes := (q126xInput.drop 0)
theorem z587Ok : Cover pMidSeven .small 401 z587 :=
  (q126xDone.slice (offset:=0) (m:=401) (by decide +kernel)).apply (z574Ok.routeTo (v:=(q126xLeft.drop 0)) (code:=0x052805210641011801170115063e063d063b063907380110074c010e063507350632062f051a062d0109010705170514072f05120102062906280627062406230621061f061d061b050b061a0619061600f900f80613061200f300f1072a00f0060e00eb050604ff060a060806060605060304fb04f900d904f5072400d600ca04f004e504e404e205fb05f805f605f405f2072004e104df04db04da04d700c105ed00be04d204d004ce00b904cb00b604bb04b704b504b30719071705e304ab071605e204a704a504a304a204a005e0049d04970495049304910715048d04890713071200ab0486048500aa00a800a500a300a200a107480099047604750474047304720470046e046c046a009704670096046404620460008c045b04550451045005d7044e044c044a0448044604440440043e043c043a0438008904360088008605d505d305d105cf0083070205cd0701042f042d008200810080007f007e05cb041d041b0419041704150411040f040b0409040704050403040103ff007705c305c105bf03f906f303f303f203f003ee006c03eb03e9006b0068006006f003e503e403e305b505b403da03d803d706e703d403d103cf03cd03cb03c703c503c303c103bf03ba03b806e303b603b503b303b103b003ae03ac03aa03a803a603a403a203a00057039d039903970396039501b901b8038d005500530052005005aa05a9004d01b701b60380037f037d037b00480044004203750040003d003a01b4036e036c0367036503630362036001b301b201b1035e035c035a059e0357035503530351034f0035003301b001af01ae01ad034c0348034603420340002a00280027002501ac0335059806b901ab01aa01a9032d032b032903270325032403220023002200210020031d031b031903170315001a00140311030a030803040302030002fe01a501a201a0019f019e02f8019d02f502f302f102ef02ed058002ea019c02e7019a01980010000f019206a402e306a302e002df02dd02db02d902d702d5057d02d302d102cf057c000b000a0008018d018c0003069b069a02c402c202c00189018801850184018202ba0573017d057102b502b302ac02a801760171) (by decide +kernel) (by decide +kernel)) (z574Ok.routeTo (v:=(q126xRight.drop 0)) (code:=0x011f01190642051f06400116063f0206063c063a063807370637010f06360633051b0630062e05190518010807300515062a0513072e0205050e050d072d072c06220620061e061c050c050a0509061700fa06150614072b061100f206100507060f00ec060d050007270609060704fc0604060204fa04f806010600072304f100c304e6020405fd05fc05f905f705f505f305f105f004e004dc05ef04d804d605ee00bf04d304d104cf04cd04cc04ca020204b804b604b405e504ad05e404ac04aa04a904a804a604a405e104a1049f049e0498049604940492048e0714048a048805df05de04870711048400a9048200a40481048005dd009a01ff01fe01fd01fc01fb0471046f046d046b046904680466046504630461045e045c01f80452070505d8044f044d044b0449044704450441043f043d043b0439043707040435008705d605d405d205d00084070305ce01f70430042e042c042b042a0429042801f5041e041c041a0418041604120410040c040a0408040604040402040003fe05c405c205c006f506f403f405be03f103ef03ed03ec03ea03e803e7006103e6023b023a023801f201f101f003d901ee01ed06e603d203d003ce03cc03c803c603c403c203c003bb03b903b706e206e103b403b206e003af03ad03ab03a903a703a503a303a1039f039e05ae05ad05ac05ab03940393038e00560054038c00510389038803870386004a038105a7037e037c03790378037703760374003e03700039036f036d03680366036406be0361003800370036035f035d035b035903580356035403520350034e0034003200310030002f01e90349034703430341033f0029033e0026033b03360599033203310330032f032e032c032a032803260594032303210320031f031e0591031c031a0318031603140015031201e1030903050303030102ff02fd02fc01a102fb02fa02f902f702f602f402f202f002ee02ec02eb02e902e8019b019902e602e5019301dd02e401dc01db01da02de02dc02da02d802d6057e02d402d202d002ce02cd02cc000902cb000602ca01d901d302c502c302c102bf02be02bd02bc018302bb02b902b8057202b602b402ad02a902a202a1) (by decide +kernel) (by decide +kernel))
def z588 : Cubes := (q133xInput.drop 285)
theorem z588Ok : Cover pMidSeven .small 9 z588 :=
  (q133xDone.slice (offset:=285) (m:=9) (by decide +kernel)).apply (z574Ok.routeTo (v:=(q133xLeft.drop 285)) (code:=0x00ef00ee00ed00d500bb009f009e070c009d) (by decide +kernel) (by decide +kernel)) (z574Ok.routeTo (v:=(q133xRight.drop 285)) (code:=0x01050104010300dc00c200ad00af00ae00ac) (by decide +kernel) (by decide +kernel))
def z589 : Cubes := z575.append 7 z576
theorem z589Ok : Cover pMidSeven .small 181 z589 :=
  z575Ok.append z576Ok
def z590 : Cubes := z577.append 68 z578
theorem z590Ok : Cover pMidSeven .small 108 z590 :=
  z577Ok.append z578Ok
def z591 : Cubes := z579.append 22 z580
theorem z591Ok : Cover pMidSeven .small 45 z591 :=
  z579Ok.append z580Ok
def z592 : Cubes := z581.append 2 z582
theorem z592Ok : Cover pMidSeven .small 3 z592 :=
  z581Ok.append z582Ok
def z593 : Cubes := z583.append 148 z584
theorem z593Ok : Cover pMidSeven .small 246 z593 :=
  z583Ok.append z584Ok
def z594 : Cubes := z585.append 230 z586
theorem z594Ok : Cover pMidSeven .small 279 z594 :=
  z585Ok.append z586Ok
def z595 : Cubes := z587.append 401 z588
theorem z595Ok : Cover pMidSeven .small 410 z595 :=
  z587Ok.append z588Ok
def z596 : Cubes := z589.append 181 z590
theorem z596Ok : Cover pMidSeven .small 289 z596 :=
  z589Ok.append z590Ok
def z597 : Cubes := z591.append 45 z592
theorem z597Ok : Cover pMidSeven .small 48 z597 :=
  z591Ok.append z592Ok
def z598 : Cubes := z593.append 246 z594
theorem z598Ok : Cover pMidSeven .small 525 z598 :=
  z593Ok.append z594Ok
def z599 : Cubes := z596.append 289 z597
theorem z599Ok : Cover pMidSeven .small 337 z599 :=
  z596Ok.append z597Ok
def z600 : Cubes := z598.append 525 z595
theorem z600Ok : Cover pMidSeven .small 935 z600 :=
  z598Ok.append z595Ok
def z601 : Cubes := z599.append 337 z600
theorem z601Ok : Cover pMidSeven .small 1272 z601 :=
  z599Ok.append z600Ok
def z602 : Cubes := (q31xInput.drop 174)
theorem z602Ok : Cover pMidSeven .small 82 z602 :=
  (q31xDone.slice (a:=174) (m:=82) (by decide +kernel)).cover
def z603 : Cubes := (q32xInput.drop 0)
theorem z603Ok : Cover pMidSeven .small 17 z603 :=
  (q32xDone.slice (a:=0) (m:=17) (by decide +kernel)).cover
def z604 : Cubes := (q75xInput.drop 240)
theorem z604Ok : Cover pMidSeven .small 4 z604 :=
  (q75xDone.slice (a:=240) (m:=4) (by decide +kernel)).cover
def z605 : Cubes := (q79xInput.drop 74)
theorem z605Ok : Cover pMidSeven .small 38 z605 :=
  (q79xDone.slice (a:=74) (m:=38) (by decide +kernel)).cover
def z606 : Cubes := (q81xInput.drop 204)
theorem z606Ok : Cover pMidSeven .small 18 z606 :=
  (q81xDone.slice (a:=204) (m:=18) (by decide +kernel)).cover
def z607 : Cubes := (q83xInput.drop 129)
theorem z607Ok : Cover pMidSeven .small 10 z607 :=
  (q83xDone.slice (a:=129) (m:=10) (by decide +kernel)).cover
def z608 : Cubes := (q84xInput.drop 24)
theorem z608Ok : Cover pMidSeven .small 1 z608 :=
  (q84xDone.slice (a:=24) (m:=1) (by decide +kernel)).cover
def z609 : Cubes := (q105xInput.drop 98)
theorem z609Ok : Cover pMidSeven .small 126 z609 :=
  (q105xDone.slice (offset:=98) (m:=126) (by decide +kernel)).apply (z601Ok.routeTo (v:=(q105xLeft.drop 98)) (code:=0x014c032c024500ad032b0240032a0327032504ea04e9009f0320009604db04da031c008e031a04d10089008504c70315008304bd007e0232007b023102300078006f006b0069011c030a011b04ac0309049e0303006403020061005f011a02fb02f902f8005604f004ef0470004f00490047003f003d003b0039003500320030002e02dd02dc02d901fc01fb0029002702c900f502c801ef01e702b002af001c001a0018001701480136013402a802a701c7010a000d0143013001bb0386038401ad0009012e037200010106028f00db01040103012b013b027302720270034f026a01380137026200bc00b8015a025300b601580150024d02490247) (by decide +kernel) (by decide +kernel)) (z601Ok.routeTo (v:=(q105xRight.drop 98)) (code:=0x014d00b300b100ae024404ee02430328032604eb00a200a004e7009704e204e10239009904d304d20093008603170316008f0080007f007d007c007a0079008c0070006c006a022c031300f703120311030b022a006504f30062006000f602fc02fa0492006304f1005504710050004a00480040003e003c003a003600330031002f02e6043e02e500430042002a0028002302db041a01f002b202b102ca001d001b001901df001602ae013501d701d301d102a400110144013303a202a202960295000f0140000300020290037000dc01a70284012c013c0281018c027d0350026b013a0123026300bd00b90340012200b7025200b50331032d0248) (by decide +kernel) (by decide +kernel))
def z610 : Cubes := (q115xInput.drop 396)
theorem z610Ok : Cover pMidSeven .small 116 z610 :=
  (q115xDone.slice (offset:=396) (m:=116) (by decide +kernel)).apply (z601Ok.routeTo (v:=(q115xLeft.drop 396)) (code:=0x037e01aa037b029303780007037601a9037300e00004014101a6013f012d01a3028c036e036d036c036a0368019b00d9036603640363028a028800d7019a013d0198028303610195035d00d300d0035c027b0190027a027900ce02770276018d00ff018b03580189018701850181017f00c80355035400c500c40178035101750173026900c200c00267034c012a012902660265017101390348012701250124016e016c0261016a0169025e03460344016703420164025d025b0259016300fc0162033e0161033c015f033a015d0255015b0338033701550154024e033503330152024c032e024a) (by decide +kernel) (by decide +kernel)) (z601Ok.routeTo (v:=(q115xRight.drop 396)) (code:=0x037f037d037c037a0379037702920375037400e1000501a8029101a4013e0371028d036f01a101a0019d0369019c00da03670365028b0362028900d8028602850199010201970360035e00d400d10192035b0191035a018f00cf0278018e0101010002710359018a00cd018601820180017e0356017d00c6017c026c035201760174034e00c300c10268034d00bf00be034b034a017202640349012801260170016f016d016b026000bb0168034703450343016601650341025c025a025800fd0257033f0256033d0160033b015e0339015c0254015602510250024f0336033403300151032f024b) (by decide +kernel) (by decide +kernel))
def z611 : Cubes := (q116xInput.drop 0)
theorem z611Ok : Cover pMidSeven .small 262 z611 :=
  (q116xDone.slice (offset:=0) (m:=262) (by decide +kernel)).apply (z601Ok.routeTo (v:=(q116xLeft.drop 0)) (code:=0x023f00aa00a40329023c04ed04ec04e604e504e3009c023804de04dc00940092009004d8031b023704d004ce04cc02360235008704ca04c80084023404c404c304c104bf04f7008100760073007204bb04b904b7031004b4022b04b104f4006e022704af022404ae011d022004ad04aa04a804a604a404a304a1049f0067049c049a021d0497005c049602fe02fd0219049404930490048e048c048a04880486048404820480047e047c047a04780476047400590215046e0214046b021304680466046404630210020e00520051004d014f014e020902070115045e045c045a04590457045504530451044f0044044a020500410447044404430440002d011101ff02da043c043b0439043704350433043102d401fd042c042a042802cc0425042301fa01f800250024041e01f601f501f2041b04190416041501ee041304110410040e040c040a0408040604040402040003fe03fc03fb01eb01e902ba03f602b803f403f303f103ef03ed02b303ea03e803e601e601e4002201e201e103e1001f001e01dd01db01d403db03da03d903d703d603d403d203d003ce01cd03cb03c903c703c503c401cb03c203c003be00150013001201c901c501c403b703b503b303b203b003ae03ac03aa03a802a303a503a4000e01bc01ba03a1029a039e01b7039c0399039700e9039601b1039501af03920390038e038c038a00e50388038700e201ac038200080380) (by decide +kernel) (by decide +kernel)) (z601Ok.routeTo (v:=(q116xRight.drop 0)) (code:=0x0242024100a50120023e03240323032204e804e4009d011f031f04dd009504d9009104df00f8011e04d704cf04cd008b008a008804cb04c904c604c504d604d504c204c004d404f50077022d031404bc04ba04b804b604b504b304b204b00229022802260225022300680221022204ab04a904a704a5030804a204a0049d021e049b04990498005d0300021a0118021b049502180491048f048d048b04890487048504830481047f047d047b047904770475005a0216046f046d046c046a04690467046502120211020f020d020c004e020b02e7011702080116045f045d045b046104580456045404520450044e044b020602df0448044502de04410201011202000110043d01fe043a04380436043404320430042f042d042b042904270426042404220420002601f7041f0149041c01f3010e01f1041702c602c50414041201f4040f040d040b0409040704050403040103ff03fd01ec03fa01ea03f803f702b903f501e803f203f003ee03ec03eb03e903e703e501e503e4002003e303e201e003e001de01dc01d501cf01ce03df03d803de03d503d303d103cf03cd03cc03ca03c803c601cc02ab03c303c103bf03bd001403bc010c01c603b803bb03b603b401c203b103af03ad03ab03a903a703a601be01bd03a3029f029c029b039f0299039d039a039800ea01b301b201b0039403930391038f038d038b00e6038901ae00e30294038301ab0381) (by decide +kernel) (by decide +kernel))
def z612 : Cubes := (q126xInput.drop 401)
theorem z612Ok : Cover pMidSeven .small 111 z612 :=
  (q126xDone.slice (offset:=401) (m:=111) (by decide +kernel)).apply (z601Ok.routeTo (v:=(q126xLeft.drop 401)) (code:=0x030603040066005e030102ff02f602f402f202f002ee0057047304f202ea02e804720053004b00460045046002e302e1044c04490446044200380037003402d702d502d2042e02cf02cd002c002b02cb041d041802c302c102c002be03f902bb02b602b4002101da01d901d801d603dd03dc01d002a901ca02a603ba03b900f300f200f100f001bf02a001320131029d03a001b80298039b00ee00ed00eb00e800e700e40385012f01a501a2036b00df00dd00000282027f00d6035f00d500d2027400cc00cb026e00ca00c900c7017a0353017700ba0121015701530332) (by decide +kernel) (by decide +kernel)) (z601Ok.routeTo (v:=(q126xRight.drop 401)) (code:=0x03070305021f021c005b011902f702f502f302f102ef005802ed02ec02eb02e902170054004c0462020a011402e402e2044d02e001130204043f0203020202d802d602d302d102d002ce042101f9010f014a02c702c402c201ed02bf02bd02bc02b702b501e3014701460145010d02ad01d202ac02aa0010010b01c802a500f401c301c101c0010902a1000c0142029e01b9010801b601b500ef01b400ec0297000b000a010700060105028e019f019e00de0287019602800194027e0193027c027501880357026f01840183026d017b017900fe025f015900fb00fa00f9) (by decide +kernel) (by decide +kernel))
def z613 : Cubes := (q127xInput.drop 0)
theorem z613Ok : Cover pMidSeven .small 19 z613 :=
  (q127xDone.slice (offset:=0) (m:=19) (by decide +kernel)).apply (z601Ok.routeTo (v:=(q127xLeft.drop 0)) (code:=0x014b00b200af00ab00a800a600a300a1009e009a0321031d0318008204f600750074030e030c) (by decide +kernel) (by decide +kernel)) (z601Ok.routeTo (v:=(q127xRight.drop 0)) (code:=0x00b4024600b000ac00a900a7023d023b023a009b04e0031e0319023304be022f022e030f030d) (by decide +kernel) (by decide +kernel))
def z614 : Cubes := (q133xInput.drop 294)
theorem z614Ok : Cover pMidSeven .small 2 z614 :=
  (q133xDone.slice (offset:=294) (m:=2) (by decide +kernel)).apply (z601Ok.routeTo (v:=(q133xLeft.drop 294)) (code:=0x008d006d) (by decide +kernel) (by decide +kernel)) (z601Ok.routeTo (v:=(q133xRight.drop 294)) (code:=0x00980071) (by decide +kernel) (by decide +kernel))
def z615 : Cubes := z602.append 82 z603
theorem z615Ok : Cover pMidSeven .small 99 z615 :=
  z602Ok.append z603Ok
def z616 : Cubes := z604.append 4 z605
theorem z616Ok : Cover pMidSeven .small 42 z616 :=
  z604Ok.append z605Ok
def z617 : Cubes := z606.append 18 z607
theorem z617Ok : Cover pMidSeven .small 28 z617 :=
  z606Ok.append z607Ok
def z618 : Cubes := z608.append 1 z609
theorem z618Ok : Cover pMidSeven .small 127 z618 :=
  z608Ok.append z609Ok
def z619 : Cubes := z610.append 116 z611
theorem z619Ok : Cover pMidSeven .small 378 z619 :=
  z610Ok.append z611Ok
def z620 : Cubes := z612.append 111 z613
theorem z620Ok : Cover pMidSeven .small 130 z620 :=
  z612Ok.append z613Ok
def z621 : Cubes := z615.append 99 z616
theorem z621Ok : Cover pMidSeven .small 141 z621 :=
  z615Ok.append z616Ok
def z622 : Cubes := z617.append 28 z618
theorem z622Ok : Cover pMidSeven .small 155 z622 :=
  z617Ok.append z618Ok
def z623 : Cubes := z619.append 378 z620
theorem z623Ok : Cover pMidSeven .small 508 z623 :=
  z619Ok.append z620Ok
def z624 : Cubes := z621.append 141 z622
theorem z624Ok : Cover pMidSeven .small 296 z624 :=
  z621Ok.append z622Ok
def z625 : Cubes := z623.append 508 z614
theorem z625Ok : Cover pMidSeven .small 510 z625 :=
  z623Ok.append z614Ok
def z626 : Cubes := z624.append 296 z625
theorem z626Ok : Cover pMidSeven .small 806 z626 :=
  z624Ok.append z625Ok
def z627 : Cubes := (q32xInput.drop 17)
theorem z627Ok : Cover pMidSeven .small 49 z627 :=
  (q32xDone.slice (a:=17) (m:=49) (by decide +kernel)).cover
def z628 : Cubes := (q75xInput.drop 244)
theorem z628Ok : Cover pMidSeven .small 1 z628 :=
  (q75xDone.slice (a:=244) (m:=1) (by decide +kernel)).cover
def z629 : Cubes := (q79xInput.drop 112)
theorem z629Ok : Cover pMidSeven .small 18 z629 :=
  (q79xDone.slice (a:=112) (m:=18) (by decide +kernel)).cover
def z630 : Cubes := (q81xInput.drop 222)
theorem z630Ok : Cover pMidSeven .small 4 z630 :=
  (q81xDone.slice (a:=222) (m:=4) (by decide +kernel)).cover
def z631 : Cubes := (q83xInput.drop 139)
theorem z631Ok : Cover pMidSeven .small 2 z631 :=
  (q83xDone.slice (a:=139) (m:=2) (by decide +kernel)).cover
def z632 : Cubes := (q84xInput.drop 25)
theorem z632Ok : Cover pMidSeven .small 1 z632 :=
  (q84xDone.slice (a:=25) (m:=1) (by decide +kernel)).cover
def z633 : Cubes := (q105xInput.drop 224)
theorem z633Ok : Cover pMidSeven .small 204 z633 :=
  (q105xDone.slice (offset:=224) (m:=204) (by decide +kernel)).apply (z626Ok.routeTo (v:=(q105xLeft.drop 224)) (code:=0x029f005b029b0059005500500295031802940292029100480290032500470046028e028d028b0289028602840316028202800315027e026b026a0269026802670266031002650263030e00fd003a026202610260025f030d030c0035030b025b00f8025802560254025203090250024c0306024903050032024502430241023f023d02380227021f021e021d02f1021c021a02190218021702ed002402e9020f00e1001f02e800dc020602040202020101ff02e401fd01fb01f901f701f501ef01ed01e8001d001b01e201e00017001301c602d201c501c401c301c201c101c001bf01be01bd01bc02cf02ce00ce02cd01bb01ba01b901b802cc01b701b602cb0007000502c702c502c301ae01ad01ab01a901a701a502c101a301a101a0019e019d0003019b019901970195019301920190007500be02b6017802b502b402b302b20177017602b10175017401730170016f016e016d02b0009f009200910073016b016602ab016402aa0161015f015a015801560154014f014d014c008e006e006d006c013b013a013901380137013601350134012f02a2) (by decide +kernel) (by decide +kernel)) (z626Ok.routeTo (v:=(q105xRight.drop 224)) (code:=0x005f005c029c005a00560051029a02990298031a004f004e0319004d004c004b028f0317028c028a02870285010f02830281027f0042027a027902780277027602750312027401070272003e003b02710270026f026e026d00370036025d025c025a0259025702550253030a0251024d024b024a024800390246024402420240023e0034022802340233023202310230022e022d022c022b02f70025002302f200e9002700a8020702e70205020302e6020002e501fe01fc01fa01f801f602e001ee01e90022001c01e301e10018001401dd02d701dc01db01da01d901d601d501d401d301d201d101d001cf01ce01cd01cc02d601cb01ca01c901c801c702d5000d000c02c802c602c401af02c201ac01aa01a801a601a402c001a202bf019f00c60004019c019a01980196019402bd0191018f018c0189018802ba02b9018702b8018600c00185018401830182017f017e02b7017d017c00a100960095016c00bb02ad02ac0165016301620160015b0159015701550150014e00b6008f00b4014901480146014501440143014201410140013f013002a3) (by decide +kernel) (by decide +kernel))
def z634 : Cubes := (q116xInput.drop 262)
theorem z634Ok : Cover pMidSeven .small 102 z634 :=
  (q116xDone.slice (offset:=262) (m:=102) (by decide +kernel)).apply (z626Ok.routeTo (v:=(q116xLeft.drop 262)) (code:=0x006200610125032100600122031f005e005d011d031b0297011b02930049011800440114008b00430112031302730105003c010401020100026400fa00f900f6024f024e03030301003300f300f2002c00a900ef02fc02fb022f02f800ee002a02f30221021b02ee002000df00dd02e201f401e40016001500d400d300d202da02d801d7000e02d300cf02d0000a00660008009e01b502be00c7009c00020001009900a4009702bc018d02bb007600a0009302a800b8015c014a00b3013c00b2008d00ae00ad012c012a0128) (by decide +kernel) (by decide +kernel)) (z626Ok.routeTo (v:=(q116xRight.drop 262)) (code:=0x0127032301260322012401230121031e0320011e031d00520296011a004a011900450115008c01130288031403110106003d008500860101030f00fb008300f7030803070304030200f500f40247002d023a00f002fd023502fa02f902f600eb02f400e502f002ef020e001e020802e302e1001a00d700d600d5001202db007e02d901d8000f02d400d102d1000b000900cd0006007b00c900c800a500c400c3009a000000a200c2018e00c1007700bc009402a902a700b7014b0064006f006302a500af006b012d012b0129) (by decide +kernel) (by decide +kernel))
def z635 : Cubes := (q127xInput.drop 19)
theorem z635Ok : Cover pMidSeven .small 97 z635 :=
  (q127xDone.slice (offset:=19) (m:=97) (by decide +kernel)).apply (z626Ok.routeTo (v:=(q127xLeft.drop 19)) (code:=0x02a00120029d00580057005301160110010d00410040010a0109027d027c003f0087010300fe0084003800310030002f002e002b02fe02360229022502f5022400290028022300e600e4021500e202140212021002eb02ea0021020c020a00de020901f201f001ec01ea00da01e701e502de001901de02dd02dc00d002ca00cb009d00ca02c901b401b201b0009b0098018a018000bf017b01790171006500ba0169016802af02ae015d01520151009002a6013d013200b00131012e00ac00ab00aa) (by decide +kernel) (by decide +kernel)) (z626Ok.routeTo (v:=(q127xRight.drop 19)) (code:=0x02a1029e011f031c011c005401170111010e010c010b008a008901080088027b0324026c00ff00fc025e030002ff023c023b00f102390237022a022600ed00ec00ea00e800e702220220021600e302ec021302110082002600e0020d020b0081008001f301f102df01eb00db00d901e6007f00d801df00110010007d00cc00a700a6007c007a007901b301b100c500a3018b018100780074017a017200bd0072016a007100b90167015e0153007000b50147013e013300b102a4006a006900680067) (by decide +kernel) (by decide +kernel))
def z636 : Cubes := z627.append 49 z628
theorem z636Ok : Cover pMidSeven .small 50 z636 :=
  z627Ok.append z628Ok
def z637 : Cubes := z629.append 18 z630
theorem z637Ok : Cover pMidSeven .small 22 z637 :=
  z629Ok.append z630Ok
def z638 : Cubes := z631.append 2 z632
theorem z638Ok : Cover pMidSeven .small 3 z638 :=
  z631Ok.append z632Ok
def z639 : Cubes := z633.append 204 z634
theorem z639Ok : Cover pMidSeven .small 306 z639 :=
  z633Ok.append z634Ok
def z640 : Cubes := z636.append 50 z637
theorem z640Ok : Cover pMidSeven .small 72 z640 :=
  z636Ok.append z637Ok
def z641 : Cubes := z638.append 3 z639
theorem z641Ok : Cover pMidSeven .small 309 z641 :=
  z638Ok.append z639Ok
def z642 : Cubes := z640.append 72 z641
theorem z642Ok : Cover pMidSeven .small 381 z642 :=
  z640Ok.append z641Ok
def z643 : Cubes := z642.append 381 z635
theorem z643Ok : Cover pMidSeven .small 478 z643 :=
  z642Ok.append z635Ok
def z644 : Cubes := (q32xInput.drop 66)
theorem z644Ok : Cover pMidSeven .small 16 z644 :=
  (q32xDone.slice (a:=66) (m:=16) (by decide +kernel)).cover
def z645 : Cubes := (q79xInput.drop 130)
theorem z645Ok : Cover pMidSeven .small 15 z645 :=
  (q79xDone.slice (a:=130) (m:=15) (by decide +kernel)).cover
def z646 : Cubes := (q83xInput.drop 141)
theorem z646Ok : Cover pMidSeven .small 4 z646 :=
  (q83xDone.slice (a:=141) (m:=4) (by decide +kernel)).cover
def z647 : Cubes := (q84xInput.drop 26)
theorem z647Ok : Cover pMidSeven .small 2 z647 :=
  (q84xDone.slice (a:=26) (m:=2) (by decide +kernel)).cover
def z648 : Cubes := (q88xInput.drop 4)
theorem z648Ok : Cover pMidSeven .small 2 z648 :=
  (q88xDone.slice (a:=4) (m:=2) (by decide +kernel)).cover
def z649 : Cubes := (q105xInput.drop 428)
theorem z649Ok : Cover pMidSeven .small 53 z649 :=
  (q105xDone.slice (offset:=428) (m:=53) (by decide +kernel)).apply (z643Ok.routeTo (v:=(q105xLeft.drop 428)) (code:=0x002c01150022001d016f016e0019016c016801d301670014016001ca00f0015f015b0159015701c501c40154014b003b014a014901b801b601b1003a0146014401ab01a901a600080038013901370136019a01980130019201910190018c018a018700320031011d0183) (by decide +kernel) (by decide +kernel)) (z643Ok.routeTo (v:=(q105xRight.drop 428)) (code:=0x002d00290023001e01710111001c001b0169001501d00016016601cd00130165015c015a015801c6015500e901c201510150014f01c100d401bc01ae01ad014501ac01aa01a70009013d013c013b013a019b01990131012701950194018d018b01880120011f01850184) (by decide +kernel) (by decide +kernel))
def z650 : Cubes := (q116xInput.drop 364)
theorem z650Ok : Cover pMidSeven .small 77 z650 :=
  (q116xDone.slice (offset:=364) (m:=77) (by decide +kernel)).apply (z643Ok.routeTo (v:=(q116xLeft.drop 364)) (code:=0x0027002401d90110010e01d701080017016b0104010300fe00fc01d401d10043016300f40012004a00e800e700e500e0001101c700da000f01be000d003c00cf01b701b401b200c800c200be00bc00b600b4000a00b0013f013e01a000a900a300a1009f009d01350134019f00030133004700940085012f012c0128007d007c0067018e018901210044003300570055011c0181004c017f017d) (by decide +kernel) (by decide +kernel)) (z643Ok.routeTo (v:=(q116xRight.drop 364)) (code:=0x0028011301da0170010f010a0109001801060105016a00ff00fd01d501d20164004200f501c900ea015e003f00e600e100db01c80156001001bf01bb003d00d000ca01b501b300c900c300bf00bd00b701a500b301a4000601a100ae00aa00a400a200a0009e00040098009700960002019d019c008600010000012901260193003500660123012200580034011e00560182011b011a004b017e) (by decide +kernel) (by decide +kernel))
def z651 : Cubes := (q127xInput.drop 116)
theorem z651Ok : Cover pMidSeven .small 109 z651 :=
  (q127xDone.slice (offset:=116) (m:=109) (by decide +kernel)).apply (z643Ok.routeTo (v:=(q127xLeft.drop 116)) (code:=0x0048017b002f0179002e002a01dd01750026002501db017300210020001f010d010b001a01d6010001ce01cc00fb00fa00f800f600f300f100ef00ed00eb00e400e200de00dc00d800d600d5015201c0014c01bd01ba00d300d100cd00cb00c601b0000c00c401af00c000ba00b800b5014300b1014101a3000701a200ad00ab00a700a5009b0099019e013200920090008e008c008a0088008700830081007f0197012d01960046007a00780076007400720070006e018f006b012400690045006400620060005e005c005a018600530051004f004d01190117) (by decide +kernel) (by decide +kernel)) (z643Ok.routeTo (v:=(q127xRight.drop 116)) (code:=0x0049017c0030017a0178002b017701760116017401dc01140112017201d8016d010c01070102010101cf00410162016100f900f701cb00f2004000ee00ec015d00e300df00dd00d900d701c30153014e014d000e003e01b900d200ce00cc00c7014800c5000b014700c100bb00b901a8003900b20142014000af0005013800ac00a800a6009c009a0095003700930091008f008d008b00890036008400820080007e012e012b012a007b00790077007500730071006f006d006c0125006a0068006500630061005f005d005b0059005400520050004e01800118) (by decide +kernel) (by decide +kernel))
def z652 : Cubes := z644.append 16 z645
theorem z652Ok : Cover pMidSeven .small 31 z652 :=
  z644Ok.append z645Ok
def z653 : Cubes := z646.append 4 z647
theorem z653Ok : Cover pMidSeven .small 6 z653 :=
  z646Ok.append z647Ok
def z654 : Cubes := z648.append 2 z649
theorem z654Ok : Cover pMidSeven .small 55 z654 :=
  z648Ok.append z649Ok
def z655 : Cubes := z650.append 77 z651
theorem z655Ok : Cover pMidSeven .small 186 z655 :=
  z650Ok.append z651Ok
def z656 : Cubes := z652.append 31 z653
theorem z656Ok : Cover pMidSeven .small 37 z656 :=
  z652Ok.append z653Ok
def z657 : Cubes := z654.append 55 z655
theorem z657Ok : Cover pMidSeven .small 241 z657 :=
  z654Ok.append z655Ok
def z658 : Cubes := z656.append 37 z657
theorem z658Ok : Cover pMidSeven .small 278 z658 :=
  z656Ok.append z657Ok
def z659 : Cubes := (q32xInput.drop 82)
theorem z659Ok : Cover pMidSeven .small 13 z659 :=
  (q32xDone.slice (a:=82) (m:=13) (by decide +kernel)).cover
def z660 : Cubes := (q79xInput.drop 145)
theorem z660Ok : Cover pMidSeven .small 15 z660 :=
  (q79xDone.slice (a:=145) (m:=15) (by decide +kernel)).cover
def z661 : Cubes := (q83xInput.drop 145)
theorem z661Ok : Cover pMidSeven .small 4 z661 :=
  (q83xDone.slice (a:=145) (m:=4) (by decide +kernel)).cover
def z662 : Cubes := (q84xInput.drop 28)
theorem z662Ok : Cover pMidSeven .small 2 z662 :=
  (q84xDone.slice (a:=28) (m:=2) (by decide +kernel)).cover
def z663 : Cubes := (q88xInput.drop 6)
theorem z663Ok : Cover pMidSeven .small 1 z663 :=
  (q88xDone.slice (a:=6) (m:=1) (by decide +kernel)).cover
def z664 : Cubes := (q105xInput.drop 481)
theorem z664Ok : Cover pMidSeven .small 13 z664 :=
  (q105xDone.slice (offset:=481) (m:=13) (by decide +kernel)).apply (z658Ok.routeTo (v:=(q105xLeft.drop 481)) (code:=0x000601010096008f000200e500e2007f00110065005e005d005c) (by decide +kernel) (by decide +kernel)) (z658Ok.routeTo (v:=(q105xRight.drop 481)) (code:=0x00070050009900900003008b00000080006b0066005f00aa00a9) (by decide +kernel) (by decide +kernel))
def z665 : Cubes := (q116xInput.drop 441)
theorem z665Ok : Cover pMidSeven .small 71 z665 :=
  (q116xDone.slice (offset:=441) (m:=71) (by decide +kernel)).apply (z658Ok.routeTo (v:=(q116xLeft.drop 441)) (code:=0x010000fe00fc00fa004d000400f900f7002300f500f300f1004700010017008c00ec0045004400e900e70085003f003e00e100df003900dd007e007d007c0037003600d600d4007500d2007100700033003200ce00cc00ca00c9006d00c700c5006c00c2006a003000c100bf00bd002e00ba00b60068002d00b500b300b1006400620061002800ad00ab00600025) (by decide +kernel) (by decide +kernel)) (z658Ok.routeTo (v:=(q116xRight.drop 441)) (code:=0x009800ff00fd00fb004e0005004c00f8009500f600f400f2004800ef008d00ee00ed00eb008a00ea00e8008600e60015008400e000de003800dc00d900d80013007b00d700d5003400d3007200d100d0006f00cf00cd00cb0031006e00c800c600c400c300120069002f00c000be00bc00bb00b700100067002c00b400b200af0063002a002900ae00ac00270026) (by decide +kernel) (by decide +kernel))
def z666 : Cubes := (q117xInput.drop 0)
theorem z666Ok : Cover pMidSeven .small 21 z666 :=
  (q117xDone.slice (offset:=0) (m:=21) (by decide +kernel)).apply (z658Ok.routeTo (v:=(q117xLeft.drop 0)) (code:=0x0021000c0111010e000b000a005a010a005901090107000900560105005500240008001a005301020052) (by decide +kernel) (by decide +kernel)) (z658Ok.routeTo (v:=(q117xRight.drop 0)) (code:=0x0022001e0112010f00a8010d001c010b00a700a60108005800570106010400a10054001b009e0103009b) (by decide +kernel) (by decide +kernel))
def z667 : Cubes := (q127xInput.drop 225)
theorem z667Ok : Cover pMidSeven .small 34 z667 :=
  (q127xDone.slice (offset:=225) (m:=34) (by decide +kernel)).apply (z658Ok.routeTo (v:=(q127xLeft.drop 225)) (code:=0x0115000e011401130110001d00a400a2009f009c0051004f00940092004b0049008e00f0004300410040008700e3003d0082003b003a00da003500780076007300b800b0) (by decide +kernel) (by decide +kernel)) (z658Ok.routeTo (v:=(q127xRight.drop 225)) (code:=0x0020000f001f000d005b010c00a500a300a0009d009a0097001900930091004a00180046008900420088001600e400140083003c008100db007a00790077007400b9002b) (by decide +kernel) (by decide +kernel))
def z668 : Cubes := z659.append 13 z660
theorem z668Ok : Cover pMidSeven .small 28 z668 :=
  z659Ok.append z660Ok
def z669 : Cubes := z661.append 4 z662
theorem z669Ok : Cover pMidSeven .small 6 z669 :=
  z661Ok.append z662Ok
def z670 : Cubes := z663.append 1 z664
theorem z670Ok : Cover pMidSeven .small 14 z670 :=
  z663Ok.append z664Ok
def z671 : Cubes := z665.append 71 z666
theorem z671Ok : Cover pMidSeven .small 92 z671 :=
  z665Ok.append z666Ok
def z672 : Cubes := z668.append 28 z669
theorem z672Ok : Cover pMidSeven .small 34 z672 :=
  z668Ok.append z669Ok
def z673 : Cubes := z670.append 14 z671
theorem z673Ok : Cover pMidSeven .small 106 z673 :=
  z670Ok.append z671Ok
def z674 : Cubes := z672.append 34 z673
theorem z674Ok : Cover pMidSeven .small 140 z674 :=
  z672Ok.append z673Ok
def z675 : Cubes := z674.append 140 z667
theorem z675Ok : Cover pMidSeven .small 174 z675 :=
  z674Ok.append z667Ok
def z676 : Cubes := (q32xInput.drop 95)
theorem z676Ok : Cover pMidSeven .small 9 z676 :=
  (q32xDone.slice (a:=95) (m:=9) (by decide +kernel)).cover
def z677 : Cubes := (q79xInput.drop 160)
theorem z677Ok : Cover pMidSeven .small 8 z677 :=
  (q79xDone.slice (a:=160) (m:=8) (by decide +kernel)).cover
def z678 : Cubes := (q83xInput.drop 149)
theorem z678Ok : Cover pMidSeven .small 3 z678 :=
  (q83xDone.slice (a:=149) (m:=3) (by decide +kernel)).cover
def z679 : Cubes := (q84xInput.drop 30)
theorem z679Ok : Cover pMidSeven .small 1 z679 :=
  (q84xDone.slice (a:=30) (m:=1) (by decide +kernel)).cover
def z680 : Cubes := (q105xInput.drop 494)
theorem z680Ok : Cover pMidSeven .small 18 z680 :=
  (q105xDone.slice (offset:=494) (m:=18) (by decide +kernel)).apply (z675Ok.routeTo (v:=(q105xLeft.drop 494)) (code:=0x005a00920010004f004e004d004c004b004a004900480047003c003b003a003900260038) (by decide +kernel) (by decide +kernel)) (z675Ok.routeTo (v:=(q105xRight.drop 494)) (code:=0x0060002a005700560055009100540090008f00530052008e0043004200410040003f003e) (by decide +kernel) (by decide +kernel))
def z681 : Cubes := (q106xInput.drop 0)
theorem z681Ok : Cover pMidSeven .small 22 z681 :=
  (q106xDone.slice (offset:=0) (m:=22) (by decide +kernel)).apply (z675Ok.routeTo (v:=(q106xLeft.drop 0)) (code:=0x00ad0084007c00a50079007800a40077006e00a100a0006d009f006c006a002b009800610012005e0095005d) (by decide +kernel) (by decide +kernel)) (z675Ok.routeTo (v:=(q106xRight.drop 0)) (code:=0x008b0088000100a7007f007e00a6007d000000760075007400a20073002d00170067006600640063009b0062) (by decide +kernel) (by decide +kernel))
def z682 : Cubes := (q117xInput.drop 21)
theorem z682Ok : Cover pMidSeven .small 28 z682 :=
  (q117xDone.slice (offset:=21) (m:=28) (by decide +kernel)).apply (z675Ok.routeTo (v:=(q117xLeft.drop 21)) (code:=0x001e000a00aa0007000500040085000200210020007a0018002e00710015002c0099002900960093005b0027003d00370035003300310030) (by decide +kernel) (by decide +kernel)) (z675Ok.routeTo (v:=(q117xRight.drop 21)) (code:=0x001f000b00ab00a9000600a8001b00030080007b0019002f00a300720016009e009a0097005f009400280044008d008c0036003400320022) (by decide +kernel) (by decide +kernel))
def z683 : Cubes := (q127xInput.drop 259)
theorem z683Ok : Cover pMidSeven .small 19 z683 :=
  (q127xDone.slice (offset:=259) (m:=19) (by decide +kernel)).apply (z675Ok.routeTo (v:=(q127xLeft.drop 259)) (code:=0x001c00ac0008008900860082001a006f006b001400680065005c005800500045002500240023) (by decide +kernel) (by decide +kernel)) (z675Ok.routeTo (v:=(q127xRight.drop 259)) (code:=0x001d000c0009008a0087008300810070009d009c006900130011005900510046000f000e000d) (by decide +kernel) (by decide +kernel))
def z684 : Cubes := z676.append 9 z677
theorem z684Ok : Cover pMidSeven .small 17 z684 :=
  z676Ok.append z677Ok
def z685 : Cubes := z678.append 3 z679
theorem z685Ok : Cover pMidSeven .small 4 z685 :=
  z678Ok.append z679Ok
def z686 : Cubes := z680.append 18 z681
theorem z686Ok : Cover pMidSeven .small 40 z686 :=
  z680Ok.append z681Ok
def z687 : Cubes := z682.append 28 z683
theorem z687Ok : Cover pMidSeven .small 47 z687 :=
  z682Ok.append z683Ok
def z688 : Cubes := z684.append 17 z685
theorem z688Ok : Cover pMidSeven .small 21 z688 :=
  z684Ok.append z685Ok
def z689 : Cubes := z686.append 40 z687
theorem z689Ok : Cover pMidSeven .small 87 z689 :=
  z686Ok.append z687Ok
def z690 : Cubes := z688.append 21 z689
theorem z690Ok : Cover pMidSeven .small 108 z690 :=
  z688Ok.append z689Ok
def z691 : Cubes := (q32xInput.drop 104)
theorem z691Ok : Cover pMidSeven .small 1 z691 :=
  (q32xDone.slice (a:=104) (m:=1) (by decide +kernel)).cover
def z692 : Cubes := (q79xInput.drop 168)
theorem z692Ok : Cover pMidSeven .small 3 z692 :=
  (q79xDone.slice (a:=168) (m:=3) (by decide +kernel)).cover
def z693 : Cubes := (q83xInput.drop 152)
theorem z693Ok : Cover pMidSeven .small 4 z693 :=
  (q83xDone.slice (a:=152) (m:=4) (by decide +kernel)).cover
def z694 : Cubes := (q106xInput.drop 22)
theorem z694Ok : Cover pMidSeven .small 18 z694 :=
  (q106xDone.slice (offset:=22) (m:=18) (by decide +kernel)).apply (z690Ok.routeTo (v:=(q106xLeft.drop 22)) (code:=0x00680055005400040066006500510050004d000000490063006100460045005e005c0041) (by decide +kernel) (by decide +kernel)) (z690Ok.routeTo (v:=(q106xRight.drop 22)) (code:=0x0056006900050011006700530003000200100001004b00640062006000480047005d0042) (by decide +kernel) (by decide +kernel))
def z695 : Cubes := (q117xInput.drop 49)
theorem z695Ok : Cover pMidSeven .small 17 z695 :=
  (q117xDone.slice (offset:=49) (m:=17) (by decide +kernel)).apply (z690Ok.routeTo (v:=(q117xLeft.drop 49)) (code:=0x0008006a00060035001400330031002f002b00270044002400190017003e005b0059) (by decide +kernel) (by decide +kernel)) (z690Ok.routeTo (v:=(q117xRight.drop 49)) (code:=0x0058003c00570036004c004a00320030002c0028005f000e001a0018003f003d005a) (by decide +kernel) (by decide +kernel))
def z696 : Cubes := (q127xInput.drop 278)
theorem z696Ok : Cover pMidSeven .small 19 z696 :=
  (q127xDone.slice (offset:=278) (m:=19) (by decide +kernel)).apply (z690Ok.routeTo (v:=(q127xLeft.drop 278)) (code:=0x006b0012003b004f00390037000f002d0029002500230021001f001e001d001b004300150040) (by decide +kernel) (by decide +kernel)) (z690Ok.routeTo (v:=(q127xRight.drop 278)) (code:=0x000700130052003a004e00380034002e002a0026000d00220020000c000b001c000a00160009) (by decide +kernel) (by decide +kernel))
def z697 : Cubes := z691.append 1 z692
theorem z697Ok : Cover pMidSeven .small 4 z697 :=
  z691Ok.append z692Ok
def z698 : Cubes := z693.append 4 z694
theorem z698Ok : Cover pMidSeven .small 22 z698 :=
  z693Ok.append z694Ok
def z699 : Cubes := z695.append 17 z696
theorem z699Ok : Cover pMidSeven .small 36 z699 :=
  z695Ok.append z696Ok
def z700 : Cubes := z697.append 4 z698
theorem z700Ok : Cover pMidSeven .small 26 z700 :=
  z697Ok.append z698Ok
def z701 : Cubes := z700.append 26 z699
theorem z701Ok : Cover pMidSeven .small 62 z701 :=
  z700Ok.append z699Ok
def z702 : Cubes := (q32xInput.drop 105)
theorem z702Ok : Cover pMidSeven .small 4 z702 :=
  (q32xDone.slice (a:=105) (m:=4) (by decide +kernel)).cover
def z703 : Cubes := (q79xInput.drop 171)
theorem z703Ok : Cover pMidSeven .small 1 z703 :=
  (q79xDone.slice (a:=171) (m:=1) (by decide +kernel)).cover
def z704 : Cubes := (q83xInput.drop 156)
theorem z704Ok : Cover pMidSeven .small 4 z704 :=
  (q83xDone.slice (a:=156) (m:=4) (by decide +kernel)).cover
def z705 : Cubes := (q106xInput.drop 40)
theorem z705Ok : Cover pMidSeven .small 6 z705 :=
  (q106xDone.slice (offset:=40) (m:=6) (by decide +kernel)).apply (z701Ok.routeTo (v:=(q106xLeft.drop 40)) (code:=0x0014001300260010000d0020) (by decide +kernel) (by decide +kernel)) (z701Ok.routeTo (v:=(q106xRight.drop 40)) (code:=0x00170016003a000200370022) (by decide +kernel) (by decide +kernel))
def z706 : Cubes := (q117xInput.drop 66)
theorem z706Ok : Cover pMidSeven .small 14 z706 :=
  (q117xDone.slice (offset:=66) (m:=14) (by decide +kernel)).apply (z701Ok.routeTo (v:=(q117xLeft.drop 66)) (code:=0x0004003c00280018001500380035000a00330031002f00090008001a) (by decide +kernel) (by decide +kernel)) (z701Ok.routeTo (v:=(q117xRight.drop 66)) (code:=0x002a003d00290019003b0039000c0034001f00320030002e002c001b) (by decide +kernel) (by decide +kernel))
def z707 : Cubes := (q127xInput.drop 297)
theorem z707Ok : Cover pMidSeven .small 11 z707 :=
  (q127xDone.slice (offset:=297) (m:=11) (by decide +kernel)).apply (z701Ok.routeTo (v:=(q127xLeft.drop 297)) (code:=0x00060000000300110024000f0036000b002d001d001c) (by decide +kernel) (by decide +kernel)) (z701Ok.routeTo (v:=(q127xRight.drop 297)) (code:=0x000700050012002700250023000e00210001001e002b) (by decide +kernel) (by decide +kernel))
def z708 : Cubes := z702.append 4 z703
theorem z708Ok : Cover pMidSeven .small 5 z708 :=
  z702Ok.append z703Ok
def z709 : Cubes := z704.append 4 z705
theorem z709Ok : Cover pMidSeven .small 10 z709 :=
  z704Ok.append z705Ok
def z710 : Cubes := z706.append 14 z707
theorem z710Ok : Cover pMidSeven .small 25 z710 :=
  z706Ok.append z707Ok
def z711 : Cubes := z708.append 5 z709
theorem z711Ok : Cover pMidSeven .small 15 z711 :=
  z708Ok.append z709Ok
def z712 : Cubes := z711.append 15 z710
theorem z712Ok : Cover pMidSeven .small 40 z712 :=
  z711Ok.append z710Ok
def z713 : Cubes := (q32xInput.drop 109)
theorem z713Ok : Cover pMidSeven .small 2 z713 :=
  (q32xDone.slice (a:=109) (m:=2) (by decide +kernel)).cover
def z714 : Cubes := (q79xInput.drop 172)
theorem z714Ok : Cover pMidSeven .small 1 z714 :=
  (q79xDone.slice (a:=172) (m:=1) (by decide +kernel)).cover
def z715 : Cubes := (q83xInput.drop 160)
theorem z715Ok : Cover pMidSeven .small 1 z715 :=
  (q83xDone.slice (a:=160) (m:=1) (by decide +kernel)).cover
def z716 : Cubes := (q106xInput.drop 46)
theorem z716Ok : Cover pMidSeven .small 9 z716 :=
  (q106xDone.slice (offset:=46) (m:=9) (by decide +kernel)).apply (z712Ok.routeTo (v:=(q106xLeft.drop 46)) (code:=0x001c0002000100180025001400130004000f) (by decide +kernel) (by decide +kernel)) (z712Ok.routeTo (v:=(q106xRight.drop 46)) (code:=0x0026000300050019000000160020001f001d) (by decide +kernel) (by decide +kernel))
def z717 : Cubes := (q117xInput.drop 80)
theorem z717Ok : Cover pMidSeven .small 6 z717 :=
  (q117xDone.slice (offset:=80) (m:=6) (by decide +kernel)).apply (z712Ok.routeTo (v:=(q117xLeft.drop 80)) (code:=0x000800070006000d000a0010) (by decide +kernel) (by decide +kernel)) (z712Ok.routeTo (v:=(q117xRight.drop 80)) (code:=0x0027001b001a000e0021001e) (by decide +kernel) (by decide +kernel))
def z718 : Cubes := (q127xInput.drop 308)
theorem z718Ok : Cover pMidSeven .small 5 z718 :=
  (q127xDone.slice (offset:=308) (m:=5) (by decide +kernel)).apply (z712Ok.routeTo (v:=(q127xLeft.drop 308)) (code:=0x0024000b002200150011) (by decide +kernel) (by decide +kernel)) (z712Ok.routeTo (v:=(q127xRight.drop 308)) (code:=0x0017000c002300090012) (by decide +kernel) (by decide +kernel))
def z719 : Cubes := z713.append 2 z714
theorem z719Ok : Cover pMidSeven .small 3 z719 :=
  z713Ok.append z714Ok
def z720 : Cubes := z715.append 1 z716
theorem z720Ok : Cover pMidSeven .small 10 z720 :=
  z715Ok.append z716Ok
def z721 : Cubes := z717.append 6 z718
theorem z721Ok : Cover pMidSeven .small 11 z721 :=
  z717Ok.append z718Ok
def z722 : Cubes := z719.append 3 z720
theorem z722Ok : Cover pMidSeven .small 13 z722 :=
  z719Ok.append z720Ok
def z723 : Cubes := z722.append 13 z721
theorem z723Ok : Cover pMidSeven .small 24 z723 :=
  z722Ok.append z721Ok
def z724 : Cubes := (q32xInput.drop 111)
theorem z724Ok : Cover pMidSeven .small 1 z724 :=
  (q32xDone.slice (a:=111) (m:=1) (by decide +kernel)).cover
def z725 : Cubes := (q83xInput.drop 161)
theorem z725Ok : Cover pMidSeven .small 3 z725 :=
  (q83xDone.slice (a:=161) (m:=3) (by decide +kernel)).cover
def z726 : Cubes := (q106xInput.drop 55)
theorem z726Ok : Cover pMidSeven .small 6 z726 :=
  (q106xDone.slice (offset:=55) (m:=6) (by decide +kernel)).apply (z723Ok.routeTo (v:=(q106xLeft.drop 55)) (code:=0x0001000c0010000b00080013) (by decide +kernel) (by decide +kernel)) (z723Ok.routeTo (v:=(q106xRight.drop 55)) (code:=0x0003001200110000000a0014) (by decide +kernel) (by decide +kernel))
def z727 : Cubes := (q117xInput.drop 86)
theorem z727Ok : Cover pMidSeven .small 2 z727 :=
  (q117xDone.slice (offset:=86) (m:=2) (by decide +kernel)).apply (z723Ok.routeTo (v:=(q117xLeft.drop 86)) (code:=0x0016000e) (by decide +kernel) (by decide +kernel)) (z723Ok.routeTo (v:=(q117xRight.drop 86)) (code:=0x00170015) (by decide +kernel) (by decide +kernel))
def z728 : Cubes := (q127xInput.drop 313)
theorem z728Ok : Cover pMidSeven .small 4 z728 :=
  (q127xDone.slice (offset:=313) (m:=4) (by decide +kernel)).apply (z723Ok.routeTo (v:=(q127xLeft.drop 313)) (code:=0x000f0006000d0004) (by decide +kernel) (by decide +kernel)) (z723Ok.routeTo (v:=(q127xRight.drop 313)) (code:=0x0009000700050002) (by decide +kernel) (by decide +kernel))
def z729 : Cubes := z724.append 1 z725
theorem z729Ok : Cover pMidSeven .small 4 z729 :=
  z724Ok.append z725Ok
def z730 : Cubes := z726.append 6 z727
theorem z730Ok : Cover pMidSeven .small 8 z730 :=
  z726Ok.append z727Ok
def z731 : Cubes := z729.append 4 z730
theorem z731Ok : Cover pMidSeven .small 12 z731 :=
  z729Ok.append z730Ok
def z732 : Cubes := z731.append 12 z728
theorem z732Ok : Cover pMidSeven .small 16 z732 :=
  z731Ok.append z728Ok
def z733 : Cubes := (q106xInput.drop 61)
theorem z733Ok : Cover pMidSeven .small 5 z733 :=
  (q106xDone.slice (offset:=61) (m:=5) (by decide +kernel)).apply (z732Ok.routeTo (v:=(q106xLeft.drop 61)) (code:=0x000200070006000a000c) (by decide +kernel) (by decide +kernel)) (z732Ok.routeTo (v:=(q106xRight.drop 61)) (code:=0x000300080000000b000d) (by decide +kernel) (by decide +kernel))
def z734 : Cubes := (q117xInput.drop 88)
theorem z734Ok : Cover pMidSeven .small 2 z734 :=
  (q117xDone.slice (offset:=88) (m:=2) (by decide +kernel)).apply (z732Ok.routeTo (v:=(q117xLeft.drop 88)) (code:=0x00050004) (by decide +kernel) (by decide +kernel)) (z732Ok.routeTo (v:=(q117xRight.drop 88)) (code:=0x000f000e) (by decide +kernel) (by decide +kernel))
def z735 : Cubes := (q127xInput.drop 317)
theorem z735Ok : Cover pMidSeven .small 1 z735 :=
  (q127xDone.slice (offset:=317) (m:=1) (by decide +kernel)).apply (z732Ok.routeTo (v:=(q127xLeft.drop 317)) (code:=0x0001) (by decide +kernel) (by decide +kernel)) (z732Ok.routeTo (v:=(q127xRight.drop 317)) (code:=0x0009) (by decide +kernel) (by decide +kernel))
def z736 : Cubes := z733.append 5 z734
theorem z736Ok : Cover pMidSeven .small 7 z736 :=
  z733Ok.append z734Ok
def z737 : Cubes := z736.append 7 z735
theorem z737Ok : Cover pMidSeven .small 8 z737 :=
  z736Ok.append z735Ok
def z738 : Cubes := (q83xInput.drop 164)
theorem z738Ok : Cover pMidSeven .small 2 z738 :=
  (q83xDone.slice (a:=164) (m:=2) (by decide +kernel)).cover
def z739 : Cubes := (q106xInput.drop 66)
theorem z739Ok : Cover pMidSeven .small 3 z739 :=
  (q106xDone.slice (offset:=66) (m:=3) (by decide +kernel)).apply (z737Ok.routeTo (v:=(q106xLeft.drop 66)) (code:=0x000700010000) (by decide +kernel) (by decide +kernel)) (z737Ok.routeTo (v:=(q106xRight.drop 66)) (code:=0x000400060005) (by decide +kernel) (by decide +kernel))
def z740 : Cubes := (q127xInput.drop 318)
theorem z740Ok : Cover pMidSeven .small 1 z740 :=
  (q127xDone.slice (offset:=318) (m:=1) (by decide +kernel)).apply (z737Ok.routeTo (v:=(q127xLeft.drop 318)) (code:=0x0002) (by decide +kernel) (by decide +kernel)) (z737Ok.routeTo (v:=(q127xRight.drop 318)) (code:=0x0003) (by decide +kernel) (by decide +kernel))
def z741 : Cubes := z738.append 2 z739
theorem z741Ok : Cover pMidSeven .small 5 z741 :=
  z738Ok.append z739Ok
def z742 : Cubes := z741.append 5 z740
theorem z742Ok : Cover pMidSeven .small 6 z742 :=
  z741Ok.append z740Ok
def z743 : Cubes := (q83xInput.drop 166)
theorem z743Ok : Cover pMidSeven .small 1 z743 :=
  (q83xDone.slice (a:=166) (m:=1) (by decide +kernel)).cover
def z744 : Cubes := (q106xInput.drop 69)
theorem z744Ok : Cover pMidSeven .small 3 z744 :=
  (q106xDone.slice (offset:=69) (m:=3) (by decide +kernel)).apply (z742Ok.routeTo (v:=(q106xLeft.drop 69)) (code:=0x000000050002) (by decide +kernel) (by decide +kernel)) (z742Ok.routeTo (v:=(q106xRight.drop 69)) (code:=0x000100040003) (by decide +kernel) (by decide +kernel))
def z745 : Cubes := z743.append 1 z744
theorem z745Ok : Cover pMidSeven .small 4 z745 :=
  z743Ok.append z744Ok
def z746 : Cubes := (q106xInput.drop 72)
theorem z746Ok : Cover pMidSeven .small 2 z746 :=
  (q106xDone.slice (offset:=72) (m:=2) (by decide +kernel)).apply (z745Ok.routeTo (v:=(q106xLeft.drop 72)) (code:=0x00030001) (by decide +kernel) (by decide +kernel)) (z745Ok.routeTo (v:=(q106xRight.drop 72)) (code:=0x00000002) (by decide +kernel) (by decide +kernel))
def z747 : Cubes := (q83xInput.drop 167)
theorem z747Ok : Cover pMidSeven .small 1 z747 :=
  (q83xDone.slice (a:=167) (m:=1) (by decide +kernel)).cover
def z748 : Cubes := (q106xInput.drop 74)
theorem z748Ok : Cover pMidSeven .small 1 z748 :=
  (q106xDone.slice (offset:=74) (m:=1) (by decide +kernel)).apply (z746Ok.routeTo (v:=(q106xLeft.drop 74)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z746Ok.routeTo (v:=(q106xRight.drop 74)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z749 : Cubes := z747.append 1 z748
theorem z749Ok : Cover pMidSeven .small 2 z749 :=
  z747Ok.append z748Ok
def z750 : Cubes := (q106xInput.drop 75)
theorem z750Ok : Cover pMidSeven .small 1 z750 :=
  (q106xDone.slice (offset:=75) (m:=1) (by decide +kernel)).apply (z749Ok.routeTo (v:=(q106xLeft.drop 75)) (code:=0x0001) (by decide +kernel) (by decide +kernel)) (z749Ok.routeTo (v:=(q106xRight.drop 75)) (code:=0x0000) (by decide +kernel) (by decide +kernel))
theorem complete : Certified pMidSeven .small (start pMidSeven .small) :=
  z750Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenSevenSmall
