import FreeOrder.FullInfo.FivePost.B0001
import FreeOrder.FullInfo.FivePost.B0002
import FreeOrder.FullInfo.FivePost.B0003
import FreeOrder.FullInfo.FivePost.B0004
import FreeOrder.FullInfo.FivePost.B0005
import FreeOrder.FullInfo.FivePost.B0006
import FreeOrder.FullInfo.FivePost.B0007
import FreeOrder.FullInfo.FivePost.B0008
import FreeOrder.FullInfo.FivePost.B0009
import FreeOrder.FullInfo.FivePost.B0010
import FreeOrder.FullInfo.FivePost.B0011
import FreeOrder.FullInfo.FivePost.B0012
import FreeOrder.FullInfo.FivePost.B0013
import FreeOrder.FullInfo.FivePost.B0014
import FreeOrder.FullInfo.FivePost.B0015
import FreeOrder.FullInfo.FivePost.B0016
import FreeOrder.FullInfo.FivePost.B0017
import FreeOrder.FullInfo.FivePost.B0018
import FreeOrder.FullInfo.FivePost.B0019
import FreeOrder.FullInfo.FivePost.B0020
import FreeOrder.FullInfo.FivePost.B0021
import FreeOrder.FullInfo.FivePost.B0022
import FreeOrder.FullInfo.FivePost.B0023
import FreeOrder.FullInfo.FivePost.B0024
import FreeOrder.FullInfo.FivePost.B0025
import FreeOrder.FullInfo.FivePost.B0026
import FreeOrder.FullInfo.FivePost.B0027
import FreeOrder.FullInfo.FivePost.B0028
import FreeOrder.FullInfo.FivePost.B0029
import FreeOrder.FullInfo.FivePost.B0030
import FreeOrder.FullInfo.FivePost.B0031
import FreeOrder.FullInfo.FivePost.B0032
import FreeOrder.FullInfo.FivePost.B0033
import FreeOrder.FullInfo.FivePost.B0034
import FreeOrder.FullInfo.FivePost.B0035
import FreeOrder.FullInfo.FivePost.B0036
import FreeOrder.FullInfo.FivePost.B0037
import FreeOrder.FullInfo.FivePost.B0038
import FreeOrder.FullInfo.FivePost.B0039
import FreeOrder.FullInfo.FivePost.B0040
import FreeOrder.FullInfo.FivePost.B0041
import FreeOrder.FullInfo.FivePost.B0042
import FreeOrder.FullInfo.FivePost.B0043
import FreeOrder.FullInfo.FivePost.B0044
import FreeOrder.FullInfo.FivePost.B0045
import FreeOrder.FullInfo.FivePost.B0046
import FreeOrder.FullInfo.FivePost.B0047
import FreeOrder.FullInfo.FivePost.B0048
import FreeOrder.FullInfo.FivePost.B0049
import FreeOrder.FullInfo.FivePost.B0050
import FreeOrder.FullInfo.FivePost.B0051
import FreeOrder.FullInfo.FivePost.B0052
import FreeOrder.FullInfo.FivePost.B0053
import FreeOrder.FullInfo.FivePost.B0054
import FreeOrder.FullInfo.FivePost.B0055
import FreeOrder.FullInfo.FivePost.B0056
import FreeOrder.FullInfo.FivePost.B0057
import FreeOrder.FullInfo.FivePost.B0058
import FreeOrder.FullInfo.FivePost.B0059
import FreeOrder.FullInfo.FivePost.B0060
import FreeOrder.FullInfo.FivePost.B0061
import FreeOrder.FullInfo.FivePost.B0062
import FreeOrder.FullInfo.FivePost.B0063
import FreeOrder.FullInfo.FivePost.Raw000
import FreeOrder.FullInfo.FivePost.Raw001
import FreeOrder.FullInfo.MidFivePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFivePost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q1xInput.drop 0)
theorem z1Ok : Cover pMidFive .post 16 z1 :=
  (q1xDone.slice (a:=0) (m:=16) (by decide +kernel)).cover
def z2 : Cubes := (q43xInput.drop 0)
theorem z2Ok : Cover pMidFive .post 18 z2 :=
  (q43xDone.slice (a:=0) (m:=18) (by decide +kernel)).cover
def z3 : Cubes := z1.append 16 z2
theorem z3Ok : Cover pMidFive .post 34 z3 :=
  z1Ok.append z2Ok
def z4 : Cubes := (q1xInput.drop 16)
theorem z4Ok : Cover pMidFive .post 35 z4 :=
  (q1xDone.slice (a:=16) (m:=35) (by decide +kernel)).cover
def z5 : Cubes := (q43xInput.drop 18)
theorem z5Ok : Cover pMidFive .post 18 z5 :=
  (q43xDone.slice (a:=18) (m:=18) (by decide +kernel)).cover
def z6 : Cubes := (q64xInput.drop 0)
theorem z6Ok : Cover pMidFive .post 6 z6 :=
  (q64xDone.slice (offset:=0) (m:=6) (by decide +kernel)).apply (z3Ok.routeTo (v:=(q64xLeft.drop 0)) (code:=0x00210020001d001a00180014) (by decide +kernel) (by decide +kernel)) (z3Ok.routeTo (v:=(q64xRight.drop 0)) (code:=0x000f000e001e000c000a0015) (by decide +kernel) (by decide +kernel))
def z7 : Cubes := (q86xInput.drop 0)
theorem z7Ok : Cover pMidFive .post 11 z7 :=
  (q86xDone.slice (offset:=0) (m:=11) (by decide +kernel)).apply (z3Ok.routeTo (v:=(q86xLeft.drop 0)) (code:=0x000d0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel)) (z3Ok.routeTo (v:=(q86xRight.drop 0)) (code:=0x001f001c001b000b0019001700160013001200110010) (by decide +kernel) (by decide +kernel))
def z8 : Cubes := z4.append 35 z5
theorem z8Ok : Cover pMidFive .post 53 z8 :=
  z4Ok.append z5Ok
def z9 : Cubes := z6.append 6 z7
theorem z9Ok : Cover pMidFive .post 17 z9 :=
  z6Ok.append z7Ok
def z10 : Cubes := z8.append 53 z9
theorem z10Ok : Cover pMidFive .post 70 z10 :=
  z8Ok.append z9Ok
def z11 : Cubes := (q1xInput.drop 51)
theorem z11Ok : Cover pMidFive .post 59 z11 :=
  (q1xDone.slice (a:=51) (m:=59) (by decide +kernel)).cover
def z12 : Cubes := (q43xInput.drop 36)
theorem z12Ok : Cover pMidFive .post 42 z12 :=
  (q43xDone.slice (a:=36) (m:=42) (by decide +kernel)).cover
def z13 : Cubes := (q64xInput.drop 6)
theorem z13Ok : Cover pMidFive .post 13 z13 :=
  (q64xDone.slice (offset:=6) (m:=13) (by decide +kernel)).apply (z10Ok.routeTo (v:=(q64xLeft.drop 6)) (code:=0x0031002f0039001a004400420040003e003c0004002400010023) (by decide +kernel) (by decide +kernel)) (z10Ok.routeTo (v:=(q64xRight.drop 6)) (code:=0x00320030001c001b00160011000d000900060005000300020000) (by decide +kernel) (by decide +kernel))
def z14 : Cubes := (q77xInput.drop 0)
theorem z14Ok : Cover pMidFive .post 14 z14 :=
  (q77xDone.slice (offset:=0) (m:=14) (by decide +kernel)).apply (z10Ok.routeTo (v:=(q77xLeft.drop 0)) (code:=0x001d003a00450017004300140010000f000c000b00080007003d003b) (by decide +kernel) (by decide +kernel)) (z10Ok.routeTo (v:=(q77xRight.drop 0)) (code:=0x001e002e002d0019002c00150041002a003f00290028002700260025) (by decide +kernel) (by decide +kernel))
def z15 : Cubes := (q86xInput.drop 11)
theorem z15Ok : Cover pMidFive .post 8 z15 :=
  (q86xDone.slice (offset:=11) (m:=8) (by decide +kernel)).apply (z10Ok.routeTo (v:=(q86xLeft.drop 11)) (code:=0x00210020001f001800130012000e000a) (by decide +kernel) (by decide +kernel)) (z10Ok.routeTo (v:=(q86xRight.drop 11)) (code:=0x0022003400330038002b003700360035) (by decide +kernel) (by decide +kernel))
def z16 : Cubes := z11.append 59 z12
theorem z16Ok : Cover pMidFive .post 101 z16 :=
  z11Ok.append z12Ok
def z17 : Cubes := z13.append 13 z14
theorem z17Ok : Cover pMidFive .post 27 z17 :=
  z13Ok.append z14Ok
def z18 : Cubes := z16.append 101 z17
theorem z18Ok : Cover pMidFive .post 128 z18 :=
  z16Ok.append z17Ok
def z19 : Cubes := z18.append 128 z15
theorem z19Ok : Cover pMidFive .post 136 z19 :=
  z18Ok.append z15Ok
def z20 : Cubes := (q1xInput.drop 110)
theorem z20Ok : Cover pMidFive .post 81 z20 :=
  (q1xDone.slice (a:=110) (m:=81) (by decide +kernel)).cover
def z21 : Cubes := (q43xInput.drop 78)
theorem z21Ok : Cover pMidFive .post 63 z21 :=
  (q43xDone.slice (a:=78) (m:=63) (by decide +kernel)).cover
def z22 : Cubes := (q64xInput.drop 19)
theorem z22Ok : Cover pMidFive .post 34 z22 :=
  (q64xDone.slice (offset:=19) (m:=34) (by decide +kernel)).apply (z19Ok.routeTo (v:=(q64xLeft.drop 19)) (code:=0x006400630037008700610060005e005c002e005b007f00590028005600530023007c0050007a004d0078001b004700160076001100740043000e0041000b003d00050001) (by decide +kernel) (by decide +kernel)) (z19Ok.routeTo (v:=(q64xRight.drop 19)) (code:=0x003a0039003800350034003300860030002f0085002c007e00290057007d00240021007b001f004e0079001c004800170077001200750073000f0072000c000700060002) (by decide +kernel) (by decide +kernel))
def z23 : Cubes := (q77xInput.drop 14)
theorem z23Ok : Cover pMidFive .post 27 z23 :=
  (q77xDone.slice (offset:=14) (m:=27) (by decide +kernel)).apply (z19Ok.routeTo (v:=(q77xLeft.drop 14)) (code:=0x0031002d002b002a00260025006e00220020006d001e0082001d008100190015001300800010000d0068000a00660009000800040003) (by decide +kernel) (by decide +kernel)) (z19Ok.routeTo (v:=(q77xRight.drop 14)) (code:=0x00710070005a006f0058005500540051008400520083004f006c004c00490044006b0046006a0069004200670040003f003e0065003b) (by decide +kernel) (by decide +kernel))
def z24 : Cubes := (q86xInput.drop 19)
theorem z24Ok : Cover pMidFive .post 7 z24 :=
  (q86xDone.slice (offset:=19) (m:=7) (by decide +kernel)).apply (z19Ok.routeTo (v:=(q86xLeft.drop 19)) (code:=0x003600320027001a001800140000) (by decide +kernel) (by decide +kernel)) (z19Ok.routeTo (v:=(q86xRight.drop 19)) (code:=0x0062005f005d004b004a0045003c) (by decide +kernel) (by decide +kernel))
def z25 : Cubes := z20.append 81 z21
theorem z25Ok : Cover pMidFive .post 144 z25 :=
  z20Ok.append z21Ok
def z26 : Cubes := z22.append 34 z23
theorem z26Ok : Cover pMidFive .post 61 z26 :=
  z22Ok.append z23Ok
def z27 : Cubes := z25.append 144 z26
theorem z27Ok : Cover pMidFive .post 205 z27 :=
  z25Ok.append z26Ok
def z28 : Cubes := z27.append 205 z24
theorem z28Ok : Cover pMidFive .post 212 z28 :=
  z27Ok.append z24Ok
def z29 : Cubes := (q1xInput.drop 191)
theorem z29Ok : Cover pMidFive .post 65 z29 :=
  (q1xDone.slice (a:=191) (m:=65) (by decide +kernel)).cover
def z30 : Cubes := (q2xInput.drop 0)
theorem z30Ok : Cover pMidFive .post 69 z30 :=
  (q2xDone.slice (a:=0) (m:=69) (by decide +kernel)).cover
def z31 : Cubes := (q43xInput.drop 141)
theorem z31Ok : Cover pMidFive .post 66 z31 :=
  (q43xDone.slice (a:=141) (m:=66) (by decide +kernel)).cover
def z32 : Cubes := (q64xInput.drop 53)
theorem z32Ok : Cover pMidFive .post 31 z32 :=
  (q64xDone.slice (offset:=53) (m:=31) (by decide +kernel)).apply (z28Ok.routeTo (v:=(q64xLeft.drop 53)) (code:=0x008e008d008a004c00870047008400b0007e003a00cc007500ca002d006e006d006a006800c000200065001800ba009500b7005c00590057005400530051) (by decide +kernel) (by decide +kernel)) (z28Ok.routeTo (v:=(q64xRight.drop 53)) (code:=0x0050004f008b004d004a004800b10043007f003b0036007600a7002e006f0029006b006900250021001a0019009800130093005d005a005800cd00050052) (by decide +kernel) (by decide +kernel))
def z33 : Cubes := (q77xInput.drop 41)
theorem z33Ok : Cover pMidFive .post 2 z33 :=
  (q77xDone.slice (offset:=41) (m:=2) (by decide +kernel)).apply (z28Ok.routeTo (v:=(q77xLeft.drop 41)) (code:=0x00120006) (by decide +kernel) (by decide +kernel)) (z28Ok.routeTo (v:=(q77xRight.drop 41)) (code:=0x00b80055) (by decide +kernel) (by decide +kernel))
def z34 : Cubes := (q86xInput.drop 26)
theorem z34Ok : Cover pMidFive .post 73 z34 :=
  (q86xDone.slice (offset:=26) (m:=73) (by decide +kernel)).apply (z28Ok.routeTo (v:=(q86xLeft.drop 26)) (code:=0x004e004b004600450044004200410040003f00ad003e003d003c00ac0039003800370035003400aa003200a5003100d10030002f00c800a4002c00c7002b002a00280027002600a200c5002400230022009c00d0001f001e001d00be00cf001c001b00170016001500bd00ce00110010000f000e00b5000d000c00b4000b000a009200090008000700040003000200010000) (by decide +kernel) (by decide +kernel)) (z28Ok.routeTo (v:=(q86xRight.drop 26)) (code:=0x008f008c0089008800490086008500830082008100af00d3007d007c00ae0080007b00d2007a007900ab007800a9007700cb00a80072007100a60070003300c90074007300c600a3006c00a100c400c300a00067009f00c200c1009e0066009d00bf009b0064009a0063006200bc0099001400bb006000970096005f00b90094005e0061005b00b60056009100b300b20090) (by decide +kernel) (by decide +kernel))
def z35 : Cubes := z29.append 65 z30
theorem z35Ok : Cover pMidFive .post 134 z35 :=
  z29Ok.append z30Ok
def z36 : Cubes := z31.append 66 z32
theorem z36Ok : Cover pMidFive .post 97 z36 :=
  z31Ok.append z32Ok
def z37 : Cubes := z33.append 2 z34
theorem z37Ok : Cover pMidFive .post 75 z37 :=
  z33Ok.append z34Ok
def z38 : Cubes := z35.append 134 z36
theorem z38Ok : Cover pMidFive .post 231 z38 :=
  z35Ok.append z36Ok
def z39 : Cubes := z38.append 231 z37
theorem z39Ok : Cover pMidFive .post 306 z39 :=
  z38Ok.append z37Ok
def z40 : Cubes := (q2xInput.drop 69)
theorem z40Ok : Cover pMidFive .post 187 z40 :=
  (q2xDone.slice (a:=69) (m:=187) (by decide +kernel)).cover
def z41 : Cubes := (q3xInput.drop 0)
theorem z41Ok : Cover pMidFive .post 233 z41 :=
  (q3xDone.slice (a:=0) (m:=233) (by decide +kernel)).cover
def z42 : Cubes := (q43xInput.drop 207)
theorem z42Ok : Cover pMidFive .post 49 z42 :=
  (q43xDone.slice (a:=207) (m:=49) (by decide +kernel)).cover
def z43 : Cubes := (q44xInput.drop 0)
theorem z43Ok : Cover pMidFive .post 34 z43 :=
  (q44xDone.slice (a:=0) (m:=34) (by decide +kernel)).cover
def z44 : Cubes := (q64xInput.drop 84)
theorem z44Ok : Cover pMidFive .post 60 z44 :=
  (q64xDone.slice (offset:=84) (m:=60) (by decide +kernel)).apply (z39Ok.routeTo (v:=(q64xLeft.drop 84)) (code:=0x00c5008300c2013100bb00b2012d0070006d006b00680066006400620060005d00ad00580056005200a70125012200a4004d00470045011e00a2011c011b01140111009d009b0099010a00d301080104002600fe00fc00f7009100f5009000f100ef008d001800150010000d00cb00ed00ec000600890003) (by decide +kernel) (by decide +kernel)) (z39Ok.routeTo (v:=(q64xRight.drop 84)) (code:=0x00c6008400c4007c00bc00b300730071006e006c00690067006500630061005e00ae00590057005300a80126004f00a5004e005f0046011f00a3011d00400115003d0035009c010d010b002e010901050027002400fd00f800cd00f600f400f2001a008e001900160011000e000c00ee000f0007008a0004) (by decide +kernel) (by decide +kernel))
def z45 : Cubes := (q77xInput.drop 43)
theorem z45Ok : Cover pMidFive .post 57 z45 :=
  (q77xDone.slice (offset:=43) (m:=57) (by decide +kernel)).apply (z39Ok.routeTo (v:=(q77xLeft.drop 43)) (code:=0x0081008000e5007a00e3013000e200e1012f012e006a005c005b012a00de005001270124004c0049004800440042011a003f00d9003c003b00360032003100d6002f010c002d002c01020101002a002900d1010000ff00220020001f00f9001c001b001400c8000b000a00e9000500020001) (by decide +kernel) (by decide +kernel)) (z39Ok.routeTo (v:=(q77xRight.drop 43)) (code:=0x00e600c000bf00ba00b900b800b100b700b600b5006f012c012b00ac00aa0129012800a6012100dd012300a0012000a1011901180110009f009e01130112009a010f010e010701060103009400d200d50097009300920023002100fb00fa00f000cc00f3008c00eb00ea008b00c900880087) (by decide +kernel) (by decide +kernel))
def z46 : Cubes := (q86xInput.drop 99)
theorem z46Ok : Cover pMidFive .post 36 z46 :=
  (q86xDone.slice (offset:=99) (m:=36) (by decide +kernel)).apply (z39Ok.routeTo (v:=(q86xLeft.drop 99)) (code:=0x00850082007f007e007d007900770076007500740072005a005500540051004a00430041003e003a00390038003700330030002b00280025001e001d001700130012000900080000) (by decide +kernel) (by decide +kernel)) (z39Ok.routeTo (v:=(q86xRight.drop 99)) (code:=0x00c700c300c100be00bd00e400b4007800b0007b00af00e000ab00a900df004b00db00dc00da00d80117011600d70034009600d40098009500d000cf008f00e800ce00e700ca0086) (by decide +kernel) (by decide +kernel))
def z47 : Cubes := z40.append 187 z41
theorem z47Ok : Cover pMidFive .post 420 z47 :=
  z40Ok.append z41Ok
def z48 : Cubes := z42.append 49 z43
theorem z48Ok : Cover pMidFive .post 83 z48 :=
  z42Ok.append z43Ok
def z49 : Cubes := z44.append 60 z45
theorem z49Ok : Cover pMidFive .post 117 z49 :=
  z44Ok.append z45Ok
def z50 : Cubes := z47.append 420 z48
theorem z50Ok : Cover pMidFive .post 503 z50 :=
  z47Ok.append z48Ok
def z51 : Cubes := z49.append 117 z46
theorem z51Ok : Cover pMidFive .post 153 z51 :=
  z49Ok.append z46Ok
def z52 : Cubes := z50.append 503 z51
theorem z52Ok : Cover pMidFive .post 656 z52 :=
  z50Ok.append z51Ok
def z53 : Cubes := (q3xInput.drop 233)
theorem z53Ok : Cover pMidFive .post 23 z53 :=
  (q3xDone.slice (a:=233) (m:=23) (by decide +kernel)).cover
def z54 : Cubes := q4xInput
theorem z54Ok : Cover pMidFive .post 256 z54 :=
  q4xDone.cover
def z55 : Cubes := q5xInput
theorem z55Ok : Cover pMidFive .post 256 z55 :=
  q5xDone.cover
def z56 : Cubes := q6xInput
theorem z56Ok : Cover pMidFive .post 256 z56 :=
  q6xDone.cover
def z57 : Cubes := (q7xInput.drop 0)
theorem z57Ok : Cover pMidFive .post 17 z57 :=
  (q7xDone.slice (a:=0) (m:=17) (by decide +kernel)).cover
def z58 : Cubes := (q44xInput.drop 34)
theorem z58Ok : Cover pMidFive .post 222 z58 :=
  (q44xDone.slice (a:=34) (m:=222) (by decide +kernel)).cover
def z59 : Cubes := (q45xInput.drop 0)
theorem z59Ok : Cover pMidFive .post 26 z59 :=
  (q45xDone.slice (a:=0) (m:=26) (by decide +kernel)).cover
def z60 : Cubes := (q64xInput.drop 144)
theorem z60Ok : Cover pMidFive .post 241 z60 :=
  (q64xDone.slice (offset:=144) (m:=241) (by decide +kernel)).apply (z52Ok.routeTo (v:=(q64xLeft.drop 144)) (code:=0x01f601f501a0019c01f101ef01ed0196019301e90191023101e701e5026b028d01e4028c01e301e101df018701840181017e017c017a01780176017401720170016e016c016a01680166016401620160015e015c015a01580156015401520150014e014c014a01480146014401420140013e013c013a01380136013401320130012e012c012a026701dd01dc028801db028701d90286012101d8011b01d60117011501130111010f010d010b01090107022a01050103010100ff00fd00fb00f900f700f500f300f100ef00ed00eb00e900e400e200e000de00dc00da00d800d600d400d200d000ce00cc00ca00c800c600c4022300c100bf00bd00bb00b800b600b300b100af00ad00a900a700a5025f01d501d301d1021f025b01cf009e01cd0280009a01cb009802580095009300910090008e008c008a00880086008400820080007e007c00790076007400720070006e006c006a00680066006400620060005e005c005a0058005600540050004e004c004a01ca025601c701c40255004701c302520250027a01bf0041024f003e01bd01bc0278024d00370036003501bb01b8003302480246024301b5002c01b20029023f0024023d023b01ad002001ab001d01ff0270001901fe01a90237023601f9000e000c02330008000501a500030001) (by decide +kernel) (by decide +kernel)) (z52Ok.routeTo (v:=(q64xRight.drop 144)) (code:=0x01a301a201a1019d019a01f0028f0197019401ea01920190018e028e018c026a0269018a028b01e801e0018801850182017f017d017b01790177017501730171016f016d016b01690167016501630161015f015d015b01590157015501530151014f014d014b01490147014501430141013f013d013b01390137013501330131012f012d012b0268026602890129026501270125012401220262011c011901180116011401120110010e010c010a01080106026101040102010000fe00fc00fa00f800f600f400f200f000ee00ec00ea00e500e300e100df00dd00db00d900d700d500d300d100cf00cd00cb00c900c700c500c300c200c000be00bc00b900b700b400b200b000ae00aa00a800a60260025e025d028200a4025c021b009f01ce009c009b01cc009900970096009400920219008f008d008b00890087008500830081007f007d007a0077007500730071006f006d006b00690067006500630061005f005d005b0059005700550051004f004d004b025a025901c801c502570048025402530251027b01c000420040003f003c003b003a024e007b00530052024c027700340249024702440241002d01b3002a02400025023e023c02010021001f001e001c023a001a001802390238026e0013000f000d023400090006026c00040002) (by decide +kernel) (by decide +kernel))
def z61 : Cubes := (q77xInput.drop 100)
theorem z61Ok : Cover pMidFive .post 43 z61 :=
  (q77xDone.slice (offset:=100) (m:=43) (by decide +kernel)).apply (z52Ok.routeTo (v:=(q77xLeft.drop 100)) (code:=0x019e0198018d01860183012801230120011d011a022900ab022100a300a1021c009d027f004900460213027c0211003d00380032020c02750274002b0028020802040022001b01fd01fc01fb0012026d0011000b0000) (by decide +kernel) (by decide +kernel)) (z52Ok.routeTo (v:=(q77xRight.drop 100)) (code:=0x01f302320230022f022e022d028a022c028501d7022b00ac01d40281028301d201d001c901c6021401c201c101be02100279020d01ba01b901b601b4020901b101ae01af0272027101ac01aa01fa01a801f801f701a4) (by decide +kernel) (by decide +kernel))
def z62 : Cubes := (q86xInput.drop 135)
theorem z62Ok : Cover pMidFive .post 44 z62 :=
  (q86xDone.slice (offset:=135) (m:=44) (by decide +kernel)).apply (z52Ok.routeTo (v:=(q86xLeft.drop 135)) (code:=0x019f019b01990195018f018b018901800126011f011e00e800e700e600ba00b5022000a2021a00a000780045004402120043003900310030020a002f002e02420027002602020023020000170016001500140010000a0007) (by decide +kernel) (by decide +kernel)) (z52Ok.routeTo (v:=(q86xRight.drop 135)) (code:=0x01f401f201ee01ec01eb01e601e201de01da026402630228022702250226022402220284021e021d02180217027e02160215027d024b024a020f020e024501b7020b027601b002070206027302050203026f01a6023501a7) (by decide +kernel) (by decide +kernel))
def z63 : Cubes := z53.append 23 z54
theorem z63Ok : Cover pMidFive .post 279 z63 :=
  z53Ok.append z54Ok
def z64 : Cubes := z55.append 256 z56
theorem z64Ok : Cover pMidFive .post 512 z64 :=
  z55Ok.append z56Ok
def z65 : Cubes := z57.append 17 z58
theorem z65Ok : Cover pMidFive .post 239 z65 :=
  z57Ok.append z58Ok
def z66 : Cubes := z59.append 26 z60
theorem z66Ok : Cover pMidFive .post 267 z66 :=
  z59Ok.append z60Ok
def z67 : Cubes := z61.append 43 z62
theorem z67Ok : Cover pMidFive .post 87 z67 :=
  z61Ok.append z62Ok
def z68 : Cubes := z63.append 279 z64
theorem z68Ok : Cover pMidFive .post 791 z68 :=
  z63Ok.append z64Ok
def z69 : Cubes := z65.append 239 z66
theorem z69Ok : Cover pMidFive .post 506 z69 :=
  z65Ok.append z66Ok
def z70 : Cubes := z68.append 791 z69
theorem z70Ok : Cover pMidFive .post 1297 z70 :=
  z68Ok.append z69Ok
def z71 : Cubes := z70.append 1297 z67
theorem z71Ok : Cover pMidFive .post 1384 z71 :=
  z70Ok.append z67Ok
def z72 : Cubes := (q7xInput.drop 17)
theorem z72Ok : Cover pMidFive .post 239 z72 :=
  (q7xDone.slice (a:=17) (m:=239) (by decide +kernel)).cover
def z73 : Cubes := q8xInput
theorem z73Ok : Cover pMidFive .post 256 z73 :=
  q8xDone.cover
def z74 : Cubes := q9xInput
theorem z74Ok : Cover pMidFive .post 256 z74 :=
  q9xDone.cover
def z75 : Cubes := q10xInput
theorem z75Ok : Cover pMidFive .post 256 z75 :=
  q10xDone.cover
def z76 : Cubes := q11xInput
theorem z76Ok : Cover pMidFive .post 256 z76 :=
  q11xDone.cover
def z77 : Cubes := q12xInput
theorem z77Ok : Cover pMidFive .post 256 z77 :=
  q12xDone.cover
def z78 : Cubes := q13xInput
theorem z78Ok : Cover pMidFive .post 256 z78 :=
  q13xDone.cover
def z79 : Cubes := (q14xInput.drop 0)
theorem z79Ok : Cover pMidFive .post 182 z79 :=
  (q14xDone.slice (a:=0) (m:=182) (by decide +kernel)).cover
def z80 : Cubes := (q45xInput.drop 26)
theorem z80Ok : Cover pMidFive .post 230 z80 :=
  (q45xDone.slice (a:=26) (m:=230) (by decide +kernel)).cover
def z81 : Cubes := (q46xInput.drop 0)
theorem z81Ok : Cover pMidFive .post 159 z81 :=
  (q46xDone.slice (a:=0) (m:=159) (by decide +kernel)).cover
def z82 : Cubes := (q64xInput.drop 385)
theorem z82Ok : Cover pMidFive .post 127 z82 :=
  (q64xDone.slice (offset:=385) (m:=127) (by decide +kernel)).apply (z71Ok.routeTo (v:=(q64xLeft.drop 385)) (code:=0x013501330131012f012d012b01290127012501230121011c01160351010c01060103010100ff00fc00fa00f800f600f400f200f000ec00ea00e700e500e300e100df00dd00da00d800d600d400d200cf00cd00cb00c500c300c100bf00bd00ba00b800b600b400b2034d034600a800a700a2009e009a03450097009600940091008f008c008a00880087008400820080007f007d007b00790340054c05480076033d0074033b006c006904320334005b00580054032d0051032b032a00470045003c003a00380036003400320030002e002c002a00280026002400220020001e001c001a00180016001400120010000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z71Ok.routeTo (v:=(q64xRight.drop 385)) (code:=0x0136013401320130012e012c012a0128012601240122011d01170352010d010701040102010000fd00fb00f900f700f500f300f100ed00eb00e800e600e400e200e000de00db00d900d700d500d300d000ce00cc00c600c400c200c000be00bb00b900b700b500b30354034700a9010900a3009f009b0099009800ef009500920090008d008b008900d100850083008100bc007e007c007a0341054d051f0077033e0075033c006d006a00660335005c0059005a032e0055032c004900480046003d003b00390037003500330031002f002d002b00290027002500230021001f001d001b00190017001500130011000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z83 : Cubes := (q65xInput.drop 0)
theorem z83Ok : Cover pMidFive .post 239 z83 :=
  (q65xDone.slice (offset:=0) (m:=239) (by decide +kernel)).apply (z71Ok.routeTo (v:=(q65xLeft.drop 0)) (code:=0x041e041c041a04180416041404120410040d040b04090407040604040403040103ff03fd03fb03f903f803f6032003f303f003ef031c031903ec03eb03e90315031303e5030803d90303030103d303d003cd03cc03ca03c602fb03c402f403be03b6050f03b303b003ad03aa050d03a1039d039b039602d002cd02ca0391038d053a038a03840506056302b402b202b002ae02ac02a902a702a402a202a0029e029c029a0298029402920290028e028c02890287028502830281027e027c02790277027502730271026f026b0269026702650263025f025c0259037c037303700242036d023d023b023902370235023402320230022e022c022a022902280226022402220220021e021c021a02190218021604e402120210020f020e020c020a0208020602040202020001fe01fc01fb01f901f801f601f401f201f101ef01ed01eb01ea01e801e601e301e001de01dc01da01d801d601d401d201d001ce01cc01cb01c901c701c501c301c101bf01bd01ba01b801b601b401b201af01ad01ab01a901a701a501a301a104c8019b055d03600193035e018c018a0188018601830181017f017c017a0178017601740171016f016c016a01680166016401620160015e015c015a01530151014c014a01480146014401420140013e01390137) (by decide +kernel) (by decide +kernel)) (z71Ok.routeTo (v:=(q65xRight.drop 0)) (code:=0x041f041d041b03270417041504130411040e040c040a04080324040503230402040003fe03fc03fa032203f7032103f503f1031f031d031a03ed03f403ea0316031403e6030903da0304030203d403d103ce03d803cb03c702fc03c502f503bf051002eb03b403b103ae02e102dc03a2039e039c039702d102ce02cb0392039502c6038b02bd02bc02ba02b502b302b102af02ad02aa02a802a502a302a1029f029d029b0299029502930291028f028d028a0288028602840282027f027d027a02780276027402720270026c026a0268026602640260025d025a037d037403710243036e02ab023c023a0238023602a602330231022f022d022b029702960227022502230221021f021d021b028b0280027b021502130211026e026d020d020b0209020702050203020101ff01fd026201fa026101f701f501f3025e01f001ee01ec025b01e901e701e4025801df01dd01db01d901d701d501d301d101cf01cd025701ca01c801c601c401c201c001be01bb01b901b701b501b301b001ae01ac01aa01a801a601a401a2019f019c055e03610194035f018d018b01890187018401820180017d017b01790177017501720170016d016b01690167016501630161015f015d015b01540152014d014b01490147014501430141013f013a0138) (by decide +kernel) (by decide +kernel))
def z84 : Cubes := (q77xInput.drop 143)
theorem z84Ok : Cover pMidFive .post 59 z84 :=
  (q77xDone.slice (offset:=143) (m:=59) (by decide +kernel)).apply (z71Ok.routeTo (v:=(q77xLeft.drop 143)) (code:=0x03120311030e030c030a02ff02f702f302ef02ee02ed02ec02e702e602de02dd050e02d502d302c902c702c202bf025602550500024e04fa019d04bb04aa049305590558055605540105046c05270551054f054e0523043d054a0078043a05460437054505420541053f05160428053c00410040003f) (by decide +kernel) (by decide +kernel)) (z71Ok.routeTo (v:=(q77xRight.drop 143)) (code:=0x03e403e303e103e003db03d203c303c903bd03bc03b803b703ba03b903ac03a903a803a60398039902c8038e038505390503037f0254037b03650185017e055c055b055a0557055501080553034a05520550044d044c0342054b044003430547043b0338054405430540033303310330042005110328) (by decide +kernel) (by decide +kernel))
def z85 : Cubes := (q86xInput.drop 179)
theorem z85Ok : Cover pMidFive .post 267 z85 :=
  (q86xDone.slice (offset:=179) (m:=267) (by decide +kernel)).apply (z71Ok.routeTo (v:=(q86xLeft.drop 179)) (code:=0x03260325031e031b031803170310030d030b030703060305030002fe02fa02f902f802f602f202f102f002ea02e802e402e302e202e002df02db02da056602d902d802d702d602d402d202cf02cc02c50509056402c402c302c002be02bb050502b902b802b7050402b6056204ff04fe0252025104fc0250024f024d024c0537024b024a02490248024704f80246024502410240023f023e04ee04ed04ec04eb04ea04e3021404dd04dc04db04da04d904d804d701e504d204d104d001e201e104cf01bc04ce01b104cb01a004ca053604c9019e04c7019a019905330198019704c201960195019201910190018f018e04bc04b204b104b004af04ae04ad04ac04ab04a9049f0173049e049d049c016e0496049501590494049204910490015801570530015601550150014f014e013d013c013b052f0487011f011e011b052d011a052c048301190118047f0115047e01140113047d01120111010f010e010b010a0474047300fe046d046b046a0469046804670466046500ee00e9045a04590458045700dc00ca00c900c800c70455052a045400b1044e052600b000af00ae044800ad00ac00ab044700aa00a600a500a400a100a0009d009c0093008e0086043c052005490073007200710070006f006e006b00680067043404330065006400630062006100600518005f0517005e005d005700560513053e005300520050004f004e004d0424004c004b004a004400430042003e) (by decide +kernel) (by decide +kernel)) (z71Ok.routeTo (v:=(q86xRight.drop 179)) (code:=0x0419040f03f203ee03e803e703de03e203dc03df030f03dd03d703c803d603d502fd03cf03c203c103c003b503bb02e503af03ab02e903b2056703a403a303a7050c03a0039f039a03a5053b050b0565039403930390038f02c10387050a038c0508050703890388038603830381038004fd037a03790382037205020501037e04fb0538025305610378037704f90560037603750244036f04f704f604f504f404f304e9021704f204f104e204f004ef04e104e004e804e704e604e504d604d504d404df04de04d3036c04cd04cc036b036a0369036804c6053504c4055f0367036603640363036204c5053404c3053204c104c004bf04b8053104be04bd04b704b604b504ba04b904a804a704a404a304b404b3049b049a04990498049704a604a504a204a104a0048f048e048d048c048b048a035d035c0357048904850488052e035b035a04840486035904820358052b04810355012003560110047c04800353047b047a0479047804770476047104700475046f046e04720464046304620461045e045d0460045f045c045b04560350034f04520450034b05290453044b034e044a052503490348034c04510528044f0446044504490524044404430442044103440521043f0522043e051e0439033f04360438051d051c033a051a033704350430042f0519051b042e033904310336042d042c042b0332032f0515042a04270429042605140512053d04250423042203290421) (by decide +kernel) (by decide +kernel))
def z86 : Cubes := z72.append 239 z73
theorem z86Ok : Cover pMidFive .post 495 z86 :=
  z72Ok.append z73Ok
def z87 : Cubes := z74.append 256 z75
theorem z87Ok : Cover pMidFive .post 512 z87 :=
  z74Ok.append z75Ok
def z88 : Cubes := z76.append 256 z77
theorem z88Ok : Cover pMidFive .post 512 z88 :=
  z76Ok.append z77Ok
def z89 : Cubes := z78.append 256 z79
theorem z89Ok : Cover pMidFive .post 438 z89 :=
  z78Ok.append z79Ok
def z90 : Cubes := z80.append 230 z81
theorem z90Ok : Cover pMidFive .post 389 z90 :=
  z80Ok.append z81Ok
def z91 : Cubes := z82.append 127 z83
theorem z91Ok : Cover pMidFive .post 366 z91 :=
  z82Ok.append z83Ok
def z92 : Cubes := z84.append 59 z85
theorem z92Ok : Cover pMidFive .post 326 z92 :=
  z84Ok.append z85Ok
def z93 : Cubes := z86.append 495 z87
theorem z93Ok : Cover pMidFive .post 1007 z93 :=
  z86Ok.append z87Ok
def z94 : Cubes := z88.append 512 z89
theorem z94Ok : Cover pMidFive .post 950 z94 :=
  z88Ok.append z89Ok
def z95 : Cubes := z90.append 389 z91
theorem z95Ok : Cover pMidFive .post 755 z95 :=
  z90Ok.append z91Ok
def z96 : Cubes := z93.append 1007 z94
theorem z96Ok : Cover pMidFive .post 1957 z96 :=
  z93Ok.append z94Ok
def z97 : Cubes := z95.append 755 z92
theorem z97Ok : Cover pMidFive .post 1081 z97 :=
  z95Ok.append z92Ok
def z98 : Cubes := z96.append 1957 z97
theorem z98Ok : Cover pMidFive .post 3038 z98 :=
  z96Ok.append z97Ok
def z99 : Cubes := (q14xInput.drop 182)
theorem z99Ok : Cover pMidFive .post 74 z99 :=
  (q14xDone.slice (a:=182) (m:=74) (by decide +kernel)).cover
def z100 : Cubes := q15xInput
theorem z100Ok : Cover pMidFive .post 256 z100 :=
  q15xDone.cover
def z101 : Cubes := q16xInput
theorem z101Ok : Cover pMidFive .post 256 z101 :=
  q16xDone.cover
def z102 : Cubes := q17xInput
theorem z102Ok : Cover pMidFive .post 256 z102 :=
  q17xDone.cover
def z103 : Cubes := q18xInput
theorem z103Ok : Cover pMidFive .post 256 z103 :=
  q18xDone.cover
def z104 : Cubes := q19xInput
theorem z104Ok : Cover pMidFive .post 256 z104 :=
  q19xDone.cover
def z105 : Cubes := q20xInput
theorem z105Ok : Cover pMidFive .post 256 z105 :=
  q20xDone.cover
def z106 : Cubes := q21xInput
theorem z106Ok : Cover pMidFive .post 256 z106 :=
  q21xDone.cover
def z107 : Cubes := q22xInput
theorem z107Ok : Cover pMidFive .post 256 z107 :=
  q22xDone.cover
def z108 : Cubes := (q23xInput.drop 0)
theorem z108Ok : Cover pMidFive .post 233 z108 :=
  (q23xDone.slice (a:=0) (m:=233) (by decide +kernel)).cover
def z109 : Cubes := (q46xInput.drop 159)
theorem z109Ok : Cover pMidFive .post 97 z109 :=
  (q46xDone.slice (a:=159) (m:=97) (by decide +kernel)).cover
def z110 : Cubes := q47xInput
theorem z110Ok : Cover pMidFive .post 256 z110 :=
  q47xDone.cover
def z111 : Cubes := (q48xInput.drop 0)
theorem z111Ok : Cover pMidFive .post 41 z111 :=
  (q48xDone.slice (a:=0) (m:=41) (by decide +kernel)).cover
def z112 : Cubes := (q65xInput.drop 239)
theorem z112Ok : Cover pMidFive .post 273 z112 :=
  (q65xDone.slice (offset:=239) (m:=273) (by decide +kernel)).apply (z98Ok.routeTo (v:=(q65xLeft.drop 239)) (code:=0x09a809a509a302230221021e021c021a0218021402120210020e020c020a020701f701f501f301f101ed01eb01e901e501e301e101dc07d507cf0b40099d0b3b0aaf07cc01cf01c501c309980b2c09960b2a0992099001ba01b801b501b401b201b001ae01ac01aa0b290aad0b270b25098f0b220b21098d0b20098b0988098701a701a401a301a1019f019d019c0b1f0b1d0b1b0986098409820981019b019a0198019301920191018f018d018b018a097f0b190b17097e018401830181017f017d017b017901780176017401720170016f016d016b016a016901650161015f015d015b015907c409720b03096f07c0096c0143096a09690140013f013a0138013601340967096501320131012f012d012b012a0128096309610126012401220120011e011c011a01180117011501130111010b0109010701050103010100ff00fd00fb00f900f300f10aa407ba095700ea00e700dd00d900d700d300d100cf00cd0af007b609520aed0aec00c600c407af07ac0ad707ab00b30ad407a900ac00a600a1009c009a07a6008e008d008c008a0088008600840081007f007d007b00790077007507a500730071006f006d006b00690067006500630061005f005d004f094500490943004509410041003f093f093e003c003a0038003400320030002e002d002b093b002909390937093509330931092f092c0024092a0022001e001c001a001900170016001500130011000f000e000d000b00090007000600040001) (by decide +kernel) (by decide +kernel)) (z98Ok.routeTo (v:=(q65xRight.drop 239)) (code:=0x09a909a609a402240222021f021d021b0219021502130211020f020d020b020801f801f601f401f201ee01ec01ea01e601e401e201dd0b6d07da0b6802780b3c0b3a01d601d001c60aae0ab40b5c09970b2b09bd099101bb01b9024509b501b301b101af01ad01ab0ab10b4f0b280b260b240b230b4a098e0b47098c098909ae01a80231023001a201a0019e02260b440b1e0b1c09a70985098309a20980022001990194021702160190018e018c0209099f0b1a0b18020201f001ef01820180017e017c01e801e7017701750173017101de016e016c01db01da016601620160015e015c015a0b0801570b04015207c1014b0144096b0b0001410968013b0139013701350aff0966013309640130012e012c019501290afe09620127012501230121011f011d011b0119017a011601140112010c010a0108010601040102010000fe00fc00fa00f400f20aa507bb00f000eb00e800de00da00d800d400d200d000ce0aa10af50aee0af200e400c700c507b207ad0ad8094b00b40ad500ae00ad00a700a2009d009b0093008f00990098008b00890087008500820080007e007c007a007800760074008300720070006e006c006a00680066006400620060005e00500946004a094400460942004200400940003e003d003b0039003500330031002f093d002c093c002a093a09380936093409320930092d0025092b0023001f001d0028002700180026092e00140012001000210020000c000a0008001b00050002) (by decide +kernel) (by decide +kernel))
def z113 : Cubes := q66xInput
theorem z113Ok : Cover pMidFive .post 512 z113 :=
  q66xDone.apply (z98Ok.routeTo (v:=q66xLeft) (code:=0x06d006ce084906cb0847084408420840083e083c083806b906b606b406b206b006ae06ac06aa06a806a606a406a206a0069e069c069a08340bd0082f082d0bcd0acc082c0a69082b068c0826068606840681067f067d067b06790677067506730671066f066d066b06690667066506630660065e065c06590657065506530651064e064c064a0648064606420640063d063b063908240a65081d08190a62081508130811062a062706220ac4061f061c061b061906170615061306110610060e060c060a0608060606050603060105ff05fd05fb05fa05f805f605f405f205f005ee05ec05ea05e805e505e305e105dc05da05d805d405d205d005ce05cc05ca05c905c705c505c305c105bf05bd05bb05b905b705b505b305b105af05ad05ab05a905a705a505a305a1059f059d059b05990ac208060a5c0a5b0a5a058b058405820580057e057c057a05780576057405720570056e056c056a05680566056405620560055e055c055a05580556055405520550054d054b054905430541053f053d0539053505330530052e052a051f051b05190517051505130511050f050d050b050905070505050204ff04fd0abe04f804f604d704d504d304d104cf04cd04cb04c704c504c104bf04b904b204b004ae04ac04a904a704a504a304a1049f049d049b0499049704930491048f048d048a04880a5907fd07f907f50ba90a520477047504730471046f046d046b04630461045f045d045b04580456045404520450043f043d043b04360434042f042c042a042604240420041e041c041a0418041504130411040e0a500a4c0a4a0a490a3d03f903f703f503f303f003ee03ed03eb0a3b03ea03e80a3203c903c703c503c303c103bf03bd03bb0a2d03b803b703b503b303b003af03ad0a2b03a803990397039503930391038e038c038a03880386038403820380037c037a0378037603740371036f036d0aba0a2a0ba607f207eb0ab80b9f0a28036707e907e607e503560351034f034d034b034a03480338033603350333032f032b0a1f0a1d0a1b03210320031e031a031803130b910b8f0b8d0a0e0b8b0a0c030d03070303030102ff02fd02fb02f902f70b890b880b860b8409f509f40b820b800b7f0b7d09ee09ec09ea09e802ea02e802e502e30b7b09de02dc09dc0b7a09d802d402d209d502cf02c502c402c202c002be02bc02ba02b802b402ac02a802a502a302a1029f029d029b029902970295029302920290028e028c028a02880284028207e40b750b7307de09d009cf09ce027b07db0b690b670271026e026c026a026709cb02630262025e025c025a0ab509c40250024e024c02480b630b610b5f0b5d0b5a0b580b5609bb09b90240023e023b02390b540b520ab20b500b4d0b4b0b4809b109af0238023602340232022d022b02290227) (by decide +kernel) (by decide +kernel)) (z98Ok.routeTo (v:=q66xRight) (code:=0x06d106cf084a06cc0848084508430841083f06c0083906ba06b706b506b306b106af06ad06ab06a906a706a506a306a1069f069d069b0a7006c40830083a069706960bcc06930bcb068d08270687068506820680067e067c067a06780676067406720670066e066c066a0668066606640661065f065d065a0658065606540652064f064d064b0649064706430641063e063c063a0a680bc80ac5081a062e081608140825062b0628062306210620061d0662061a0618061606140612065b060f060d060b06090607065006040602060005fe05fc064505f905f705f505f305f105ef05ed05eb05e905e605e405e2064405db05d9063f05d305d105cf05cd05cb063805c805c605c405c205c005be05bc05ba05b805b605b405b205b005ae05ac05aa05a805a605a405a205a0059e059c059a0ac305910590058f058e058c058505830581057f057d057b05790577057505730571056f056d056b05690567056505630561055f055d055b05590557055505530551054e054c054a054405420540053e053a053605340531052f052b0520051c051a05180516051405120510050e050c050a050805060503050004fe04fc04f904f704d804d604d404d204d004ce04cc04c804c604c204c004ba04b304b104af04ad04aa04a804a604a404a204a0049e049c049a0498049404920490048e048b04890bbf0bb007fa07f6047c047b04780476047404720470046e046c046404620460045e045c045904570455045304510440043e043c043704350430042d042b042704250421041f041d041b04190416041404120501040d0a4d0a4b040a0a3e03fa03f803f603f403f103ef04ca03ec0a3c04c903e903e203ca03c803c603c403c203c003be03bc03ba03b9049603b603b403b1049503ae03aa03a9039a0398039603940392038f038d038b03890387038503830381037d037b03790377037503720370036e0abb0ba80ba707f407ec036b0ba00b98036807ea07e70360035703520350034e034c045a03490339033704330334033004170a200a1e0a1c03220404031f031b031903f20a100b900b8e0a0f0b8c0a0d030e030803040302030003cb02fc02fa02f80b8a09f70b870b8509f602f50b830b8109f30b7e09ef09ed09eb09e902eb02e9039002e40b7c09df02dd09dd09db02d602d502d302d102d002c6037302c302c102bf02bd02bb02b902b502ad02a902a602a402a202a0029e029c029a029802960294036c0291028f028d028b0289028502830b790b760b7407df0b710b6b027e027c07dc027902770272026f026d026b026809cc026409c9025f025d025b0b6509c50251024f024d02490b640b620b600b5e0b5b0b590b5709bc09ba0241023f023c023a0b550b530ab30b510b4e0b4c0b4909b209b009ad023702350233022e022c022a0228) (by decide +kernel) (by decide +kernel))
def z114 : Cubes := (q67xInput.drop 0)
theorem z114Ok : Cover pMidFive .post 82 z114 :=
  (q67xDone.slice (offset:=0) (m:=82) (by decide +kernel)).apply (z98Ok.routeTo (v:=(q67xLeft.drop 0)) (code:=0x092809260925091d0911090e0907090608fc08fa077a08f80a9008ef08eb08e9076a08e208df08dc08db0a8b08d90a8a08d708d40a8908d108cd08cb08c508bf08bd08bc08b9073e08b808b60a8508b408b308b108af08ab08a708a508a307320a84089e089d089908980895072608910890088d0889088508810a820879087706fb086b0a7c0a790861085f085d0bd90bd80a7806e0085706dc06da06d806d606d406d2) (by decide +kernel) (by decide +kernel)) (z98Ok.routeTo (v:=(q67xRight.drop 0)) (code:=0x0929092707a1091e091209130787078408fd08fb077b08f9077608f008ec08ea076b08e308e008dd075e076608da076508d808d5075308d2074c08cc08d308c008be07470744073f073d08b7073a08b5073708b208b008ac073408a608a407330730089f072d089a072a08960727072508a808a00724088607140720087a087806fc086c06f406f2086206f1085e06eb06ea06e906e1085806dd06db06d906d706d506d3) (by decide +kernel) (by decide +kernel))
def z115 : Cubes := (q77xInput.drop 202)
theorem z115Ok : Cover pMidFive .post 310 z115 :=
  (q77xDone.slice (offset:=202) (m:=310) (by decide +kernel)).apply (z98Ok.routeTo (v:=(q77xLeft.drop 202)) (code:=0x0baf0bae04800bad0bac0bab0baa046904670465044904470445044304410410040f0a510a4f0a4e040b0a470a450a440a430a420a410a400409040804070406040503e603e503e40a350a3303e30a310a3003df03de03dd03d203d003ce03b20a2c03ab03a503a403a303a203a0039f039e039d039c037e0b9e03690b9b0b9a0b9903650a270b950b940364035f035e035d035c035b0359035803530340033e033c033a0a250a240a230a220a21032a0a190a170a150a140a130a120a1103260325032403230a0a0a080a060a040a020a010a0009ff03110310030f02f609f802f409f009e709e609e509e409e309e202f302f202ef02e002df02de02ce02cd02cc02cb02ca02c902c802c702b302b202b102b002af02ae02ab02aa0287028109d10b720b700b6f0b6e0b6c0276027502730269026009c809c709c609c102560254025209c009bf09be09b709b6024402430242022509aa02060205020001fe01f901e001df0b430b3f0b3d099c0b340b3301d90b320b31099b01d201d101cd01cc01cb01ca01c9099901c409950994099301bd01bc098a01a901970196018901880187018601850b160b150b14097401580b0e0b0c0b0b0b0a0b0909710b070b060b050aa9014f014e014d014c014a014901470145013d013c0110010f010e010d00f700f50afd0afc095c09560afa0af80aa300ee0af70af600e600e500e200e100e000df00db00d50af10aeb0ae80a9e00cc0ae60ae500c800c200c100c000bf00bd00bc0ae20ae1094d0add0adb0ad900bb00ba00b900b800b200b100b000af00ab094800a0009f009e0947009200910090005b005900570055004e004d004c004b0044004300360000) (by decide +kernel) (by decide +kernel)) (z98Ok.routeTo (v:=(q77xRight.drop 202)) (code:=0x0a5608030bb30bb2080208010800046a04680466044a0448044604440442044f044e044d044c044b040c0a480a46043a0439043804320431042e042904280423042203e70a380a370a360a340a3f0403040203ff03fe03fd03d303d103cf0a3a0a3903ac03e103e00a2f0a2e03dc03db03da03d703d6039b07f30ba50ba40ba307f10ba20a2907f007ef0a26036a0b9d0b9c0b970b960b930b9203540341033f033d033b0347034603450344034303420a1a0a180a1603290328032703320331032e032d032c0a0b0a090a070a050a030312031d031c03170316031509fa09f909f209f109fe09fd09fc09fb030c030b0306030502fe02e109e109e009d409d302f102f002ed02ec02e702e602da02d909da09d902d802d709d709d602b602a70b780b7707e307e207e107e00b660b6a09cd0270026109ca02660265025802570255025309c309c2025909b80246024b024a024709b409b309ac09ab020101ff099e0204020307d90ab00b3e0b3907ce07cd0b4107d407d307d2099a0b2e01ce0b2d01d50b300b2f01c801c701bf01be01c201c101c001b701b601a601a50979097809770976097507cb07ca07c907c80b100b0f0b0d07c707c607c50b130aab0aaa0b120b11096e096d015309700b020b0101480146013e01420960095f095e095d00f800f607bf07be07bd07b9095b0afb095a0959095807bc09540af300ec09550af400e900dc00d607b70aa00ae90ae70aef07b507b407b300c309500ae40ae300c9095107b107b00adf0ade0adc0ada094f0ae0094e07ae00b7094a09490ad60ad307aa00a500a400a307a7009600950094005c005a0058005600540053005200510048004700370003) (by decide +kernel) (by decide +kernel))
def z116 : Cubes := (q78xInput.drop 0)
theorem z116Ok : Cover pMidFive .post 89 z116 :=
  (q78xDone.slice (offset:=0) (m:=89) (by decide +kernel)).apply (z98Ok.routeTo (v:=(q78xLeft.drop 0)) (code:=0x079f079e079c079b079607950a96078d078c078307820a9409050780077f077e07790775077407730772075c075b0743071b071507130711071006f506f306e506e206cd06bd069906980a6b0bcf0bce0a6a0694068f068e063706360bc7063006260625062405980bc10bc005970bbd0bbc0bbb0a5e0bba05920589058805470545052605240522050404fa04f504f404f304f004ef04ee04ec04e104df04c304bd04bc04b704b604b50bb1048604840483) (by decide +kernel) (by decide +kernel)) (z98Ok.routeTo (v:=(q78xRight.drop 0)) (code:=0x0a97092409220921091c091b091a09150914090b090a0909090807810bdd0a9309000a9208ff08fe0a9108e50a8c08ca088f0882088e087e088c0875086508660860084d0bd50a6e0bd10a710837083608350a6f082a08310bca0bc90822081e0bc30bc20a640a610a60080f0bbe0a5f080e080d080c080908100bb80bb705480546052705250523054f04fb053c053b05380532052d052c052904e204e004c404ed04eb04e904e804e707fe0a5808040bb6) (by decide +kernel) (by decide +kernel))
def z117 : Cubes := (q86xInput.drop 446)
theorem z117Ok : Cover pMidFive .post 66 z117 :=
  (q86xDone.slice (offset:=446) (m:=66) (by decide +kernel)).apply (z98Ok.routeTo (v:=(q86xLeft.drop 446)) (code:=0x0abc04850a5504820481047f047e047d047a047903fb03d903d803cd03cc03a6037f0ab7036303620361035a0355030902ee02db02860280027f027a0274022f01fd01fc01fb01fa0b380b370b360b3501d801d701d301680167016401630156015501540aa8015000ef0aa200ed00e300cb00ca00be0a9c00b600b500aa00a900a80097) (by decide +kernel) (by decide +kernel)) (z98Ok.routeTo (v:=(q86xRight.drop 446)) (code:=0x07ff07fc07fb0a570a540bb50bb40a5307f807f703fc0401040003d503d403a703a10ab90ba107ee07ed036607e80314030a02e202b709d20ab607dd027d023d0b4609a10b4509a007d80b4207d707d607d107d001d4097d097c097b097a097307c307c20aac015107b80aa70aa60af909530a9f0aea0a9d0a9b094c0a9a0a990a9807a8) (by decide +kernel) (by decide +kernel))
def z118 : Cubes := (q87xInput.drop 0)
theorem z118Ok : Cover pMidFive .post 187 z118 :=
  (q87xDone.slice (offset:=0) (m:=187) (by decide +kernel)).apply (z98Ok.routeTo (v:=(q87xLeft.drop 0)) (code:=0x07a307a0079a0799079807970793079207910790078f078b078a0789078807860785077d077c0778077707710770076e0a8f0bdc0a8d076c0769076807670764076307620761075f075a075807570756075407510750074f074e074d074a0a860749074807460745074207410740073c073b0739073807360735072f072e072c072b07290728072307220721071f071e071d071c071a0719071807170716070f070e070d070b070a07080706070407030702070006ff06fe06fd06fa06f906f80bdb0a7f06f706f60a7d0bda0a7a06ef06ee06ed06ec06e80a770a7606e706e606e406e306df06de06c90ad00bd60acf06c70a750bd40a7406c606c50bd30bd206c30a7306c206c106bf06be06bc06bb06b8069506920acb06910690068b068a068806830635063406330ac6063206310bc60bc50a63062f0bc4062d062c0629061e05e005d705d605d505960ac00a5d059505940593058d058a05860521051d04f104e304de04dd04da04d904be04b804ab048c0487) (by decide +kernel) (by decide +kernel)) (z98Ok.routeTo (v:=(q87xRight.drop 0)) (code:=0x07a407a209230920091f079d07940919091809170916078e09100a95090f090d090c090409030902090108f708f608f508f408f308f208f108ee08ed076f076d0a8e08e808e708e608e408e108de0760075d08d60759075507520a8808d008cf08c808ce08bb08ba074b0a8708c908c708c608c408c308c208c108ae08ad089c089b08aa08a9073108a208a10897089408930892088808870a8308840883087d087c087b088b088a0a8107070880087f07120701070c0709087607050a800872087108700a7e086f086e086d08740873085b085a0859086a086908680a7b08670864086306f0085c0ad20856085508540ad10853085208510bd70850084f084e084c084b0a72083d084606ca06c80ace083b0acd0a6d08330a6c083208290828082e06890a670aca0ac908230ac80ac708210820081f081c081b081808170a66081205e705df05de05dd0ac1080b080a0bb9080808070abf080505870528051e053704e604e504e404dc04db04f204ea04b404bb0abd) (by decide +kernel) (by decide +kernel))
def z119 : Cubes := z99.append 74 z100
theorem z119Ok : Cover pMidFive .post 330 z119 :=
  z99Ok.append z100Ok
def z120 : Cubes := z101.append 256 z102
theorem z120Ok : Cover pMidFive .post 512 z120 :=
  z101Ok.append z102Ok
def z121 : Cubes := z103.append 256 z104
theorem z121Ok : Cover pMidFive .post 512 z121 :=
  z103Ok.append z104Ok
def z122 : Cubes := z105.append 256 z106
theorem z122Ok : Cover pMidFive .post 512 z122 :=
  z105Ok.append z106Ok
def z123 : Cubes := z107.append 256 z108
theorem z123Ok : Cover pMidFive .post 489 z123 :=
  z107Ok.append z108Ok
def z124 : Cubes := z109.append 97 z110
theorem z124Ok : Cover pMidFive .post 353 z124 :=
  z109Ok.append z110Ok
def z125 : Cubes := z111.append 41 z112
theorem z125Ok : Cover pMidFive .post 314 z125 :=
  z111Ok.append z112Ok
def z126 : Cubes := z113.append 512 z114
theorem z126Ok : Cover pMidFive .post 594 z126 :=
  z113Ok.append z114Ok
def z127 : Cubes := z115.append 310 z116
theorem z127Ok : Cover pMidFive .post 399 z127 :=
  z115Ok.append z116Ok
def z128 : Cubes := z117.append 66 z118
theorem z128Ok : Cover pMidFive .post 253 z128 :=
  z117Ok.append z118Ok
def z129 : Cubes := z119.append 330 z120
theorem z129Ok : Cover pMidFive .post 842 z129 :=
  z119Ok.append z120Ok
def z130 : Cubes := z121.append 512 z122
theorem z130Ok : Cover pMidFive .post 1024 z130 :=
  z121Ok.append z122Ok
def z131 : Cubes := z123.append 489 z124
theorem z131Ok : Cover pMidFive .post 842 z131 :=
  z123Ok.append z124Ok
def z132 : Cubes := z125.append 314 z126
theorem z132Ok : Cover pMidFive .post 908 z132 :=
  z125Ok.append z126Ok
def z133 : Cubes := z127.append 399 z128
theorem z133Ok : Cover pMidFive .post 652 z133 :=
  z127Ok.append z128Ok
def z134 : Cubes := z129.append 842 z130
theorem z134Ok : Cover pMidFive .post 1866 z134 :=
  z129Ok.append z130Ok
def z135 : Cubes := z131.append 842 z132
theorem z135Ok : Cover pMidFive .post 1750 z135 :=
  z131Ok.append z132Ok
def z136 : Cubes := z134.append 1866 z135
theorem z136Ok : Cover pMidFive .post 3616 z136 :=
  z134Ok.append z135Ok
def z137 : Cubes := z136.append 3616 z133
theorem z137Ok : Cover pMidFive .post 4268 z137 :=
  z136Ok.append z133Ok
def z138 : Cubes := (q23xInput.drop 233)
theorem z138Ok : Cover pMidFive .post 23 z138 :=
  (q23xDone.slice (a:=233) (m:=23) (by decide +kernel)).cover
def z139 : Cubes := q24xInput
theorem z139Ok : Cover pMidFive .post 256 z139 :=
  q24xDone.cover
def z140 : Cubes := q25xInput
theorem z140Ok : Cover pMidFive .post 256 z140 :=
  q25xDone.cover
def z141 : Cubes := q26xInput
theorem z141Ok : Cover pMidFive .post 256 z141 :=
  q26xDone.cover
def z142 : Cubes := q27xInput
theorem z142Ok : Cover pMidFive .post 256 z142 :=
  q27xDone.cover
def z143 : Cubes := q28xInput
theorem z143Ok : Cover pMidFive .post 256 z143 :=
  q28xDone.cover
def z144 : Cubes := q29xInput
theorem z144Ok : Cover pMidFive .post 256 z144 :=
  q29xDone.cover
def z145 : Cubes := (q30xInput.drop 0)
theorem z145Ok : Cover pMidFive .post 210 z145 :=
  (q30xDone.slice (a:=0) (m:=210) (by decide +kernel)).cover
def z146 : Cubes := (q48xInput.drop 41)
theorem z146Ok : Cover pMidFive .post 215 z146 :=
  (q48xDone.slice (a:=41) (m:=215) (by decide +kernel)).cover
def z147 : Cubes := (q49xInput.drop 0)
theorem z147Ok : Cover pMidFive .post 155 z147 :=
  (q49xDone.slice (a:=0) (m:=155) (by decide +kernel)).cover
def z148 : Cubes := (q59xInput.drop 0)
theorem z148Ok : Cover pMidFive .post 1 z148 :=
  (q59xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z149 : Cubes := (q67xInput.drop 82)
theorem z149Ok : Cover pMidFive .post 430 z149 :=
  (q67xDone.slice (offset:=82) (m:=430) (by decide +kernel)).apply (z137Ok.routeTo (v:=(q67xLeft.drop 82)) (code:=0x03380336033403320330032e032c0f020f000efc0efa0ef60ef40c550c5303290328032603240322031f031d0ef10eef0eed0eeb0ee90c490c480c46031b0c430c4103190317031503130311030e030c0ee60ee40ee20ee00ede0edc0fd80c31030a03080306030403020ed60ed40ed20ed00c220c200c1e030002fe02fc02f802f60ecc0ec80c0e0c0c0c0a02f102ef02ed02eb02e902e702e502e202e002dd02da02d802d402d202d002c902c702c502c302c102bf02bd02bb02b902b702b502b309730ec00970096f096d096c096a02af02a90fd202a4029f029b029802960291028f028c028702840eb60eb40283027e027a027802760eaf0ead0be202740271026f026d02690266026402610eaa025b025902560254024c024a0241023f023c023a023702340231022f022c0ea209660ea00e9f0e9c09650fc8096409620960095f0fc60e9702250bab0e95021f021e0e940e92021c021b021902150210020e02080205020001fe01fc01fb01fa01f801f701f501f401f101ef01ee01ec01e901e701e60e860e840e8201e501e301e101de01dc01db0fc40fc201d701d501d301d201d001cd01cc01c901c501c401c001be01bc01ba01b801b601b401b301af0e80095e095b0e7c0e7a09570fbf095509530e740fbe01ac0fbd0e7101a7095201a30e6f0e6d019d019a0199019701950191018f018c018a018901830181017f017a0177017501740172016e016c016a01680e670e650167016501620160015d015b01590156015401520150014a01480146014401420140013e013c013a013809500e61094f094e094d0e5c0e5901340e55012f012c0127012501230121011f011e0119011601140113010f010c0109010601040102010000fd00fb00f800f60e5000f50e4d0e4c0e49094600f20b160e470e4300ef00ed00eb00e700e500e400e200e100df00de00dd00dc0e420945094309400e3b0e390fb300d30b110e3700ce00cc00ca093d093a00c100bc00ba00b709390e2f093800b200b009360aff00aa00a800a600a500a30afe00a1009f009d009c009a0098009600940092008f0933008e008c008a00880086008400820080007e007c00780061005d0059005700540051004f004d004b0049004800460045002b00290026002400220021001f001e001d001c001800140e20000b000900080006000400020000) (by decide +kernel) (by decide +kernel)) (z137Ok.routeTo (v:=(q67xRight.drop 82)) (code:=0x0c590337033503330331032f032d0f030f010efd0efb0ef70ef50ef30c54032a0c500327032503230320031e0ef20ef00eee0eec0eea0ee80fd90c470c450c440c42031a0318031603140312030f030d0ee70ee50ee30ee10edf0edd0edb0c32030b03090307030503030ed70ed50ed30ed10c230c210c1f030102ff02fd02f902f70ecd0ec90c0f0c0d0c0b02f202f002ee02ec02ea02e802e602e302e102de02db02d902d502d302d102ca02c802c602c402c202c002be02bc02ba02b802b602b409740fd40bff0fd3096e02b1096b02b002aa02a602a502a0029c0299029702920290028d028802850eb70eb50bec027f027b027902770eb00eae0eac027502720270026e026a0267026502620eab025c025a02570255024d024b02420240023d023b0238023502320230022d0ec309710ea10ebf0ebe0e990ebd0fc70963096102a302260e9802a202240e96022002a1021d0e93029a0295021a02160211028b028202060201027301fd0b880bce01f9026801f6026301f201f0025d01ed01ea01e802580ea50e850e830bb501e401e201df01dd02490fc50fc3023e01d601d4023901d101ce0236023301c6022e01c101bf022b01bb01b901b701b5022a01b00e810e7f0e7e0e7d0e7b09580fc0095609540e750e7301ad01ab0e7201a801a501a40e700e6e019e019b020f0198019601920190018d018b01ff018401820180017b017801760b350173016f016d016b01690e680e660b2c016601630161015e015c015a0157015501530151014b01490147014501430141013f013d013b013909510e620e600e5f0fbc0e5d0e5a01350e560130012d0b2301260124012201200b21011a011701150b1f0110010d010a010701050103010100fe00fc00f900f70fbb01330e4e0e540e53094700f3012b0e480e44012800ee00ec00e800e6011200e3010e00e0010800ff00fa0fb50e410b1509410e3c0e3a0fb400d400d20e3800cf00cd00cb093e00c800c200bd00bb00b8093b0e330faf00c300b1093700b900b600a900a700b500a400a200b400a0009e00b3009b0099009700950093009009340af9008d008b00890087008500830081007f007d00790062005e005a0058005500520050004e004c004a0ae100470ae0002c002a00270025004300410020003c003b0aca00190ac00abd0028000a00230007000500030001) (by decide +kernel) (by decide +kernel))
def z150 : Cubes := q68xInput
theorem z150Ok : Cover pMidFive .post 512 z150 :=
  q68xDone.apply (z137Ok.routeTo (v:=q68xLeft) (code:=0x0627062606240622061d061b061906170615061306110610060e060b0da30da10da00d9e0d9c0d9706090607060606040d9606020d950d920d900d8e0d8b0d8905ff05fd05fb05f905f705f605f405f205f105ef0d860d8405eb05e905e705e405e205e005de09bf09bd09b909b70f81101409b509b4100d09b309b209af05d909ad0d7b0f7d0d790d7705ce09ac05cb05c805c605c405c005be05bc05ba05b705b505b305af05ad05ab05a905a505a305a1059f059d059a05980596059405920590058e058c058a05880586058505830581057f057b05790577057505730571056f056d056b05690567056505630561055f055d055b05590557055505530551054f054d054b05490d760540053e053c0536053405320530052e052c052a0528052605240d740d720d700d640d620d60051c051a0518051605140d5e051205100d58100a0d55100910070d500d4e0d4c0d4a050e050c050a050805060d47050305010d4504ff0d440d420d400d3e0d3d04f904f704f504f304f104ef04ed04e904e70d3604e404df04dd04db04d904d704d504d304d10f790f750f731004100209a1099f04cd0d2f0fff04c704c204bf04bc04ba04b804b504b304b104af04ad04ab04a904a704a504a204a0049d049b04980496049404920490048e048a0488048504830d2c0d2a047d047a0478047504730470046e0d290d270d240d1f0d1d0d1a0d18046b04680466046304610d120f6f0d0f0d0d0d0a0d080f6c0ffd0d050d030d000cfe045e045c0cfc0cfa0cf80cf60cf40f670f650f630f610ff90ff60cf20cef0ced045604530ceb0ce90f5e0ff40f5b0ce60ce40cdd0cdb0450044e044c044a044804460cd904430441043f043704340432042f042b042904260424041f0998099609950ff009930992099109900f560f540f530fea0f4f0fe7098e041b098c0418098a09880ccd04120ccc040b040a04090407040504040403040103fe0ccb0cc903fb03f903f703f603f403f103ef03ec03ea03e803e503e303e00cc80f4e0f4c0cc60cc40cc10cbf0cbe03dd03db03da03d803d603d20f4b0f490f470cbc0cba0cb80cb70cb50cb20cb00cae0cad0cab03ce03cb03c903c503c30f460f440f420f410f3f0f3e0f3c0f3a0f390f370f350fe60ca30ca103c203c003bd03bb0f340f320f300f2f0f2d0f2c0f2a0fe40f290f270fe203b903b703b60f250fe10f220f200f1f0f1d0f1b0c8603ae03ab03aa0c7c0c790c770c7503a803a603a403a3039d039a0398039603930391038f038e03890387038503830381037f037d037b03790985098309820f190f170f150f130fdd097d097c0c66097a09780f0f0f0d03720f0b036f0c65036a0fda03670365035d035b03590357035503530c640c62034d034b03490347034503430f060f040c5b0340033e033c0339) (by decide +kernel) (by decide +kernel)) (z137Ok.routeTo (v:=q68xRight) (code:=0x062806bf06250623061e061c061a061806160614061206ba060f06b50da40da20dba0d9f0d9d0d98060a060806b20605060306af060106aa0d910d8f0d8c0d8a060005fe05fc05fa05f806a605f505f306a305f005ed0d8505ec05ea05e8069d05e305e105df09c009be09ba09b80f82101510110d80100e0d7e0d7c09b005da09ae05d80f7e05d505d005cf100b05cc05c905c705c505c105bf05bd05bb05b805b605b405b005ae05ac05aa05a605a405a205a0059e059b05990597059505930591058f058d058b058905870636058405820580057c057a05780576057405720570056e056c056a05680566056405620560055e055c055a05580556055405520550054e054c054a05480541053f053d0537053505330531052f052d052b0529052705250d750d730d710d650d630d61051d051b0519051705150d5f051305110d590d570d560d5410080d510d4f0d4d0d4b050f050d050b050905070505050405020d46050004fe0d430d410d3f04fb04fa04f804f604f404f204f004ee04ea04e804e604e504e004de04dc04da04d804d604d404d20f7a0f7610061005100309a209a004ce04cb04ca04c804c304c004bd04bb04b904b604b404b204b004ae04ac0ffe04a804a604a304a1049e049c04990497049504930491048f048b0489048604840d2d0d2b047e047b0479047604740471046f046c0d280d250d200d1e0d1b0d190d1404690467046404620d130d110d100d0e0d0b0d090f6d0f6b0ffc0d040d010cff0cfd045d045a0cfb04590cf70cf50f680ffb0f640ffa0f600ff70cf30cf00cee045704540cec0cea0ff50ce80f5c0ce70ce50cde0cdc0451044f044d044b0449044704450444044204400438043504330430042c042a0427042504200f7409a709a50f590cd1099e099d099c0f710f550f700feb0f500fe8098f04be098d0419098b098904170413040d040c04b704aa0408040604a4049f040203ff0d2e0cca048703fa03f8048203f5048103f0047c03eb03e903e603e4046d0d260cc70f4d0d210cc50d1c0cc00d170cbd03dc046a03d903d703d30f6e0f4a0f480d0c0cbb0cb90d070cb60d060cb10caf0d020cac03cf03cc03ca03c603c40f6a0f450f430f690f400f660f3d0f3b0f620f380f360ff80ca40ca20c9f03c103be03bc0f5f0f330f310f5d0f2e0f5a0f2b0fe50ff30f280fe303ba03b804520f260cd80f230f210ff20f1e0f1c0cd5043903ac043604310cd40c780c76042803a703a50423039e042203990397042103920390041e038a03880386038403820380037e037c037a098609840c6e0fdf0f180f160f140fde097e0c670377097b097903740f0e03730f0c0370036d036b036903680366035e035c035a0358035603540f080c63034e034c034a0348034603440f070f050c5c0341033f033d033a) (by decide +kernel) (by decide +kernel))
def z151 : Cubes := (q69xInput.drop 0)
theorem z151Ok : Cover pMidFive .post 432 z151 :=
  (q69xDone.slice (offset:=0) (m:=432) (by decide +kernel)).apply (z137Ok.routeTo (v:=(q69xLeft.drop 0)) (code:=0x0abb0ab90aae0aaa0aa90aa20a9c0fab0a9a0a980a96091d10a60a8e0a8b0a890a86091010a00a7f09060a6d0a6b0a690a660a6308f910950a610a5e0a5b0a5608ed109008e708e008de08db0a4c0a450a430a410a3f08d60a3e0a3d1084108308cb08c91081108008c508c408c208c008bf08bd08bb08ba08b808b608b408b208b00a380a360a310a2c0a2b107a0a2a08ab10780a2810730a270a251070106f08a308a1089e089c0899089508930891088f088d088b08890887088508830881087f087d087b087908770875087308710a200a1d0a1c106d0a180a17086c086a0866085b0859085708540852084f084d084a0848084508430840083e083b0839083608340831082e082c08280a120a110a0e0a0910600a08105f105d0a050a030a020a010a0010571056081f10541053105210511050104e0814081308120810080e080d080b08090808080608040803080107ff07fe07fc07fa07f807f707f507f307f207f007ee07ec07ea07e907e707e507e407e207e007de07dd07db07d907d807d607d407d207d107cf07cd07cb09fb104c09f8104609f709f509f109ee09ed09eb09e809e707c6103a0dd5103909e607bf07bc0dd307b207b007ae07ac07aa07a807a607a407a207a0079e079c079a07980796079407920790078e078c078a07880786078407820780077e077c077a07780776077407720770076e076c076a07680766076407620760075e075c075a07580756075407520dd10dcf0750074e074c074a074807460dce07430741073f073d073b073709e409e209e109df09db09d9103610341032102e102a102909d6073010260dc2072707240721071f071d071b0719071707130711070e070c070907070704070206fe06fb06f906f606f406f106ef06ec06ea06e606e306e106de06dc06d906d706d406d206cf06cc06ca06c706c506c206c00dc00dbe06bd06bb06b806b606b30dbb0db80db606b006ad06ab06a80db406a406a1069f09d309cf09cd09cb09c90f8a0f86101e0da9101c09c60da706930da60689101a0da50684068306820680067f067d067c067a067906770676067406720671066f066d066c066a066806670665066306620660065e065d065b065906580656065406530651064f064e064c064a064906470645064406420640063f063d063b063906370635063306310630062e062c062b0629) (by decide +kernel) (by decide +kernel)) (z137Ok.routeTo (v:=(q69xRight.drop 0)) (code:=0x0abc0aba0aaf0e1e0aad0aa30a9d0fac0a9b0a990a97091e091b0fa809160a8a0a870911090f0e1b09070a6e0a6c0e170a670a6408fa10960a620a5f0a5c0a5708ee08eb08e808e108df08dc0a530a460e090a420a4008e40e06108508d108e208cc08ca08c808c708c608dd08c308c108da08be08bc08d908b908b708b508b308b10a390a370e010a2d0e0008ae0dff08ac10790a2910740dfa0a2608a608a508a408a2089f089d089a0896089408920890088e088c088a08880886088408820880087e087c087a08780876087408720df40a1e0df2106e0dee0dea086d086b0867085c085a0858085508530850084e084b0849084608440841083f083c083a083708350832082f082d08290a1b0a190dec0a0a10610de40869105e0a060a04105a1058106208210820085e1055081d081b081a085d08160815085608510811080f084c080c080a084708070805084208020800083d07fd07fb07f9083807f607f4083307f107ef07ed07eb083007e807e6082b07e307e107df082a07dc07da082707d707d507d3082607d007ce07cc09fc104d09f910470dde104509f209ef104409ec1041103e07c7103b07c407c2103807c007bd07b407b307b107af07ad07ab07a907a707a507a307a1079f079d079b07990797079507930791078f078d078b07890787078507830781077f077d077b07790777077507730771076f076d076b07690767076507630761075f075d075b07590757075507530dd20dd00751074f074d074b074907470745074407420740073e073c073809e509e30dcb09e009dc09da103710351033102f102b073410270731072e072c0728072507220720071e071c071a071807140712070f070d070a07080705070306ff06fc06fa06f706f506f206f006ed06eb06e706e406e206df06dd06da06d806d506d306d006cd06cb06c806c606c306c10dc10dbf06be06bc06b906b706b40dbc0db90db706b106ae06ac06a906a706a506a206a00dc80dc70dc609cc09d50f8c0f87101f0729101d09c706960694068b068a068706850716071507100681070b067e0706067b0701067807000675067306fd0670066e06f8066b066906f30666066406ee0661065f06e9065c065a06e80657065506e50652065006e0064d064b06db0648064606d60643064106d1063e063c063a063806ce0634063206c9062f062d06c4062a) (by decide +kernel) (by decide +kernel))
def z152 : Cubes := (q78xInput.drop 89)
theorem z152Ok : Cover pMidFive .post 322 z152 :=
  (q78xDone.slice (offset:=89) (m:=322) (by decide +kernel)).apply (z137Ok.routeTo (v:=(q78xLeft.drop 89)) (code:=0x092f092e092d09290928092609250e1d09220921092010a9091a09190918091510a30a8810a210a10912109e0908090509040903090208ff08fe109a10990a68109810970f9a0a650e0f108f108e08e6108d108c108b108a108908e3108808d410871086107f107e08a81077107610751072107108681068106710660864086308620861106510641063105c105b105908170ddf1049104810431042103d103c07b707b6073a07391028072d1025102407230db5069e0db010220dac0692068e068d06880d9b0d9a0d9905ee05e605e510190d821013101205d705d60d7a05d305d20d690d680d670d660d490d4804fd04fc04e304e204e10d35100104cf100004c504c404c10465045b0cf104550cda0cd30ff10cd20416041404110410040f03d503d403c803c70ca60ca00c9e0c9d0c9c0c990c930c910c8f0c8e0c8d03b50c8703ad0c800c7d0c700c6b0c6a0fdc037603750371036e0fdb0f0a0f090c5d0c5103210c4f0c4e0c4d03100c3f0c3d0c3c0c3a0c390c350c330c2d0c2c0c2b0c2a0c270c2502f50c1b0c170c1502e402df02dc0c070c030fd50c0202b202ae02ab02a802a70bf30bf10bed0bea0be80be70be30bdd0bdb0bda0bd90bd40bd20bcd0bcc0bcb0bc70bc50fcf0fcd0bbd0bbb02530bb70bb6024702440bb20bad0fcb0fc902210baa0ba70ba50ba20ba10b9f0b9d0b9b0b9a0b980b960b940b930b920b8b0b890b830b820b810b800b7f0b7a0b780b750b740b730b710b6f0b6d0b6a0b680b6601bd0fc101a601a00b520b500b4e0b480b470b450b420b410b400b3d0b3b0b390b340b320b300b2e014f014c01320fb9012e0b1c0b1b0fb80b170fb600db0b1000c90b0e0b0c0b0a0b080b060b040b020afc00910afa0af60af50add0ac5) (by decide +kernel) (by decide +kernel)) (z137Ok.routeTo (v:=(q78xRight.drop 89)) (code:=0x0ab70ab60ab50e1f0ab1092a0aac0aab0aa609240aa10aa00e1c10a810a70a940a930a920a900a8f10a40a84109f109d0a7d109c109b0a7c0a7b0a790a780a770a750a740a710a700e110a590a5810941093109210910a550a540a520a4f0a490a480a4710820e04107d107c0a330a320a2f0a2e0df50a230a220a21106c106b106a10690a160a150a140a0d0a0c0a0b104f09ff09fe09fd09ea09e909f409f31040103f0dcd0dcc09de1031103009d710230dbd0db309d409d209d10dae10211020101b06210620061f0d8d0d880d870d8309c209bc09bb100c0f8010161010100f053b053a05390538051f051e0d530d520d3c0d3b0d3a0d3909a80d3409a90f7b0d320d3104720460045f0cf90458099b099709940fec0fe90ccf0fef0fee03e203e103d103d00ca703cd0caa0ca90ca80ca503bf0c920c900c9b0c9a0c8a0c880c8c0c8b0c7e09870c6f098109800c710c6c0c690f120f110c68097f0342033b032b0c580c570c56031c0c400c3e0c4c0c4b0c4a0c360c340c2e0c3b0c380c370c280c260fd70c290c180c160c1d0fd60c1a09770c060c0509720c040bfe0bfd0c010c00028e0bf702860beb0be90bf00be40bde0bdc0be60be50bd50bd30bd80bd70bd60bc80bc60fd00fce0bca0bc90bb90bb80bc002480bbc09690bae0fcc0fca0bac02140ba80ba6020d020c0ba00b9e0b9c02070b990b970b950ba40ba30b8c0b8a0b910b900b8f0b8e0b8d0b7b0b790b860b850b840b7e0b7d0b7c0b6b0b690b6701cf09590b560b570b530b51018e0b4d0b4c01850b4b0b4a0b490b3e0b3c0b3a0b3f0b330b310b2f0b2a0b290b240fba0b25094c094b0b1a09480fb70b14093f0b0f093c0b0d0b0b0b090b070b050b030afd0afb09350af80af700440017) (by decide +kernel) (by decide +kernel))
def z153 : Cubes := (q87xInput.drop 187)
theorem z153Ok : Cover pMidFive .post 325 z153 :=
  (q87xDone.slice (offset:=187) (m:=325) (by decide +kernel)).apply (z137Ok.routeTo (v:=(q87xLeft.drop 187)) (code:=0x07330732072f072b072a0726069c0f85069b0daa069a0f84069906980697069506910690068f068c06860d940d93101810170d8105dd05dc05db05d405d105cd05ca05a805a7059c057e057d0d6f0d6e0d6d0d6c0d6b0d6a0d5d0d5c0d5b0d5a04ec04eb0f780f7704d00d3304cc04c904c604770d230d220d160d15043e043d043c043b043a042e042d041d0f520f51041c041a0415040e03ee03ed03e70cc30cc20cb40cb303b403b303b203b103b003a90c7f03a203a103a0039f039c039b03950394038d038c038b0c720378036c0c600c5f035203510350034f0c5e0ef90ef80c5202fb02fa0c1c0ecf0ece02f40c1902f30c0902d702d602cf02ce02cd02cc02cb0ec20ec102ad02ac0bfb0bfa0bf60bf50ebb0bf4028a02890bee027d027c0eb30eb20eb10be1026c026b0bbe0260025f025e0ea70ea6025202510250024f024e024602450bb302430e9e0e9d02290228022702230222021302120e8d0e8c0e8b0204020302020e8a0e890b7701f301eb01e00b620b610b600b5f01da01d901d801cb01ca01c301c201b201b10e790e7801ae01aa01a901a201a1019f019c0e690b4f0188018701860b46017d017c0179017101700164015f0158014e014d0e5b013701360131012a0129011c011b01180b1e0111010b00f40e4b0e4a00f100f000ea00e90b1200da00d900d800d700d600d500d100d000c700c600c500c400c000bf00be00af00ae00ad00ac00ab007b007a00770076007500740073007200710070006f006e006d006c006b006a00690068006700660065006400630060005f005c005b0056005300420040003f003e003d003a0039003800370036003500340033003200310030002f002e002d001b001a001600150013001200110010000f000e000d000c) (by decide +kernel) (by decide +kernel)) (z137Ok.routeTo (v:=(q87xRight.drop 187)) (code:=0x0dc50dc90dc3102d102c0dc409c80db20f8b09d00db109ce0f830daf09ca09c50f890f880dad0dab0da8060d060c09c409c309c10f7f0d7f09b60f7c0d780d7d09b105c305c205b905b205b105470546054505440543054205230522052105200d380d3709ab09aa0f7209a60d3009a409a3049a048d048c0480047f0ce30ce20ce10ce00cdf0cd70cd60f58099a09990f570cd00fed0cce03f303f2040003fd03fc03df03de0c980c970c960c950c940c890f240c850c840c830c8203af0c810c740c730c7b0c7a0fe00f1a0c6d0f1003640363036203610360035f0c610eff0efe0c5a0c300c2f0eda0ed90ed80ecb0eca0c240ec70c080ec60c140c130c120c110c10097609750ec50ec4029e029d0bfc0bf90ebc0bf8029402930bf2028102800eba0eb90eb80bef0be00bdf0fd10bd10bd00bcf0ea90ea80bc40bc30bc20bc10bbf0bb40ea40ea30bba096809670bb10bb00baf0e9b0e9a021802170e910e900ba9020b020a02090e8f0e8e0e880e870b870b760b720b650b640b630b700b6e0b6c0b5c0b5b0b5e0b5d01c801c7095d095c095a0b5a0b590e770e760b580b550e6c0e6b0b54019401930e6a0b440b43017e0b380b370b360b2b0b2d0e640e630b280b270b260e5e0e580e570e520b22011d0e510b200b1d0b19094a09490b180e4f0e460e45094409420e400e3f0e3e0e3d0b130e360e350e340fb20fb10fb00e320e310e300e2e0e2d0e2c0b010b000af40af20af30af10af00aef0aee0e2b0e2a0e290e280e270e260e250e240aed0aec0aeb0ae90e230e220aea0ae80ae70ae50ae60ae40ae30ae20e210adf0adc0ade0adb0ada0ad80ad90ad70ad60ad40ad50ad30ad20ad00ad10acf0ace0acd0acc0acb0ac90ac70ac80ac60ac40ac20ac30ac10abf0abe) (by decide +kernel) (by decide +kernel))
def z154 : Cubes := (q88xInput.drop 0)
theorem z154Ok : Cover pMidFive .post 113 z154 :=
  (q88xDone.slice (offset:=0) (m:=113) (by decide +kernel)).apply (z137Ok.routeTo (v:=(q88xLeft.drop 0)) (code:=0x09310930092c092b10ab0927092310aa0fae0fad091f091c091710a5091409130fa70fa60a7e090d090c090b090a09090e18090109000fa10fa00f9f08fd0e150e130f9c0f9b08fb08f808f708f608f408f308f108f008ef08ec08ea08e908e508d80e0b0e0a0f9808d708d508d308d208d008cf0e0508ce08cd0e0308af08ad08aa08a90f970dfc08a70df708a0089b089808970df30870086f0df0086e0de808650860085f08250f9608240f950f9408230f920822081e081c081908180ddc07ca0dda07c907c80f8f07c507c307c107be07bb07ba07b907b807b50dca07360735) (by decide +kernel) (by decide +kernel)) (z137Ok.routeTo (v:=(q88xRight.drop 0)) (code:=0x09320ab80ab40ab30ab20ab00aa80aa70aa50aa40a9f0a9e0faa0fa90a950a910a8d0a8c0a850a830a82090e0a810e1a0a800e190fa50fa40fa30fa20a6a0a7a0a760a730a720a6f0e160f9e0e1408fc0f9d08f508f20a600a5d0e120a5a0e100a510a500a4e0a4d0a4b0a4a0e0e0e0d0e0c0f990a440e080e070a3c0a3b0a3a0dfe0e020a350a34107b0a300dfd0dfb0df90df80a240df60df10a1a0ded0a1f0def0deb0de90de70a130de50a070a100de60a0f0de20de30f930de10de009fa0ddb09f00f910ddd09f60f900f8e0dd90dd40dd8104b104a0dd70dd609dd09d80f8d) (by decide +kernel) (by decide +kernel))
def z155 : Cubes := z138.append 23 z139
theorem z155Ok : Cover pMidFive .post 279 z155 :=
  z138Ok.append z139Ok
def z156 : Cubes := z140.append 256 z141
theorem z156Ok : Cover pMidFive .post 512 z156 :=
  z140Ok.append z141Ok
def z157 : Cubes := z142.append 256 z143
theorem z157Ok : Cover pMidFive .post 512 z157 :=
  z142Ok.append z143Ok
def z158 : Cubes := z144.append 256 z145
theorem z158Ok : Cover pMidFive .post 466 z158 :=
  z144Ok.append z145Ok
def z159 : Cubes := z146.append 215 z147
theorem z159Ok : Cover pMidFive .post 370 z159 :=
  z146Ok.append z147Ok
def z160 : Cubes := z148.append 1 z149
theorem z160Ok : Cover pMidFive .post 431 z160 :=
  z148Ok.append z149Ok
def z161 : Cubes := z150.append 512 z151
theorem z161Ok : Cover pMidFive .post 944 z161 :=
  z150Ok.append z151Ok
def z162 : Cubes := z152.append 322 z153
theorem z162Ok : Cover pMidFive .post 647 z162 :=
  z152Ok.append z153Ok
def z163 : Cubes := z155.append 279 z156
theorem z163Ok : Cover pMidFive .post 791 z163 :=
  z155Ok.append z156Ok
def z164 : Cubes := z157.append 512 z158
theorem z164Ok : Cover pMidFive .post 978 z164 :=
  z157Ok.append z158Ok
def z165 : Cubes := z159.append 370 z160
theorem z165Ok : Cover pMidFive .post 801 z165 :=
  z159Ok.append z160Ok
def z166 : Cubes := z161.append 944 z162
theorem z166Ok : Cover pMidFive .post 1591 z166 :=
  z161Ok.append z162Ok
def z167 : Cubes := z163.append 791 z164
theorem z167Ok : Cover pMidFive .post 1769 z167 :=
  z163Ok.append z164Ok
def z168 : Cubes := z165.append 801 z166
theorem z168Ok : Cover pMidFive .post 2392 z168 :=
  z165Ok.append z166Ok
def z169 : Cubes := z167.append 1769 z168
theorem z169Ok : Cover pMidFive .post 4161 z169 :=
  z167Ok.append z168Ok
def z170 : Cubes := z169.append 4161 z154
theorem z170Ok : Cover pMidFive .post 4274 z170 :=
  z169Ok.append z154Ok
def z171 : Cubes := (q30xInput.drop 210)
theorem z171Ok : Cover pMidFive .post 46 z171 :=
  (q30xDone.slice (a:=210) (m:=46) (by decide +kernel)).cover
def z172 : Cubes := q31xInput
theorem z172Ok : Cover pMidFive .post 256 z172 :=
  q31xDone.cover
def z173 : Cubes := q32xInput
theorem z173Ok : Cover pMidFive .post 256 z173 :=
  q32xDone.cover
def z174 : Cubes := q33xInput
theorem z174Ok : Cover pMidFive .post 256 z174 :=
  q33xDone.cover
def z175 : Cubes := q34xInput
theorem z175Ok : Cover pMidFive .post 256 z175 :=
  q34xDone.cover
def z176 : Cubes := q35xInput
theorem z176Ok : Cover pMidFive .post 256 z176 :=
  q35xDone.cover
def z177 : Cubes := (q36xInput.drop 0)
theorem z177Ok : Cover pMidFive .post 131 z177 :=
  (q36xDone.slice (a:=0) (m:=131) (by decide +kernel)).cover
def z178 : Cubes := (q49xInput.drop 155)
theorem z178Ok : Cover pMidFive .post 101 z178 :=
  (q49xDone.slice (a:=155) (m:=101) (by decide +kernel)).cover
def z179 : Cubes := (q50xInput.drop 0)
theorem z179Ok : Cover pMidFive .post 229 z179 :=
  (q50xDone.slice (a:=0) (m:=229) (by decide +kernel)).cover
def z180 : Cubes := (q69xInput.drop 432)
theorem z180Ok : Cover pMidFive .post 80 z180 :=
  (q69xDone.slice (offset:=432) (m:=80) (by decide +kernel)).apply (z170Ok.routeTo (v:=(q69xLeft.drop 432)) (code:=0x00c900c700c600c506f40f490f470f4400bd00bb00b700b300b100ae00ac00aa00a800a600a406f20f420f4000a0009e0f3e009600930091008f008d008b008806ee0f3c0f3a00740072006d006a0f2f0f2d0f2b0f290f23005800560051004e004c06ea0049004700450043004200410dbb00380036003400320030002e002a00270026002400230022001f0016001400120010000e000c0009000600020000) (by decide +kernel) (by decide +kernel)) (z170Ok.routeTo (v:=(q69xRight.drop 432)) (code:=0x00ca00c80105010206f50f4a0f480f4500be00bc00b800b400b200af00ad00ab00a900a700a506f30f430f4100a1009f0f3f0097009400920090008e008c009d00870f3d0f3b008a0089006e006b0f300f2e0f2c0f2a0f24005900570052004f004d004b004a004800460044087408730f1a00390037003500330031002f002b0040003d0025086b086a00200029001500130011000f000d000a000700030001) (by decide +kernel) (by decide +kernel))
def z181 : Cubes := q70xInput
theorem z181Ok : Cover pMidFive .post 512 z181 :=
  q70xDone.apply (z170Ok.routeTo (v:=q70xLeft) (code:=0x07a00ebc0eba0eb705a1059a059805960593058f058a058805830581057e057c05790576056b079607910eb50eb4078d0557055405520550054e054b0549054605440542053e053c053a053605340530052f052d052805240522051c0519051407810eae077b10460eaa0508050104fd04fb04f704f504f304f104ef04ed04e704e404e204e004d904d704d504d304cd04cb04c604c404c204bf04bd04ba0ca30ea804b204b004ac04a707770ea5103c0497049504930490048e048a048804830480047e047b04790470046e0468046604620460045e045b0c6b04570455044f044c04480444076b0766076307600e9f075d102f0e9b0437042e042c042a042904270425042404220420041c041a041804120410040d040b040903ff03fd03fb03f903f703f603f40c010e990e9703f303f103ef102a03ed03eb03e90e9603e803e60e9403e203df03d903d603d4102807510e8d03bd03bb03b903b703b503b303b103ad03ab03a903a503a303a1039d039b038c1019101710150e890e870b71101310110e8503870b5f0e83100f0e810e7f03820380037e037a037803750372036e036b0369074b074503580350034e034b034903460342033d033b1005100310010fff0ffc033303300329032703250323073e0e720ff90e6c031803160310030c030a0308030703050304030102ff02fd02fa02f802f502f302ea02e602e40ff00fee0e660e610fed0feb0fe90a500fe70fe50fe30a460fdf0fdd0fdb02db02d902d702d102cf02cd02cb02c902c702c50e4f0e4d02b402b002ae02ac02a902a702a4029e029b02990fd7029502920e4c0290028c028a0fd00e4b0fcd0fcc0fca0fc80fc60fc40fc10fbf0282027702730271026f026c026a026802660fbd0fbb0261025802550252024f024d024b02470fb90241023f0fb50e2602350fae02330faa0fa80fa60fa40e150fa20fa00f9c02270225021e021c0219021702140211020f0f99071407110f940209020201fc01fa01f801f601f30e0801f201f001ee01ed01eb01e701e501e30f910f8f0e040e0001e201e00f8a01dd01db01d90f8801d601d401d101cf01cc01ca01c701c501c301c001bd01bb01b901b801b101af01ad01ab01a9070e0f7707070f7201a0019a0197019401930191018f018d018a018801860f6e0f6d01820ddf0f680180017e017c017a0f650178017601740172016f016d016b01690165016301610f610dd3015f015d015b015901530151014f014d014b014901470145014307030dd1013d0f5a013a013701340131012e012b01290f58012601230f550121011f011c0119011601140112010f010d010b01080106010306fd06fb0f5106fa0dcb00fb0f4d00f500f300f000ee00ec00eb00e800e700e500e300e200e000dd00dc00da00d600d500d300cf00ce00cc00cb) (by decide +kernel) (by decide +kernel)) (z170Ok.routeTo (v:=q70xRight) (code:=0x07a10ebd0ebb0eb805a2059b0599059705940590058b058905840582057f057d057a0577056c079f07920eb60eb9078e05580555058e0551054f054c054a0587054505430580053d053b0537057b05310578052e052905250572051d056a051507820eaf077c10470eab0509050204fe04fc04f804f604f404f204f004ee04e804e504e304e104da04d804d604d404ce04cc04c704c504c304c004be04bb04b40ea904b304b104ad04a807780ea6103d0498049604940491048f048b048904840481047f047c047a0471046f0469046704630461045f045c045a045804560450044d04490445076c0767076407610ea4075e10300e9c049904870482042b047d042804260478042304210473041b041904130411046d040c040a046503fe03fc045d03f8045903f504540ea20e98045303f203f0102b03ee03ec044e0ea1044a04470e9503e303e003da03d703d5102907520e8e03be03bc03ba03b803b603b403b203ae03ac03aa03a603a403a2039e039c038d101a101810160e8a0e880389101410120e86038803860e8410100e820e8003830381037f037b037903760373036f036c036a074c074603590351034f034c034a03470343033e033c10061004100210000ffd03340331032a032803260324073f0e7c0ffa0e6d0319035c035b030d030b030903540306034d0345030002fe034102f902f602f402eb02e702e50ff10fef0e760e740ffe0fec0fea02e10fe80fe60fe402e00fe00fde0fdc02dc032b02d8032202d0032102cc02ca02c802c60e500e4e02b502b102af02ad02aa02a802a5029f029c029a0fd8029602930fd20a04028d028b0fd10fcf0fce0e380fcb0fc90e330fc50fc20fc002830278027402720270026d026b026902670fbe0fbc02620259025602530250024e024c02480fba024202400fb60fb202360faf02340fab0fa90fa70fa50e160fa30fa10f9d02280226021f021d021a02180215021202100f9a0715071f0f950257020301fd01fb024a01f702440e28023d01f101ef023a01ec098f01e601e40fad0f900e050fac023201e10f8b023001dc01da0f8901d701d501d201d001cd01cb022401c601c4021b021601bc01ba0213020e01b001ae01ac01aa070f0f7807080f7301a1019b01980195091301920190018e090c018901870f6f0de201830f6a0f690181017f017d017b0f6601790177017501730170016e016c016a0166016401620dd40f600160015e015c015a015401520150014e014c014a01480146014407040f5c013e0f5b013b013801350132012f012c012a0f59012701240f5601220120011d011a0117011501130110010e010c01090107010406fe06fc0f5200fd0f4f00fc0f4e013600f400f100ef00ed013000e9012800e600e4012500e100de011e00db00d7011800d400d0011100cd010a) (by decide +kernel) (by decide +kernel))
def z182 : Cubes := (q71xInput.drop 0)
theorem z182Ok : Cover pMidFive .post 167 z182 :=
  (q71xDone.slice (offset:=0) (m:=167) (by decide +kernel)).apply (z170Ok.routeTo (v:=(q71xLeft.drop 0)) (code:=0x085608540852085006e5084b084906e108450842083e083c083706da06d708330831082c082a082810aa10a806d006ce082308210820081d0db00eed06c2081a08140eeb10a006bc06b606b406b106af06ac06aa080d080b080a0808080508030802080007fe07fd07fb07f907f707f506a70ee30ee1069f069b069906980696069406930691068f068e068c068a068807ee0edf0edd07ec0eda108f07eb07e907e71087067506730671066f066d066b06690667066506630661065f065d065b07e007de07d70ecf064b0649064706440642063f063d063a063806330631062d07cd0ecd07c707c407c207c00eca061c061b061906170616061406120610060e060d060b06070602060005ff05fa07bb07b1107307ae10700ec207ad05f305ed05e905e205e005de05db05d905d505d305d105c905c705c505c005bb05b905b705b405b205b005ad05a905a707a2) (by decide +kernel) (by decide +kernel)) (z170Ok.routeTo (v:=(q71xRight.drop 0)) (code:=0x085708550853085106e6084f084a06e208460848083f083d083806db06d80836083206dd082b082910ab10a906d106cf082408220db30db106cd0eee06c3081b08150eec10a106bd06b706b506b206b006ad06ab0daa080c0eea0809109f08040811080107ff0da907fc081007f807f606be0ee40ee206a006b3069a06ae0697069506a90692069006a8068d068b068907fa0ee00ede0edc0edb10900ed807ea07e806770676067406720670066e066c066a06680666066406620660065e065c07e107df07d80ed0064c064a0648064506430640063e063b063906340632062e07d60ed50d920d9007c307c10ece061d0646061a061806410615063c0611060f0637060c063006030601062b05fb0d7707b20d8807af0d870ec30d6c05f405ee05ea05e305e105df05dc05da05d605d405d205ca05c805c605c105bc05ba05b805b505b305b105ae05aa05a807a3) (by decide +kernel) (by decide +kernel))
def z183 : Cubes := (q78xInput.drop 411)
theorem z183Ok : Cover pMidFive .post 101 z183 :=
  (q78xDone.slice (offset:=411) (m:=101) (by decide +kernel)).apply (z170Ok.routeTo (v:=(q78xLeft.drop 411)) (code:=0x0f8d0f8c0956094909480f860f840f830f8209320f7c0f7b092f092e092c01c201b701b601b501b401b301b20de70f760f74091a01a701a5019f019e0f700f6c0f6b0f6709070f6208f4015808ea08e90f5d0142014108db0f5708ce08cd08ca08c90f5008ba08b400d200d10f4c0f46089e089c0076088d088a0070006c0f350f340f330f310f250f21087b0f1e005308780f1b005008750f160f140f120f0f0f0e0f0b0f0a086f086e002d002c002808670f0608650f030f020eff0efe086208610019001800170004) (by decide +kernel) (by decide +kernel)) (z170Ok.routeTo (v:=(q78xRight.drop 411)) (code:=0x01ea01e901e801df01de0f870f85093d093c0f810f800f7f09350f7e0f7d0934092d092b092a0f7a0f7901c1070c070b0f7509210920070901a809190f71018c018b018501840f640f6308f308f208f10f5e070207010133012d0f5408d108cc08cb0f5300ea08b508b300d806f808ac06f0089f088f088e088b007108890f370f36087d0f320f260f22087c0f20087a08790f1c087708760f170f150f130f110f100f0d0f0c0f090f08086d086c06e908680f07001d0f050f040f010f000efd0efc0860085f085e0005) (by decide +kernel) (by decide +kernel))
def z184 : Cubes := q79xInput
theorem z184Ok : Cover pMidFive .post 512 z184 :=
  q79xDone.apply (z170Ok.routeTo (v:=q79xLeft) (code:=0x107d0d8f062a107b107a0d8c062806270d890626062506240623062206210620061f0d86061e0d810d80060405fd05fc10740d750d7310720d72106e0d6e0d6d106c05f805f605f505f205f105f005ef05e805e705e50d640d610d6005af05ac05ab0d5110660d4f0d4e0d4d05a605a505a405a31060105f059f059e059c0d480d3b0d3a05740d360d3505710570056e056d0d330d2d0d2c105a0d2b10570d290d280d27056610550563056205610560055e055d055c055b055a05560d1a0d19053305320d0b0d0a0d0905260d050d000cff0cfe05230cfc0cfb0cfa0520051f0cf50cf40cf3051b051a051705160cee0ced10520ce7104d05130ce105101044050e050d050a05050504050004dc04db0cd40cd00ccf0cce04ca0cc30cc20cc10cbf0cbb0cba0cb90cb10cad0cac0cab04b904b80ca80ca70ca604b604b50ca00c9f04af04ae04aa04a90c9c10430c990c970c961040103e04a504a10c8c04a0049f049e049d049c049a0c8b04740c890c88046b046a0c820c7f0c7e0c7c0c7b0c780c770c710c700c6d0c6c0c6a0c690c660c650c600c5f0c5c0c5b04520c590c58044b0c540c53044604420c52103a10390e9e10351032043f043d043c102c043904380434043104300c40040504040c3d0c3c04020c3804000c310c300c2f0c2b0c2a0c290c1c0c1b0c1a0c160c150c140c0e0c0d0c080c070c060bfc0bfb0bf60bee0bed0bec03ea0bdf0bde03e703e40bdb03e103de03dc03db0bd70bd60bd40e930e920bd00bce0bcd0bcc0bca0bc90bc7102203cd102003cb03ca03c903c70bc003c503c103c003bf0bbe0bbb03920bb9038e101f101e0bb30baf101d0bae0bad0ba90ba80ba70ba30ba20ba10ba0101c101b0b9c0b9b0b9a0b960b950b940b840b830b820b800b7f0b7e0b740b620b610b540b5303850b47037d0b430b42037703710370036d100e100d0b3a0e7e0b39100a1009036703660365036303620361035e0b310b2b0b280b270b260b230b220b1f0b1e0b140b1310070b100b0f0aea0ae90add0adc0338033703360ad00332032f032e0ac80ac70ac50e710ac30ac10abf0abb0aba03200ab70ab60ff60e6f031d0ff5031a0ab10317031303120311030f030e0aa902f002ec0aa20aa00ff40ff30ff20a9c0a9b0a9a0a8c0a7b0a7a0a6b0a6a0a5c0a5b0a4502df02da0a3a0a350e570a340a310a300a2e0a2d0a2a02c302c202c00a2102be02bd02bc02bb02b702b602b20a1c0a1b0fd60fd50fd40fd30a1202940a05028e09f509e309e20fc3028009af027b027a0279026e09a70e2e09a509a409a2099f02640263025b025a099d099b09990fb70fb40fb30996023909910fb10fb00990023709780974022309730222022109710e0b0e0a096c096a09680f96020c020b0962020802070201095b0f930f92095a0f8e) (by decide +kernel) (by decide +kernel)) (z170Ok.routeTo (v:=q79xRight) (code:=0x07d507d4108107ca07c907c80d9307cf07ce0d8e107c0d8d06290d8b10790d8a1078107710760d840d830d7e05fe0d7907be07bf0d7807bd07bc07b607b507b407b30d7405f90d6b0d690d7110710d700d66106a1069106805d805d705b60d530d5207ac07ab07aa07a507a410671065106410630d4c10620d491061059d05950d3f0d3e05750d390d3805730d37056f0d34079e0d320798079d079c0d3107950794079310590d2a0d1f10530d2410560d2105640d20105405690d1e05480547053905380d120d110d10052b052a0d080d070d0605270d030d020d0105210cfd0cf90cf80cf7051e0cf605180cf2078907880785077d07801051077e104f0ce60ce5104c1049050f0cde0cdc04ec04eb04e60cd90cd80cd704d20ccd0ccc0ccb0cca0cc60cc50cc40cbc0cb80cb70cb604bc0cb50cb00caf0cae04b70caa0ca50ca40ca20ca104ab0c9e077607750774077a07790c9a07710c95103f0c9104a60c8f04a40c8e04a2103b0492048c048604850477047604720c870c860c850c840c810c800c7a0c790c760c750c730c720c6f0c6e0c680c670c640c630c610c5e0c5d0c5a0c570c560c5504430770076d076a07690765076210380c4a1034075f0c471031043e043b0c42041f041e041d041704160415040f040e0c3f0c3e04030c3b0c3a04010c2e0c2d0c2c0c280c270c260c1f0c1e0c190c180c170c0b0c0a0c050bf90bf80bf70bf50beb0bea0be80be10be00be50bdc0bda0bd90bd8075c075b075a075907580757075607550754075310270bcf1024075003d10bc6102310210bc30bc103cf03ce0bc503af03a803a703a0039f0bbc039403930bba03910390038f0bb8038b038a039a039903980397039603950bb20bb10bb00bac0bab0baa0b990b980b970b930b920b910b810b730b720b640b630b5c0b520b500b490b480b440b410b400b3f074e074d074a074907470b3b07440b380743100c0b3410080b330b36035a03480357035603550b2c03440340033f0b210b20033a0b1d03390af80af70ae80ae70ae60adb0ad90ad40ad70ad10ace07420741073d073c073907380740073b073a0ac2073707360abd0abc0ffb0ac40ff70ab80ab5031e0ab30e6e031c0ab202fc02fb02f703020aaa02f202f102ef02ee02ed02e902e802e302e20a7d0a7c0a690a680e5c0a4f0fe20fe10733073507340a33072e07310730072c072b072a0fda072902c40a2907280a260a230fd90a2002ab02a60a1d02a302a202a1029d029802970291028f028902880fc709ba0e3209b109b909b809b00726072507240723072209a609a307210265099e0254025102490fb8099802460245023e02430995023c023b02380f9f0f9b0e0f0f9e0977022b071d071c071b0719071807170f970f980969071607130712020a01f9095c01f501f40957) (by decide +kernel) (by decide +kernel))
def z185 : Cubes := (q80xInput.drop 0)
theorem z185Ok : Cover pMidFive .post 58 z185 :=
  (q80xDone.slice (offset:=0) (m:=58) (by decide +kernel)).apply (z170Ok.routeTo (v:=(q80xLeft.drop 0)) (code:=0x10ae10ad06d40db406ca06c906c806c706c10dab10a310a206bf06bb0da606a606a506a406a306a21098069e069d069c10930da21092109106850684108e06810680067f067e067d067c067b067a067906780d9b0d9910850ed20ed106580657065506540653065106350d94062c1080107f107e) (by decide +kernel) (by decide +kernel)) (z170Ok.routeTo (v:=(q80xRight.drop 0)) (code:=0x08440843082f082e10a70daf0dae10a6081908180817081608120da8080f109e109d109c109b109a10990da51095109407f407f307f207f10da40da307ed0da007e60d9f108d0683108c108b108a1089068707e407da07d907dd07dc0d9c07db0d9810841083065a06360d95062f07d307d207d0) (by decide +kernel) (by decide +kernel))
def z186 : Cubes := (q88xInput.drop 113)
theorem z186Ok : Cover pMidFive .post 399 z186 :=
  (q88xDone.slice (offset:=113) (m:=399) (by decide +kernel)).apply (z170Ok.routeTo (v:=(q88xLeft.drop 113)) (code:=0x0ad503350acb0aca0ac9032d032c0abe0ab9031f031b031503140aac0aab0aa60aa50aa40aa10a960a950a8f0a8e0a8d0a8b0a8a0a890a850a840a800a7f0a7e0e690e680a760e670a750a710a700a6f0a6e0a6d0a6c0a640e620a630a5f0a5e0a5d0e5e0e5d0a590a580a570a560a510e5a0e590e580a4d0a4c0a4b0a470a430a3f02dd0a3c0a3b02d602d50a370a3602d402d302d202ce0e550e540a2b0e520e510a2502c102bf02ba02b902b802b30a1e0a1a0a110a100a0f0a0c0a0b0a0a0a060a0009ff09fb09fa09f909f809f709f409f009ef09ee09ea09e909e809e40e460e430e420e4109df09de09dd09d709d609d50e3d0e3c0e3b0e3a0e3909d409d009cf09ce09ca09c909c80e360e3509c609c509c409c009bf09be09bc09bb0286028502840281027f09ab09aa027e027d027c09a90276027509a80e2f0e2b0e290260025f025e025d025c099a09920e23098c098b09870e1f0e1e0e1d0e1c09860983023109820e1b0e180e17097f097e0e120e11022f022e0979022d022c0975022a022902200e0d096f096b09670966020d0e09020602050204020001ff01fe095d09580dfc0dfb0dfa0df909530950094f0df80df70df60df30df2094b094a01d80946094509440deb0dea0de90940093f01d309380937093601ce01c90de801c8092901bf01be09260925092409220de601a60de5091601a401a301a2019d019c019901960910090f090b090a0de10de009080ddb0dda0dd90903090209000dd70dd60dd5017108f608f50168016708ed08ec08eb01570156015508e808e40f5f08e208e108e00140013f013c013908da08d908d708d508d308cf011b0dce08c708c50dcd010000ff08c200fe08bf00fa00f900f800f700f600f208b700df00d908b008af08ae08ad00c400c300c200c100c000ba00b900b600b500b00dc80dc700a300a2009c009b009a009900980095089b089a0086008500840083008200810080007f007e007d007c007b007a00790078007700750073006f06ed0069006800670066006500640063006200610060005f005e005d005c005b005a0055005406eb003f003e003c003b003a0021001e001c001b001a000b0008) (by decide +kernel) (by decide +kernel)) (z170Ok.routeTo (v:=(q88xRight.drop 113)) (code:=0x0ae40ad80ad30ad20acf0acd0acc0e730ac60ac00ff80ab40e7003030ab00aaf0aae0aad0aa30aa80aa70a9f0a9e0a9d0a990a980a970a940a930a920a910a900e6b0e6a0a790a780a770a880a870a860a830a820a810a740a730a720a620a610a600e650e640e630a670a660a650a5a0e600e5f0e5b0a550a540a530a520a440a4e0a4a0a490a480a390a420a410a4002de0a3e0a3d0a38072f0732072d0e530e560a320a2f0a2c0a280a270a240a220a1f02a00a190a180a170a160a150a140a130a020a010a0e0a0d0a090a080a070a0309fe09fd09fc09ed09ec09eb09f60e4a0e490e480e4709f309f209f109e709e609e509e10e450e4409e00e400e3f09dc09db09da09d909d80e3e0e3709c709d309d209d109cd09cc09cb09bd0e3409c309c209c109b209b709b609b5028709b409b309ae09ad09ac07270e310e300e2d072009a10e2c09a00e2a099c09970e2709940993098e0e250e240e22098d098a098909880e210e200e1a0e19098509840e140e13098109800e10097d097c0e0e097b097a0976071e0972071a09700e0c096e096d09650964096309610960095f095e09590e070e060e030e020e01095509540dff0dfe0dfd0df50df409520951094e0df10df00def0dee0ded0dec094d094c0947094309420941093e093b093a0939093309310930071009280927070d0923070a091f091e091d091c091b091809170914091509120911090e090d0de40de309090dde0ddd0ddc09050904090608ff08fe0dd8090108fd08fc08fb08fa08f908f808f708f008ef08ee0706070508e708e608e508e308df0dd00dd208de08dd08dc08d808d608d408d208d0070006ff08c80dcf08c40dcc08c3010108c608c108c008be08bd08bc08bb08b908b808b606f906f708b208b10dca0f4b06f608aa08a908ab00bf08a808a708a60dc908a508a406f10dc608a30dc508a208a108a0089d06ef0dc40dc30dc20dc108990f390f38089808970896089508940893089208910dc00890088c0dbf085b0dbe088808870886088508840883088208810880087f0dbd0dbc087e0f280f270f1f0f1d06ec0872087108700f190f18086908660dba08640863085d085c) (by decide +kernel) (by decide +kernel))
def z187 : Cubes := (q89xInput.drop 0)
theorem z187Ok : Cover pMidFive .post 308 z187 :=
  (q89xDone.slice (offset:=0) (m:=308) (by decide +kernel)).apply (z170Ok.routeTo (v:=(q89xLeft.drop 0)) (code:=0x06e806e70db906e406e310b110b00efb06e010af06df06de0db70ef80ef706dc06d906d60db606d506d30ef306d20ef20ef10db20ef006cb06c606c510a510a406c40ee706c006ba06b906b80ee606a1109710960ed90d9e0682108810860d970ed70ed606560d960650064f064e064d0ecc0ecb10750d850ec90ec80d820d7f0d7d0d7c0d7b0d7a0ec70ec60ec50ec40d6a05f70d670d6505ec05eb05e60d630d620d5f0d5e0d5d0d5c0d5b0d5a0d590d580d570d560d550d540d4a0ec10ec00ebf0ebe05a00d470d460d450d440d410d400d3d0d3c105c0d2f0d2e056805670d250d2305650eb30eb20d1d055f05590d1c0d1b0d150d140d130d0f0d0e0d0d0d0c0d040eb10eb00cec10500cea104e0ead0eac0ce3104b05120ce005111045050c050b05070506050304ff0cdb0cda0cd60cd50cd30cd20cd10cc90cc80cc70cbe0cbd0cb30cb20ca9104210410c930c9004a30c8d049b0ea30c8a0c830c7d0c7404510c5010360c4b0c4804410440102e0c450e9a0c43043a0436043504330432042f0c410c390c340c330c320c220c210c200c120c110c100c0f0c090c040c000bff0bfa0bf00bef0be70be40be30be20bdd03e503d8102603d203d00e8c0e8b0bc403cc03c803c603c403c303c20bbd0bb40b9f0b9e0b9d0b8d0b8c0b8b0b870b860b850b7b0b7a0b790b700b6f0b6b0b670b660b650b5e0b5a0b590b580b570b560b5503840b4f0b4c0b4b0b46037c03740b3d03680b350e7b0e7903640360035f035d0b2e0b2d0b250b240b1b0b1a0b170b160b0c0b070b040b030b020b010afe0afd0afa0af90af60af50e770af20af10aee0aed0aec0aeb0ae30ae20adf0ade0ada0ad6) (by decide +kernel) (by decide +kernel)) (z170Ok.routeTo (v:=(q89xRight.drop 0)) (code:=0x085a085908580db8084e084d084c0847084108400efa0ef9083b083a0839083510ac0ef6083408300db5082d0ef50ef408270826082506cc0dad0eef081f081e081c0dac08130ee90ee80da7080e0ee50807080607ef07f006860da107e50d9d07e307e206590d9a06520ed40ed3108207cc07cb07d10d9107c607c50613060a060906080606060507ba07b907b807b707b0106f0d6f0d760d68106b106d05e405dd05d005cf05ce05cd05cc05cb05c405c305c205bf05be05bd0d5007a907a807a707a60d4b05920591058d058c058605850d430d42079b079a0799105e105d0d30079710580790078f105b0d220d260553054d05410540053f0d180d170d160535052c078b078a078c078407830cf1078707860ceb077f0ce90ce80cf00cef0ce2104a0cdf10480ce40cdd04fa04f904ea04e904df04de04dd04d104d004cf04c904c804c10cc00cb407730c9d07720c980c940c9b0c920ea7048d0475046c04640c62076f0c510768076e0c4e0c4d0c4c10370ea00c4f10330c460e9d102d0c490c44042d04140408040704060c370c360c3503fa0c250c240c230c1d0c130c030c020c0c0bfe0bfd0bf40bf30bf20bf10be90be603dd0bd50bd20bd10e910e900bd30bcb10250bc203d30bc80e8f03b00bbf0bb70bb60bb50ba60ba50ba40b8a0b890b880b900b8f0b8e0b7d0b7c0b780b770b760b750b600b6e0b6d0b6c0b6a0b690b680b5d0b5b0b4e0b4d0b510b4a0b45074f0b3c07480e7d0b3e100b0e7a0b370b32035303520b300b2f0b2a0b290b190b180b1c0b150b120b110b0e0b0d0b0b0b0a0b090b080b060b050e780af40af30b000aff0afc0afb0af00aef0ae10ae00e750ae5) (by decide +kernel) (by decide +kernel))
def z188 : Cubes := z171.append 46 z172
theorem z188Ok : Cover pMidFive .post 302 z188 :=
  z171Ok.append z172Ok
def z189 : Cubes := z173.append 256 z174
theorem z189Ok : Cover pMidFive .post 512 z189 :=
  z173Ok.append z174Ok
def z190 : Cubes := z175.append 256 z176
theorem z190Ok : Cover pMidFive .post 512 z190 :=
  z175Ok.append z176Ok
def z191 : Cubes := z177.append 131 z178
theorem z191Ok : Cover pMidFive .post 232 z191 :=
  z177Ok.append z178Ok
def z192 : Cubes := z179.append 229 z180
theorem z192Ok : Cover pMidFive .post 309 z192 :=
  z179Ok.append z180Ok
def z193 : Cubes := z181.append 512 z182
theorem z193Ok : Cover pMidFive .post 679 z193 :=
  z181Ok.append z182Ok
def z194 : Cubes := z183.append 101 z184
theorem z194Ok : Cover pMidFive .post 613 z194 :=
  z183Ok.append z184Ok
def z195 : Cubes := z185.append 58 z186
theorem z195Ok : Cover pMidFive .post 457 z195 :=
  z185Ok.append z186Ok
def z196 : Cubes := z188.append 302 z189
theorem z196Ok : Cover pMidFive .post 814 z196 :=
  z188Ok.append z189Ok
def z197 : Cubes := z190.append 512 z191
theorem z197Ok : Cover pMidFive .post 744 z197 :=
  z190Ok.append z191Ok
def z198 : Cubes := z192.append 309 z193
theorem z198Ok : Cover pMidFive .post 988 z198 :=
  z192Ok.append z193Ok
def z199 : Cubes := z194.append 613 z195
theorem z199Ok : Cover pMidFive .post 1070 z199 :=
  z194Ok.append z195Ok
def z200 : Cubes := z196.append 814 z197
theorem z200Ok : Cover pMidFive .post 1558 z200 :=
  z196Ok.append z197Ok
def z201 : Cubes := z198.append 988 z199
theorem z201Ok : Cover pMidFive .post 2058 z201 :=
  z198Ok.append z199Ok
def z202 : Cubes := z200.append 1558 z201
theorem z202Ok : Cover pMidFive .post 3616 z202 :=
  z200Ok.append z201Ok
def z203 : Cubes := z202.append 3616 z187
theorem z203Ok : Cover pMidFive .post 3924 z203 :=
  z202Ok.append z187Ok
def z204 : Cubes := (q36xInput.drop 131)
theorem z204Ok : Cover pMidFive .post 125 z204 :=
  (q36xDone.slice (a:=131) (m:=125) (by decide +kernel)).cover
def z205 : Cubes := q37xInput
theorem z205Ok : Cover pMidFive .post 256 z205 :=
  q37xDone.cover
def z206 : Cubes := q38xInput
theorem z206Ok : Cover pMidFive .post 256 z206 :=
  q38xDone.cover
def z207 : Cubes := (q39xInput.drop 0)
theorem z207Ok : Cover pMidFive .post 145 z207 :=
  (q39xDone.slice (a:=0) (m:=145) (by decide +kernel)).cover
def z208 : Cubes := (q50xInput.drop 229)
theorem z208Ok : Cover pMidFive .post 27 z208 :=
  (q50xDone.slice (a:=229) (m:=27) (by decide +kernel)).cover
def z209 : Cubes := (q51xInput.drop 0)
theorem z209Ok : Cover pMidFive .post 197 z209 :=
  (q51xDone.slice (a:=0) (m:=197) (by decide +kernel)).cover
def z210 : Cubes := (q58xInput.drop 0)
theorem z210Ok : Cover pMidFive .post 1 z210 :=
  (q58xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z211 : Cubes := (q59xInput.drop 1)
theorem z211Ok : Cover pMidFive .post 1 z211 :=
  (q59xDone.slice (a:=1) (m:=1) (by decide +kernel)).cover
def z212 : Cubes := (q71xInput.drop 167)
theorem z212Ok : Cover pMidFive .post 345 z212 :=
  (q71xDone.slice (offset:=167) (m:=345) (by decide +kernel)).apply (z203Ok.routeTo (v:=(q71xLeft.drop 167)) (code:=0x0dd90837029f029d02980294029105f705f50281027f027c027a0270026e0a960a940a8e0dac0da30da00d980a8c081508140d8b0d890d860d830810026c026a080c0268026602640261025f025e025c025a0257025505f205f00250024902470244023f0a760a7107fb0d720d700d6907f30a6e0d600d5d07f00a6b07ee07eb07e90236023402320230022e022c022a0a6605e5021b0219020f020e020c0a59020702050a560a540a520d370d3307c50d2f07c20d2c0a4201ff01f801f401ef01ed01eb01e905e105df01de01dc01d501d301d001ce01c801c601c40a3601be01bc07a40a340d120d100d0f079c0d0e0d0b0798079701b80d090d080795079401b70a320d060790078e01b50a310a2f0d0301b20786078401ae01ac01a901a201a0019d01980196019405d6018d018b01840180017a017801760174017301710170016e016c016a0a26016901670769016501630768015c01590155015305d005cb05ca014a01480146013e013d0a24013a0138013601330132012f012d012b0128012601220120011f0118011601120110010d05c50cd10cd00101073c00fd073b00f800f300ee00ec00e900e700e600e400e100df00de00dd00db00da00d900d700d500d400d300d105c007320cc900cd0cc700cb0cc600c9072f00c7072d00c5072c00c200c000be00bc00ba00b800b605b807280cc100b00cbe00ad0cbb00aa0cb800a70cb500a400a1072500940091008b0cb00caf05b405b20cad0cab008800860caa0ca8008500830ca70ca5008200800ca40ca2007f007d0a170a15007c007a007900770a12071d071c006b006a00640717006207150060005e0c9b005c005a0a08071000540a06070e0a04070c070b004d004b00490048070800440c9700420040003e002a002800270026002500230020001f001c001b001800170013000e000b000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z203Ok.routeTo (v:=(q71xRight.drop 167)) (code:=0x0dda083802a0029e02c20295029205f805f602820280027d027b0271026f0a970a950daf0dad0da40da10d990dd8081602a10dd40d8a0d870d84081102990296080d02900267028f028e0260028d025d025b0258025605f305f10251024a0248024502400a770a720d770d730d710d6a07f40d620d610d5e07f10a6c07ef023c023a0237023502330231022f022d022b0a6705e60246021a0210023e020d0a5a020802060a570a550a530a510d340d310d3007c307c00a43020001f901f501f0022901ec022805e205e001df01dd01d601d401d101cf01c901c701c50a3701bf01bd0d160a350d130d110d36079d0a4e0d32079907c407960d0a0d2e0d0707c107930a480d2d0d2b078f01b60a450a300a4101b307b7078501f701ad01aa01ee01a1019e01990197019505d7018e018c01850181017b077601770175077401720772016f0770016b0a27076d0168076a016601640162015d015a0156015405d105cc05d4017f01490147013f01790a2a013b013901370134016d0130012e012c01290127012301210747015b011701130111010e05c60cd2073e0102073d00fe00fb00f900f400ef00ed00ea00e8074900e500e200e0011e011b00dc0119011500d800d6010f010c00d205c10ccb0cca00ce0cc800cc073100ca073000c8072e00c600c400c300c100bf00bd00bb00b900b705bd07290cc200b10cbf00ae0cbc00ab0cb900a80cb600a500a20096009500b5008c05b50cc30cae05b30cc00cac00af00870cbd0ca900ac00840cba0ca600a900810cb70ca300a6007e0cb40a1600a3007b00a00078071f071e008e008d008a00650718006307160061005f0c9c005d005b0a09071100550a07070f0a05070d004f004e004c004a070a0709005909fe00430041003f002b00470046004507050024002106ff001d06fe001906fd0014000f000c002900090007000500030001) (by decide +kernel) (by decide +kernel))
def z213 : Cubes := (q72xInput.drop 0)
theorem z213Ok : Cover pMidFive .post 243 z213 :=
  (q72xDone.slice (offset:=0) (m:=243) (by decide +kernel)).apply (z203Ok.routeTo (v:=(q72xLeft.drop 0)) (code:=0x06f106e406e2059b06d50c8f0593059106cc0f44057e057c06c306bf06bd06bb0c8e057205660563056106b206b006ab055f0f34055a0551054f053d053906a20f2f052709c6069409c0068e0c7e0f2a09b60c790513050a050706860681067f067d0f2704ff04f504f304f104ec04ea04e804e104df04dc04d8067906770f220c630c5d0f1d04d104ce04cc04c704c504c204c004be04bc04b506690f1a0f1604a404a204a00491048f048a048904850663065e065b0c3d0c3a0f0e0f0c0c2f096204750473046a046804660461045f045d04590457045504520450044b04490444044206570ef40ef204370435042d042b042604220420041b04150411064706450ee70c0b06410ee40edf0bff03fc03f903f703f503f403f203f003ec03ea03e803e303e103df03da03d503d103cf03c803c703c3063b06390ed00bdd0eca0bda0ec50ec40bd709150ec00bd203b603b403b103af03a20395038c03880380037e037c0632062e062c0eac08f3036b08e308e0035e035c035403510628062108d108d00e960b740334032a031f031e0318061b061908a30e77061306110e760e75030c0b2a0b260b200b1e0b1c02f102ef02ed02e802e60b0002d802d602d40af002cb02c702c302c002be06050602060002b402a702a50abc0abb0dff0ab6083b0aad0839) (by decide +kernel) (by decide +kernel)) (z203Ok.routeTo (v:=(q72xRight.drop 0)) (code:=0x06f506e506e3059c06dd0c900594059206cd0587057f057d06cb06ca06be06bc0f400584057b057a056206b306b106ac05790f35055b05520550053e053a09d20f30052809c7069509c1068f0c7f0f2b05230c7a051405250508068706820680067e0522050004f604f404f204ed04eb04e904e204e004dd04d9099106780f230c6404d70f1e04d204cf04cd04c804c604c304c104bf04bd04b606730f1b0f1704c404a304a104b90490048b04b404860664065f065c0c4e0c3b0f0f0f0d0c3004ab04760474046b0469046704620460045e045a0458045604530451044c044a0445044306580ef50ef304380436042e042c042704230421041c04160412064806460ee80c0c06420ee50ee00c000430042f03f803f6042a03f303f1042803eb03e9042403e203e0041a03d603d203d003c9041003c4063c063a0ed10c030ecb0bfe0edc0917091604060ec10bd303b703b503b203b003a30396038d03890381037f037d0633062f062d0ead0eaa036c08e40365035f035d03550352062b06220e9c0b7a08cf034e0335032b0320034f0319061c061a0e9b0e9a061406120e950e94030d0b2b0b270b210b1f0b1d02f2031a02ee02e902e70b0102d902d702d50af102cc02c802c402c102bf06060603060102d302a802a60abd0ae80e2c0dfe02a30aae083a) (by decide +kernel) (by decide +kernel))
def z214 : Cubes := (q80xInput.drop 58)
theorem z214Ok : Cover pMidFive .post 454 z214 :=
  (q80xDone.slice (offset:=58) (m:=454) (by decide +kernel)).apply (z203Ok.routeTo (v:=(q80xLeft.drop 58)) (code:=0x03240322032108a4031d031c0e740e730e700e6f03140313089f089c089b089a089908980896089502fe0e6a0e630e620e610e600e5f0e5e0e5a0e590e58088708860e570e560e550e540e4e0e4d0884087f0e4c02fc02fb087e087b02f702f602f502f4087a02ec02eb02ea0e490e470e430e420e41087502dd02dc02db02da0e400e3f086d0e3a0e390e38086c0e300e2f0e2e0e2d0e2b0e2a0e290e280e230e220e200e1f0adf0e1d0e1c08660e1b02d002cf0863086202ca02c902c602c50ad40e160ace0acd0e1502bb02ba0859085408530852085102aa02a90e12084f084e0e0d084b0e0c0e0b084a0e020e010e000dfd0dfc0dfb0dfa0df90df80df10df00def0deb0dea0de90de80de70de60de108410840083f0de0083e0ddf083d083c0dd70dd60dd50833029c029b029a02930dd30dd20dd10dcb0dca0dc90dc8028502840283082b082a02790dc60828082708260273027208250dbf0821081f0dbe0dbd081e0dbc081d0dbb0db30db20db10db00dab0daa0da90da5081c0d9c0d9b08190d970d960d950d910d9008180d8f0d8e0d8d0d850812026b0269026302620d82080a0d800d7e02540807024e08060804024b0803080007ff02410a7807fe07fc0d760d750d6e0d6d07f807f707f607f50d640d630d5f0a6d0a6a023b07ea023902380d5a07e80d590a5f0d540d530d520a5c0d510d500d4f021e021d021c021807e007df02170212021107dd07dc07db07da07d707d607d5020907d10d4c0d4b07ce07cd07cc07cb0d420d4107ca0d400d3f0d3d0d3c0d3b0d3507c707c60a4d0a4c0a4b0a4a0a4902030202020101fc01fb01fa01e801e70d2a07b60a3e0d260d2507b30d240d2301e307b10d1d01da07b00d1c07ae07ad07ac01d201ca07aa07a907a807a707a601c007a30d1507a207a107a00d14079b079a01b90a33079207910d020d0101b401b101b001af019c019b019a0cff07830cfe0cfd0cfa0cf901910cf80780018a01890188018701820a2b077c077a0779017c07780cf40cf107730a290a28076f076e015801570cef07670ceb0cea0ce90ce80a2507630ce70150014f014e0760075f0ce1014d075e075d075b0145014407590140075807570753075201350a230cde074d074c01140cdc0cdb0cda0a20010b010a0cd60cd50743074207410cd401060105010400fc00f500f200f10737073607350ccd0ccc00d000cf0cc50cc400b400b300b20ca00c9e00670066071907130c9809ff0706002e002d002c000d) (by decide +kernel) (by decide +kernel)) (z203Ok.routeTo (v:=(q80xRight.drop 58)) (code:=0x0329032508a60e78032308a5061806170e720e710e6e0e6d0e6c030903080307030503040302030102ff0e6b0e690e680e670e660e650e640890088f088e088b0e5d0e5c0e5b088a08890e530e520e510e500e4f02fd088108800e4b02fa02f9087d087c0e4a02f308790878061008760e450e480e4402e202e102e002df02de0874087302d20e3e0e3d0e3c0e3b086b0e370e360e350e340e330e320e310e270e260e250e240e21086a08690e1e086802d108670e1a0e190865086402ce02cd060a0e18085f06070e17085c0e140e13085502b002af02ad02ac02ab0857085602b10e1102a40e100e0f0e0e0e0a0e090e080e070e060e050e040e0308490df70df60df50df40df30df20dee0ded0dec084608450844084308420de50de40de30de20dde0ddd0ddc0ddb083608350834083205fd05fe05fb0dcf0dce0dcd0dcc02870286082d02890288082e0829027802770276027502740dc70dc50824026d0dc40dc308220dc20dc10dc00dba0db90db80db70db60db50db40dae0da80da70da60da20d9f0d9e0d9d081b081a0d9a0d940d930d9208170d880d8c0813080f080e05f40d81080b05ef0d7b0d7a0d7d0d7c024d024c080508020243024208010d79023d07fd0d780d7407fa07f90d6f0d6c0d6b0d680d670d660d6507f20a690d5c07ed07ec0d5b05ee05ec05e90d5607e50d5505e70a620d580d570223022207e202210220021f07e1021602150d4e07de0214021307d907d8020b020a0d4d07d407d307d207d007cf02040d4a0d490d480d470d460d450d440d430d3e07c907c80d3a0d390d380a500a4f07bf07be07bd07bb07ba07b901f201f105e405e30d2705de05dc0d290d2807b50d220d210d200d1f0d1e0a3807af01d901d801d701cd07ab01cc01cb0d1b0d1a01c30d190d1807a501c201c10d17079f01bb01ba079e0d0d0d0c0d050d04078d078c078b078a01a501a401a305d905d80d0005da0a2e0cfc019307820cfb077f0cf7018f077e0186077d0183077b017e017d0cf60cf50cf3077707750cf20cf00771015f015e05d305d20cee076605cf05cd0ced0cec07650152015107620ce60ce507610ce40ce30ce2014c014b075c01430142075a014107560755013c0ce00cdf0750074f011a05c90cdd05c805c7074605c3074507440a1f0cd90cd80cd7010801070cd3010000fa00f700f605c20ccf0cce05bf05be0734073305ba05b9072b072a05b70ca10c9f071b071a0c9d07140c9905b1070707040703070206fb) (by decide +kernel) (by decide +kernel))
def z215 : Cubes := (q81xInput.drop 0)
theorem z215Ok : Cover pMidFive .post 242 z215 :=
  (q81xDone.slice (offset:=0) (m:=242) (by decide +kernel)).apply (z203Ok.routeTo (v:=(q81xLeft.drop 0)) (code:=0x05ae05ad05ac0f530f520f5105ab05aa09f109f009ef09ee05a505a409ec09eb05a305a205a1059f059e09e709e606d2059705960590058c058b058a0f460f4505890588058105800f4109e106c009e009df09de0578056a0569055e0538053505320f2d09c309c20c7c0c770c7505060c6e0c690f2604da09900c660c650f24098e0f210c600f1c04b70c57097e097d0f1804b1097a04ad04ac04980f14049404930f110f10048e048d048709690c380c3704840c350f0b04810f070f060f050c2c0c2b04790f030eff0efe0efd0ef90ef80ef7044e04470446094a0c220c210c1d09490c1b0ef1043c04390eee0eed0eea0ee9041f0418041309370c080ee30ede0edd0eda03e703e60ed60ed50ed403de03dd0ed203d903d803d703cd03cc03cb03c50ecc0ec90ec80bd90ec30ec20bd40ebe03a703a103a00ebb0eba039c039b039a0eb60eb50eb4039708fe08fd0eb10eb0039403930390038f038e08fb038603850384037a0eab0ea80ea7036d0367036608e608e50ea508e10ea308dd08dc0362036108da035b035a0358035703560ea00e9f0e990e980e970e92033c033b03390338033608c008bf08be0e900e8c0e8b0e8a08ba08b90e8908b60e830e820e8108b308b208b10e7d0e7c0e7b03310330032f08ab0e7a032c08a7032803270326) (by decide +kernel) (by decide +kernel)) (z203Ok.routeTo (v:=(q81xRight.drop 0)) (code:=0x06f806f706f606f406f306f206f006ef06ee06ed06ec06eb09ed0f5006e806e706e106e006df0f4f0f4e06da06d906d80f4b0f4a0595058f058e058d06d106d006cf06ce0583058206c906c806c706c606c506c40c8d056f056e09d509d10c8709ce069b069a06990693068b068909a909a60f290f280992067c067b067a0f2506760c67098f0f2004ba066f066e066d0f19097b0c520c4a0c49049c0f15049704960f130f120492096c096b0667066106600968065d09670c3c0f0a0f090f080c3609640c310f040f020f010f000efc0efb0efa0951094d094c0659065606550c25094b06510ef60c1c0c180ef00eef0eec0eeb0939041d09380650064b0ee60ee20ee10edb03ee03ed0ed90ed80ed703e503e40ed303dc03db091e03d3091d091c091b0ecf0ece0ecd06360ec70ec609180ebf03ad03a503a40ebd0ebc039f039e039d0eb90eb80eb70901090008ff0eb30eb2039903980392039108fc0eaf08f908f808f708f60eae0ea9062a0372036a036908ea08e90ea608e20ea408df08de036403630ea2036008db035908d908d80ea108d606270e9e0e9d0e9303430342034b034a034008cb08ca08c90e910e8f0e8e0e8d08bd08bc08bb0e880e870e860e8508b808b70e840e800e7f08b0033208af08ae08ad0e7e08aa0e79032e032d08a8) (by decide +kernel) (by decide +kernel))
def z216 : Cubes := (q89xInput.drop 308)
theorem z216Ok : Cover pMidFive .post 204 z216 :=
  (q89xDone.slice (offset:=308) (m:=204) (by decide +kernel)).apply (z203Ok.routeTo (v:=(q89xLeft.drop 308)) (code:=0x08820b080b040b030b0202f00aff0afe0afb0afa0af90af50af402e502e402e30af2086f086e0aef0aea0ae90ae70ae60ae30ae20ae00adc0adb0ada08610ad90ad60ad50acc085e0acb0aca0ac902bd085d0ac802b902b8085802b702b602b502b302b208500abe0aba0ab90ab8084c0ab508470ab20ab10aaf02970aa90aa80aa70aa60aa50aa40aa30a9d0a9c0a9b082f0a9a028c028b028a027e0a980a910a9008200a8d0a880a870a8602590d7f0a800a7f0a7e080902530252024f0a7a0a750a700a6f0a650a640a6307e707e6022707e30226022502240a580a4401fe01fd01f301ea0a3d0a3c0a3b01e601e501e201e101e001db01a801a701a6019f0192078101900161016007640131012a074801250124011d011c0109010300ff00f000eb00e305bb0a1d009f009e009d009c009b009a00990098009700930090008f00890076007500740073007200710070006f006e006d006c006900680058005700560053005200510050003d003c003b003a0039003800370036003500340033003200310030002f0022001e001a0015001200110010) (by decide +kernel) (by decide +kernel)) (z203Ok.routeTo (v:=(q89xRight.drop 308)) (code:=0x0b0b0b0a0b070b060b0502f80877060f060e0afd060d0e460afc0af80af70af60872087108700af30aee0aed0aec0aeb0ae50ae40ae10add0ade060c060b06090608060408600ad80ad70ad30ad20ad10ad00acf0ac70ac60ac5085b0ac40ac302bc085a02ae0abf0ac20ac10ac0084d0ab708480ab40ab30ab002a20aab0aaa0aac05ff05fc05fa05f90dd0083108300aa20aa10aa00a9f0a9e082c0a990a930a9208230a8f0a8b0a8a0a8902650a850a840a830a820a810a7d0a7c08080a7b0a790a730a740a6805ed05eb05ea05e80a610a6007e40a5e0a5d0a5b0a4707bc0a4607b801f60a400a3f05dd07b405db07b20a3a0a3901e407890788078701ab0a2d0a2c05d5076c076b05ce075407510a220a21074e074b074a05c40740073f073a0739073805bc0a1e0a1c0cb30a1b07270cb20a1a07260a190cb10a180092072405b60a1407230722072107200a130a110a100a0f0a0e0a0d0a0c0a0b07120c9a0a0a0a030a020a010a0009fd0c9609fc09fb09fa0c9509f909f80c9409f709f60c9309f509f409f3070107000c920c9109f206fc0016) (by decide +kernel) (by decide +kernel))
def z217 : Cubes := (q90xInput.drop 0)
theorem z217Ok : Cover pMidFive .post 474 z217 :=
  (q90xDone.slice (offset:=0) (m:=474) (by decide +kernel)).apply (z203Ok.routeTo (v:=(q90xLeft.drop 0)) (code:=0x05b005af05a805a705a60f4d09ea059d0f4c09e9059a0f490f480599059809e30f42058605850f3d0f3c09dc0577057609da057505740571056d056805650564056009d909d80f3a0f3909d60f380c8c0c8b0f370f36055d055c0f330559055505540553054b054a05490545054405430540053f09d3053c053b09d00c860f3209cf0f310c840537053605340f2e052f052e09cd09cc09cb09ca09c909c8052609c509c409be09bd09bc09bb09ba09b80f2c0c7b05210520051f051b051a051909b509b4051509b309b209b109b009af09ae09ad09ac09ab050909aa09a70c7609a409a30c740c730c7205050c6f0c6a05040c680503050204fe04fd04f904f804f7099f099e099d099c099b099a09990998099709950994099304db0c620c6104d504d404d0098d04c9098c098b098809870c5c0c5b09820c5a04b809800c59097f0c560c55097c0c540c530c480c4404b304b204b004af04ae04a704a604a5097909780977097409730972049a04990c430c4204950c410c400c3f04880c3e096a0c39096504830480047f047e047c047b047a0478047704720960095f095e095b095a09590c2a0c29095809570956095409530952044f094e0c270c2604480c240c2309470946044104400945043f043e0944094204310c1709410940093f0425093c093b0c140c130c1204190c0f0c0e04140c0d0c0a0c09093609350c070c0509330c020c01040f040b040a04090408040704050404040303fb03fa0930092f092e092b092a09290bf80bf7092509240bf60bf509200bf10bf00bef0bee0bed0be80be70be60be50be403ce0be10be003c6091a0bdf0bde09190bdc0bdb03c203bc03bb03ba03b903b803b303ae091203a609110910090f090a090909080bd00bcf09070bce090309020bca0bc90bc80bc70bc20bc10bc00bbf0bb90bb80bb70bb608fa03870bb30bb20383037b08f50bb10bb00baf0bab0baa08f40ba2037803770376037503740373036f036e08ef08ee08ed08ec0ba108eb0b9d0b9c0b9b0b9a0b990b940b930b920b910b8c0b8b0b8a0b890b850b840b830b8103500b7f08d408d30b7e0b7d0b7c0b770b760b7503490348034703460345033a033708ce08cd08cc03330b710b700b6f0b6e0b6d0b6c0b6b0b6a0b630b620b610b600b5f0b5e0b580b5708b508b40b5608ac0b510b500b4f0b4b0b4a0b490b4803170b470b460b4008a20b3f0b3e08a10b3d0b3c0b360b3503160b3403120311089e0310030f030e030b030a08970894089308920b290b280b250b240b230b220b150b140b130b120b110b100b0e0b0d08880b090883) (by decide +kernel) (by decide +kernel)) (z203Ok.routeTo (v:=(q90xRight.drop 0)) (code:=0x06fa06f905a906ea06e906e606de05a006dc06db09e806d706d606d406d30f4709e509e40f4309e206c206c10f3f09dd0f3e06ba06b9057309db0570056c056b056706b806b706b606b506b406af06ae06ad0f3b09d706aa06a906a806a70c8a0c8909d4055805570556054e054d054c0548054705460542054106a606a506a406a306a106a0069f069e0c880c8505330c8305310530052d052c052b052a0529069d069c0698069706920691069006960c8209bf09b90c810c800c7d09b70524051e051d051c051805170516051205110510050f050e050d050c050b068d068c068a068806850684068309a80c7809a509a209a10c710c70050109a00c6d0c6c0c6b04fc04fb04fa04f004ef04ee04e704e604e504e404e3099604de067506740c5f0c5e04d604d30f1f04cb04ca098a0989098609850984098304bb067206710670066c066b066a098106680c510c580c500c4f0c4d0c4c0c4b0c470c460c4504aa04a904a809760975049f049e049d09710970049b096f096e096d048c06660665065a0662096604820c340c3309610c2e0c2d09630c32047d04710470046f046e046d046c095d095c046504640463045c045b095504540950094f0c28044d0654065306520c2009480c1f0c1e0c1a0c19043d043b043a09430434043304320429093e093d093a0c160c15041e0c110c100417064f064e064d064c06440643064a064909340c060c040bfd0bfc0bfb040e0bfa040d09320bf9040c093104020401040003ff03fe03fd092d092c03ef0928092709260923092209210bf40bf30bf2091f0bec0beb0bea0be903d40be30be203ca0640063f063e06380637063d0bd80bd60bd503c109140bd103c003bf03be03bd091303ac03ab03aa03a903a8090e090d090c090b0906090509040bcd0bcc0bcb0bc60bc50bc40bc30bbe0bbd0bbc0bbb0bba038b0bb50bb4038a0382063506340631063006290bae0bad0bac0ba90ba80ba70ba60ba50ba403790ba30371037008f2036808f108f008e808e70ba00b9f0b9e0b980b970b960b950b900b8f0b8e0b8d0b880b870b860b820353062606250b8008d70624062308d50b7b08d20b790b78034d0b730b720344034c0341033f033e033d08c808c708c608c508c408c308c208c10b690b680b670b660b650b640b5d0b5c0b5b0b5a0b590b550b540b530b520b4c0b4e0b4d08a9031b0620061f061e061d061606150b450b440b430b420b410b3b0b3a0b390b380b370b330b320b31031508a003060303089d03000b300b2f0b2e0b2d0b2c08910b1b0b1a0b190b180b170b16088d088c0b0f08850b0c) (by decide +kernel) (by decide +kernel))
def z218 : Cubes := z204.append 125 z205
theorem z218Ok : Cover pMidFive .post 381 z218 :=
  z204Ok.append z205Ok
def z219 : Cubes := z206.append 256 z207
theorem z219Ok : Cover pMidFive .post 401 z219 :=
  z206Ok.append z207Ok
def z220 : Cubes := z208.append 27 z209
theorem z220Ok : Cover pMidFive .post 224 z220 :=
  z208Ok.append z209Ok
def z221 : Cubes := z210.append 1 z211
theorem z221Ok : Cover pMidFive .post 2 z221 :=
  z210Ok.append z211Ok
def z222 : Cubes := z212.append 345 z213
theorem z222Ok : Cover pMidFive .post 588 z222 :=
  z212Ok.append z213Ok
def z223 : Cubes := z214.append 454 z215
theorem z223Ok : Cover pMidFive .post 696 z223 :=
  z214Ok.append z215Ok
def z224 : Cubes := z216.append 204 z217
theorem z224Ok : Cover pMidFive .post 678 z224 :=
  z216Ok.append z217Ok
def z225 : Cubes := z218.append 381 z219
theorem z225Ok : Cover pMidFive .post 782 z225 :=
  z218Ok.append z219Ok
def z226 : Cubes := z220.append 224 z221
theorem z226Ok : Cover pMidFive .post 226 z226 :=
  z220Ok.append z221Ok
def z227 : Cubes := z222.append 588 z223
theorem z227Ok : Cover pMidFive .post 1284 z227 :=
  z222Ok.append z223Ok
def z228 : Cubes := z225.append 782 z226
theorem z228Ok : Cover pMidFive .post 1008 z228 :=
  z225Ok.append z226Ok
def z229 : Cubes := z227.append 1284 z224
theorem z229Ok : Cover pMidFive .post 1962 z229 :=
  z227Ok.append z224Ok
def z230 : Cubes := z228.append 1008 z229
theorem z230Ok : Cover pMidFive .post 2970 z230 :=
  z228Ok.append z229Ok
def z231 : Cubes := (q39xInput.drop 145)
theorem z231Ok : Cover pMidFive .post 111 z231 :=
  (q39xDone.slice (a:=145) (m:=111) (by decide +kernel)).cover
def z232 : Cubes := q40xInput
theorem z232Ok : Cover pMidFive .post 256 z232 :=
  q40xDone.cover
def z233 : Cubes := (q41xInput.drop 0)
theorem z233Ok : Cover pMidFive .post 34 z233 :=
  (q41xDone.slice (a:=0) (m:=34) (by decide +kernel)).cover
def z234 : Cubes := (q51xInput.drop 197)
theorem z234Ok : Cover pMidFive .post 59 z234 :=
  (q51xDone.slice (a:=197) (m:=59) (by decide +kernel)).cover
def z235 : Cubes := (q52xInput.drop 0)
theorem z235Ok : Cover pMidFive .post 192 z235 :=
  (q52xDone.slice (a:=0) (m:=192) (by decide +kernel)).cover
def z236 : Cubes := (q58xInput.drop 1)
theorem z236Ok : Cover pMidFive .post 1 z236 :=
  (q58xDone.slice (a:=1) (m:=1) (by decide +kernel)).cover
def z237 : Cubes := (q59xInput.drop 2)
theorem z237Ok : Cover pMidFive .post 3 z237 :=
  (q59xDone.slice (a:=2) (m:=3) (by decide +kernel)).cover
def z238 : Cubes := (q60xInput.drop 0)
theorem z238Ok : Cover pMidFive .post 13 z238 :=
  (q60xDone.slice (a:=0) (m:=13) (by decide +kernel)).cover
def z239 : Cubes := (q61xInput.drop 0)
theorem z239Ok : Cover pMidFive .post 2 z239 :=
  (q61xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z240 : Cubes := (q72xInput.drop 243)
theorem z240Ok : Cover pMidFive .post 269 z240 :=
  (q72xDone.slice (offset:=243) (m:=269) (by decide +kernel)).apply (z230Ok.routeTo (v:=(q72xLeft.drop 243)) (code:=0x06e706e206da094f06d70183018006d304e5032e06d106d0032a06ce06cc06cb06c9094406c806c604e1017906c204de06c104dc04db017706bb04d806b806b606b406b206ac06ab06a909430941017301710170016e016d016b016a01680166016406a206a0093e069d04b10162069b06990161015f04af015d04ae04ab093b01590157015501530151014f014d032406870685093a0681067e014b067b067801480145049501420140013d013b0936093301380132012f012c0129012601230120011d06660664011b0661065f065e065c011901170116065b0659011301110110010e010d010b010a01080107010501030100092d00fe00fb00f900f600f400f300f100f000ee00ed00eb00ea00e800e700e600e400e300e2065200e000de064e00dc00da00d800d600d400d200d000ce00cc00c900c700c500c3092c064d031700c1064a00bf00bd00ba00b800b500b200af00ac00a9092300a600a300a0009d0099009603ee03120311009300910090008e008d008c008a00890087008600840083008109180080007e09170647007d007b09150913007a0078007700750911007400720070006e006d041f006803100067006500630061005f005e005c005a0058090c00560054004f004d004b004a0048090800460905004309020040003e08ff003c0039002f0028002708fa0025002408f908f8002308f700210020001f00180016001400120010000b000900070006000400020000) (by decide +kernel) (by decide +kernel)) (z230Ok.routeTo (v:=(q72xRight.drop 243)) (code:=0x06e806e306db095006d801840181070d06d2032f0708094c0948070406cd070106ca04e206fd06c704fc017a06f704df06f404dd04f7017806ec04d904f406b706e106b306d906d606aa094e094201820172017f016f017e016c017d01690167016506a306a1093f069e04b20163069c069a04b001600698015e069304ac093c015a01580156015401520150014e03250688068606830682067f014c067c067901490146049601430492013e048c09370934048301330130012d012a012701240121011e06800665014a067a06600677065d0147011801440494065a01410112013f010f013c010c048e0109013a010601040101093500ff00fc00fa013400f5013100f2012e00ef012b00ec012800e90125012200e5011f011c065300e100df064f00dd00db00d900d700d500d300d100cf00cd00ca00c800c600c40319092b044f00c2064b00c000be00bb00b900b600b300b000ad00aa092400a700a400a1009e009a009703180316043b00bc009200b7008f00b400b1008b00ae008800ab008500a80082092200a5007f0921091600a2007c091f0914009f0079009c00760912009800730095006f0094006c00690644041d00660064006200600414005d005b0059090d0057005500500641004c04090049090900470906004409030041003f0900003d003a003000290405090703fe004509040901004208fe0022003b0038002e001700150013001103f0000a0008000d000500030001) (by decide +kernel) (by decide +kernel))
def z241 : Cubes := q73xInput
theorem z241Ok : Cover pMidFive .post 512 z241 :=
  q73xDone.apply (z230Ok.routeTo (v:=q73xLeft) (code:=0x028802840281027c039903950b2b0b270b250b240b1e06090b1c0b1b0b1902760274060806060b180b1602730271060506030270026e026d06010b0f0b0d026b026a0268060008b80266026505ff02620392039005fc0b0a0b0808b005f60b05025f05f4025b025905f20aff02570afd02550251024e0af708ab0af00aeb024c05ea024602430ae20ae0023d08a408a205e70add02330adb0230022d022a037f037c05e205de0ad50ad00ace05da0acd0aca022805d805d60ac90ac708900ac5022505d505d30ac40ac2088f088d0222022005d20ac10abf088c088a021e021d05cf08890abd0abb021b021905cc08870217021505ca0212037805c70ab30ab105c50aae0aac05c30aaa087c0aa7087a020a0aa60aa405bf08780aa10207020505be0877020205bd01ff03730a9d0a9608720a930a900a8e0a8c0a8905b205af0a860a8405ac086f0a80086d05a9086a0a7c0a7a08680a780a7501fd05a50a7201fa01f401f1036d05a00369036803670365059e0a6d0861085f0a690a68085a0a660a6405940a6305920a620a610a600a5f0a5d059008570a5c0a5a0a590a5708560a56085408520a550a530a520a50084e084c058f0848084708450a4b084401ec0a46084208410a4401eb01e901e801e6058a084001e401e301e105890a3e0a3b0a3a0a380a360a340a320584083a0a300a2e0a2c08380a2a0a290a2708350a250a2308330a210a1f08310a1e0a1c0580082e082c0a1b057f01dc0a1a01da01d80358082908280a120a0f0a0d0823082108200a07081e0a0409ff081a0817081409f60810080d09f109ef080509ec07ff01d501d301cf01cc03530351057109e8056e09e5056d09e207fa07f909df09de09dd07f707f509dc09da09d909d7056a09d507f407f207f109d407ef09d309d207ed07ec09d009cf09ce09cd09cb0567056507eb07e909c809c709c507e807e607e309c207e207e007df07dd07dc07da09bf07d907d807d409bc07d009bb01c907ce07cc01c701c401c101c001be01bc034a07cb09b707c909b307c709b007c507c3055e055c07c009ae07bf09ac07bd09a807bb07b507b307b107af07ac07aa07a607a401b901b509a1055505540553079f099c099a0997079b09940991098f0798098d05510792098c0988078d078707840781077e07780772076f076b01b001ad01aa0341033d0768097c0540097a0764097809770976097509730761075f053f0972053d075e075c0971075a0756075505380751074e074c074b0749074707430741073f073d073907370735073301a601a401a1019e019c019b0199051d033c0338072e09670965072b0962072907270519072607240517095f095e0720071c071a0716070f019601930191018f050009590331070909560705070204fd06fe06fb04fa06f806f504f806ed) (by decide +kernel) (by decide +kernel)) (z230Ok.routeTo (v:=q73xRight) (code:=0x028902850282027d039a03960b420b400b260b3d0b1f02920b1d0b370b1a028f0275061106070b340b17028a0272028706040286026f028306020b2c0b0e026c02800269060f0b0c0267027b026402630393039108b40b0b0b0905f905f70b06026005f5025c025a05f30b0002580afe02560252024f0af80af20af10aec024d05eb024702440ae30ae1023e0adf0ade05e8089f023405e50231022e022b0380037d0af60af3024b0ad10acf05e905d90acb0245024205d708a60ac808a50ac6023f023c05d408a30ac308a1088e023a0221023708a00ac00adc088b021f0235021c0abe089e0abc0232021a05cd0888022c021605cb021305c905c80ab40ab205c60aaf0aad05c40aab087d0aa8087b020b08790aa502090aa30aa20208020602040aa002030201020003770a9e0a970a950a940a910a8f05b40a8a05b305b00a87087105ad08700a81086e05aa086b0a7d0a7b05a708660a7601fe01fc086301fb01f501f205bb0a9c036a059f05b8036608740a6e087308600a8d0a8b0a670a880a6505b1059305ae05910a8508590a830a5e05ab08580a820a5b0a7f0a58086c085505a808530a7e0a540a790a510867084d05a6084905a4084608640a4a01f905a3084308620a4501f601ea01f301f005a10a4201e501ed01e20a410a3f0a3c083e0a390a370a350a33083c083b0a310a2f0a2d08390a2b08370a2808360a260a2408340a220a20083208300a1d0581082f082d082b01de01dd057e01db01d90359082a083d08260a100a0e082408220a090a08081f0a05081c081b0818081509f70811080e09f20808080609ed080001d601d401d001cd0357057c05720a1409e60a1109e409e307fb082509e00a0c07f80a0b07f60a0a09db057709d80a0609d6081d07f30a0307f00a0007ee09fe09d10819056909fb056809f809cc08160566081307ea09c909f309c6080f07e707e409c3080907e1080707de09ee07db09c0080209be07fe09bd07fc07cf01d209ea07cd01ce01cb01c201ca01bf01bd034b055f07ca09b407c809b209b107c607c407c2055d07c109af09ad055b07be09a907bc07b607b407b207b007ad09a307a707a501ba01b609a209a0099f099e07a0099d079d0998079c099509920552079907960794079307900989078e078807850782077f077907730770076c01b101ae01ab0347034509800996097b079a0765097909900762098e0974079707600795053e05500791075d054f075b078f078c053907860783074d0780074a077d077707420771073e076e0738076a076901af01ac01a9019f019d01a8019a0730051c0339072f09680966072c0963072a0728051a09600725072305160515095d071d071b071707100197019401920190070e095a0332070a09570706070304fe06ff06fc04fb06f906f606f306ee) (by decide +kernel) (by decide +kernel))
def z242 : Cubes := (q74xInput.drop 0)
theorem z242Ok : Cover pMidFive .post 61 z242 :=
  (q74xDone.slice (offset:=0) (m:=61) (by decide +kernel)).apply (z230Ok.routeTo (v:=(q74xLeft.drop 0)) (code:=0x03ec03ea03e803e603e4030a03e00306030302fe02fa02f608ea02ec03d203d002e108da063508d902d808d20b8903c50b8702ce02c903c008cb0b8503bd0b820b7e02c408c702c003b903b602b70b6a0b68062002b3061f0b670b6502aa02a60b590b530b51029e029c029a029806140b3e0b3b0b3a0290028b) (by decide +kernel) (by decide +kernel)) (z230Ok.routeTo (v:=(q74xRight.drop 0)) (code:=0x03ed03eb03e903e703e5030b03e1030703040305030202f708eb02ed063903d103d308db0638063402e208d30b8a03c60b8802cf02ca062f08cc0b8603be0b83062a02cd08c802c103ba03bc02c60b7d0b6902b402c202b20b7c0b6602ab02a70b5a061b0b52029f029d029b02990b410b3f0b3c02960291028c) (by decide +kernel) (by decide +kernel))
def z243 : Cubes := (q81xInput.drop 242)
theorem z243Ok : Cover pMidFive .post 270 z243 :=
  (q81xDone.slice (offset:=242) (m:=270) (by decide +kernel)).apply (z230Ok.routeTo (v:=(q81xLeft.drop 242)) (code:=0x0b110b10025e025d0b020b0102540253025005ef0afb0afa0af905ed0af40aea024a024902480ae60ae50ae4023b0236022f022905e3037e0ada0ad905e1089805db0896089508940acc02270226021802140ab90ab80ab70ab0021102100a9f05bc0a9b0a9a0a990a9805b70a920a770a7101f801f701ef01ee0a6f085d085c05970596084b084a0a4f0a490a480a4701e701e001df0a4005870a3d05850582057d0a190a180a170a160a1508270a13057909fd09fc09f509f4080c09eb01d709e909e7056c056b09e107e509c101c8056101c501c3034e09b909b609b507ba07b909a709a6055801bb09990993078b078a07890986098509840547054301b401b301b209810766097d05410763053b053a07540970075307480537096d05350533052f052e052b05280522052101a501a301a20518019805130511050f050c050a050505010195095b018e018d018c04f204ef04ee04e9018a0189018804e4094b06cf094a04e3017c04e004d004cf04c904c804c504c404bf04b904b804b504aa04a704a604a204a0049d0499068404970320067d048f048b0938048704860667047e0663047c0930047904780476092e046400f7031a0461045e045d045a04590456044d044a0449044604450443092709260925009b043f043e091e043a04390434043304320431042c042b042a042904260425091a09190648041c041a041904170642090e04130412040e0051040c040a04080406040003f6) (by decide +kernel) (by decide +kernel)) (z230Ok.routeTo (v:=(q81xRight.drop 242)) (code:=0x0b140b1305f80b070b040b0305f105f00afc08af038d038c038b0387038605ec0aef0aee0aed0ae90ae80ae70240023805e605e403850384038303820381037b0ad605dd0ad80ad70ad20ad40ad305ce0aba037a037903760ab50ab6088003750374037203710370036f05ba05b608690a740a73086505a20a70036e0a6c0a6b059a059908510850084f0a4e0a4d0a4c058d058c058b03630362036005860583035f035b035a035e035d035c03560355057b0a020a0109fa09f9081209f00576035403520570056f035009ca09c40563056209ba0560034f034c0349034809ab09aa07b807b70559055a0346099b054e098b098a054d054c09870548054505440982054203440340033f033e097f01a7053c075907580757096f096e07520536053405320531052d052c05270526052405200969051b0961051405120510050e050d050805040502033509550954095304f304f104f004eb04e804e7094d0330032d032c032b09490946094504d304d204ce04cd04cb04ca04c304bc04bb094004ad04a904a804a504a3049f032603230322032104980490048d093904890488031f031e031d047d0931047b047a0477092f04680467046304620460045f045c045b0458044e044c044b044804470444092a092909280440092003ef0313043d043c04380437043604350430042f042e042d04280427091d091c091b041e041b064304180910090f04160415040f040d030f040b06400407040103f7) (by decide +kernel) (by decide +kernel))
def z244 : Cubes := (q82xInput.drop 0)
theorem z244Ok : Cover pMidFive .post 97 z244 :=
  (q82xDone.slice (offset:=0) (m:=97) (by decide +kernel)).apply (z230Ok.routeTo (v:=(q82xLeft.drop 0)) (code:=0x030c02ff02f2063a0b9302ea02e902e502e402e30b8e0b8d02de02dd02dc02d502d4063302d202cc02cb08ca02c808c90b8102c70b800b7f062806270b7902b902b80b730b720b710b700b6f06220b6e0b6d0b6c06210b6b02b602ad02ac0b610b600b5f02a902a8061d0b5c0b5b0b580b570b560b5502a402a102a00b4e0b4d061a0b4a0b490b4806180b470b4606160b450b440b4302970295028e028d0b360b350b300b2f0b2e027f027e039b060d060c08bd0b230b2208ba08b9027802770b12) (by decide +kernel) (by decide +kernel)) (z230Ok.routeTo (v:=(q82xRight.drop 0)) (code:=0x030d030102f403d70b9402eb0b9202e802e702e60b910b900b8f0b8c0b8b02d702d603ca06320631063003c4062b03bf0b84062e062d062c06290b7b0b7a02bd02bc0b780b7706240b760b750b74062503b803b703b503b408c602b102b00b640b630b62061e0b5e0b5d03b003af03b203b103ae03ad0b5402a302a20b500b4f0b4c0b4b03a903a803a703ac03ab03aa03a303a203a106170613029402930b390b380b330b320b3106100b2d039f03a0039c039d0b2a0b2903980b280b210b200b15) (by decide +kernel) (by decide +kernel))
def z245 : Cubes := (q90xInput.drop 474)
theorem z245Ok : Cover pMidFive .post 38 z245 :=
  (q90xDone.slice (offset:=474) (m:=38) (by decide +kernel)).apply (z230Ok.routeTo (v:=(q90xLeft.drop 474)) (code:=0x0452045100cb064904410314042304200071006b006a041000530052004e0037003600350034003300320031002c002b002a002603fc03fa03f8001e001d001c001b001a0019000f000e000c) (by decide +kernel) (by decide +kernel)) (z230Ok.routeTo (v:=(q90xRight.drop 474)) (code:=0x045504530450064c04420315042404220421064606450411090b090a030e08fd08fc08fb0404063f063e063d04030402002d03ff03fd03fb03f908f608f508f403f503f4063c03f303f203f1) (by decide +kernel) (by decide +kernel))
def z246 : Cubes := (q91xInput.drop 0)
theorem z246Ok : Cover pMidFive .post 238 z246 :=
  (q91xDone.slice (offset:=0) (m:=238) (by decide +kernel)).apply (z230Ok.routeTo (v:=(q91xLeft.drop 0)) (code:=0x0b990b9808f308f208f1030808f008ef08ee030002fd0b9702f902f80b960b9508e708e602f302ef02ee08e308e208e108e008df08de08dd08dc063602e002df08d808d708d608d508d402d308d108d008cf08ce08cd02c302be02ba062602b502ae061c02a508c308c208c108c006150612060e060b08bb027a027905fe05fb08b308b208b1026105ee08ae08ad08ac0af508a808a70239089a089905dc08930892089105d105d0088308820881087e05c20aa905c105c0087505b5059c0a6a059b085b05950a430588083f057808040803057501d1057307d307d207d101c609b807ab09a407a307a201b801b7079e09830775077405490546076d0767097e074607450740096c096b07360529052507320731051e01a00964072d071f071e071507140712071105060503095c070c095804ff0707018b06f204f604f506eb06ea06e906e006df06de095104ed04ea018701860185017b06c006bf06be06ba06b904d604d406b104cc04c604c006ae06ad04be04bd04b704b401760175017406a506a4069f093d069506940690068f068c068b04a1049c049a015c015b067306720493066f066e066d066a0669013901370482047f01360135011a011501140657047304720102046f046c046b00fd046900f80465065106500454) (by decide +kernel) (by decide +kernel)) (z230Ok.routeTo (v:=(q91xRight.drop 0)) (code:=0x03e303e203df03de03dd030903dc03db03da063b08ed08ec02fc02fb03d903d808e908e802f502f102f003d603d503d408e508e403cf03ce03cd03cc03cb063702db02da02d903c903c803c702d102d003c303c203c102c502bf02bb03bb062302af03b308c508c403a603a503a4061908bf039e039708be08bc060a039408b705fd08b608b505fa038f038a03890388038e08aa08a9024105e0089d05df089c089b089702240223088508840886087f020f020e020d020c087605b9036c036b059d085e0598058e03640361057a080b080a0801057407fd07d707d607d50564034d09a507ae07a907a80557055607a1077c077b077a0776054b054a034303420750074f0744073c073b073a0530052a0734096a0523051f033b033a0722072107190718050b0713050905070337033603340333070b070006fa04f9095206f106f006ef06e606e506e406dd06dc04ec04e606d506d4094706c506c406c306bd06bc04da04d706b504d504d104c706b006af04c204c104ba04b606a806a706a60329032804b303270697069606920691068e068d04a4049e049b068a0689067606750674049106710670066c066b048a04850484048006680481031c066209320658065606550475047404710470046e046d046a04660654031b0457) (by decide +kernel) (by decide +kernel))
def z247 : Cubes := z231.append 111 z232
theorem z247Ok : Cover pMidFive .post 367 z247 :=
  z231Ok.append z232Ok
def z248 : Cubes := z233.append 34 z234
theorem z248Ok : Cover pMidFive .post 93 z248 :=
  z233Ok.append z234Ok
def z249 : Cubes := z235.append 192 z236
theorem z249Ok : Cover pMidFive .post 193 z249 :=
  z235Ok.append z236Ok
def z250 : Cubes := z237.append 3 z238
theorem z250Ok : Cover pMidFive .post 16 z250 :=
  z237Ok.append z238Ok
def z251 : Cubes := z239.append 2 z240
theorem z251Ok : Cover pMidFive .post 271 z251 :=
  z239Ok.append z240Ok
def z252 : Cubes := z241.append 512 z242
theorem z252Ok : Cover pMidFive .post 573 z252 :=
  z241Ok.append z242Ok
def z253 : Cubes := z243.append 270 z244
theorem z253Ok : Cover pMidFive .post 367 z253 :=
  z243Ok.append z244Ok
def z254 : Cubes := z245.append 38 z246
theorem z254Ok : Cover pMidFive .post 276 z254 :=
  z245Ok.append z246Ok
def z255 : Cubes := z247.append 367 z248
theorem z255Ok : Cover pMidFive .post 460 z255 :=
  z247Ok.append z248Ok
def z256 : Cubes := z249.append 193 z250
theorem z256Ok : Cover pMidFive .post 209 z256 :=
  z249Ok.append z250Ok
def z257 : Cubes := z251.append 271 z252
theorem z257Ok : Cover pMidFive .post 844 z257 :=
  z251Ok.append z252Ok
def z258 : Cubes := z253.append 367 z254
theorem z258Ok : Cover pMidFive .post 643 z258 :=
  z253Ok.append z254Ok
def z259 : Cubes := z255.append 460 z256
theorem z259Ok : Cover pMidFive .post 669 z259 :=
  z255Ok.append z256Ok
def z260 : Cubes := z257.append 844 z258
theorem z260Ok : Cover pMidFive .post 1487 z260 :=
  z257Ok.append z258Ok
def z261 : Cubes := z259.append 669 z260
theorem z261Ok : Cover pMidFive .post 2156 z261 :=
  z259Ok.append z260Ok
def z262 : Cubes := (q41xInput.drop 34)
theorem z262Ok : Cover pMidFive .post 215 z262 :=
  (q41xDone.slice (a:=34) (m:=215) (by decide +kernel)).cover
def z263 : Cubes := (q52xInput.drop 192)
theorem z263Ok : Cover pMidFive .post 64 z263 :=
  (q52xDone.slice (a:=192) (m:=64) (by decide +kernel)).cover
def z264 : Cubes := (q53xInput.drop 0)
theorem z264Ok : Cover pMidFive .post 250 z264 :=
  (q53xDone.slice (a:=0) (m:=250) (by decide +kernel)).cover
def z265 : Cubes := (q58xInput.drop 2)
theorem z265Ok : Cover pMidFive .post 2 z265 :=
  (q58xDone.slice (a:=2) (m:=2) (by decide +kernel)).cover
def z266 : Cubes := (q59xInput.drop 5)
theorem z266Ok : Cover pMidFive .post 5 z266 :=
  (q59xDone.slice (a:=5) (m:=5) (by decide +kernel)).cover
def z267 : Cubes := (q60xInput.drop 13)
theorem z267Ok : Cover pMidFive .post 10 z267 :=
  (q60xDone.slice (a:=13) (m:=10) (by decide +kernel)).cover
def z268 : Cubes := (q61xInput.drop 2)
theorem z268Ok : Cover pMidFive .post 10 z268 :=
  (q61xDone.slice (a:=2) (m:=10) (by decide +kernel)).cover
def z269 : Cubes := (q74xInput.drop 61)
theorem z269Ok : Cover pMidFive .post 359 z269 :=
  (q74xDone.slice (offset:=61) (m:=359) (by decide +kernel)).apply (z261Ok.routeTo (v:=(q74xLeft.drop 61)) (code:=0x028a02870284018f028205e8027e018b027a0278018701840272026f086a0180026c0868017c02650264026208650863025a085e01770175025802530755085701710251024a08550751016e016c074f02480243024202400851084f07490163084b0849015f015d015b023d023a0847023808440156074302360232084208400152073a0738014e022d022b0229083d07330731072c0149083b0729072807260148014607250723013e0221021d071d0838071a071807160137013502170836070e070907070705013007020213070102100832070006ff083006fc06f806f706f5012601230121011c020c0209082906f306f106ef06ed0207020306eb082106e506e20112010f01fe01fc06dc06db01fa06d806d706d406d3081b081a06d206d0081806cf010c06ce010601f606cc0816081406c8081208100102010001ed01ec06c606c506bc06ba00fa01e801e606b901e3080c06b8080a080800f800f606ac00f101de00ed01da06a406a206a00803080001d501d206960695069207ff07fd068d00e600e200e100df01cf068807f907f707f500dd00da01cc01c807f2067600d600d301c201c007ec06730671066e07ea07e907e807e607e2065d00c900c700c400c300c100bf00bd00bb01bf029c01be029d01bc01b907de065b07dc07da07d8029a01b107d2065007ce07cb07c807c5064907c200ab00a900a800a600a2064606440643064107c007bf07bd07bc07ba07b807b3063707ae07ac037b009c009a0096008e008c01ad01ab07aa07a607a407a2079d079b07980795078f0295029401a10626019f019e0624019d078c0622078b061e078907880784061c00720070019c077f006b0063060d02fc02fb060a005e005c028f06080059005605fb05f90773004d019405f30770028d01920042076d0769003d003c003b003a0038003500320760075e075b00260024001f001d00150191001300120011029f000c000b000a0008000600050000) (by decide +kernel) (by decide +kernel)) (z261Ok.routeTo (v:=(q74xRight.drop 61)) (code:=0x028b02880285019002830281027f018c027d0279018a018502730270086b0181026d0869017d026b0269026308670864025b085f017b0176025902540859085801720252024b08560752016f016d0750025005d90249024108540850074a016b074e084a01600168015c023e023b0848023908450157074402370233084305c70153073b083e014f02350231022a0841073f0732072d014a083f072a073907270150014707370724013f0222021e071e071c071b071907170138013602180837070f070a07080706013107030216071305a708350710070d06fd083306f9070406f6012f012c01220129020d0583082a06f406f206f006ee0208020406ec082206e606e301130110020001fd06ea0824055b06d9081e06d506e7081c06e406e106d1081906de011106dd010701f706cd081706ca06c9081308110103010101ee051606c7080f06bd06bb00fb01eb01e706c404f3080d06c006b706ae00fc00f706ad00f201df00ee01db06a506a304980804080101d601d306a1069f0476080207fe07fc00e900e300e700e001d0068907fa07f807f600de00db01cd01c907f3067700d700d401c301c107ed06810672066f07eb07f107ee07e707e3065e00d200d100c500d000c200c000be00bc01c700ba01c6029e01bd01ba07df065c07dd07db07d9029b01b207d3065107cf07cc07c907c6064a07c300b500b300b200b001b707d10645064f064207d007cd07be07ca07bb07c707b4064807c107ad00a0009d009b0097008f008d01ae01ac07ab07a707a507a3079e079c079907960790029700860630062f062501a3062c078e078d079a07970629078a07940793061d02920071061b0780006c0291060e030f006e060b0290005d019a077a02f40057060c05fa0774005b019505f40771019300440043076e076a0046004507650040003900360033076c075f0768002700250020001e0016001402a702a602a202a402a3001a001800090010000f0007) (by decide +kernel) (by decide +kernel))
def z270 : Cubes := (q82xInput.drop 97)
theorem z270Ok : Cover pMidFive .post 327 z270 :=
  (q82xDone.slice (offset:=97) (m:=327) (by decide +kernel)).apply (z261Ok.routeTo (v:=(q82xLeft.drop 97)) (code:=0x028601860174017301700169016701660165015e05d0015a015505c90154015107360735073405be05bc05bb014b01440143014101400722072105b805b6013c013b013905b405b201330715071405b005af013205ac05aa012d012b012a05a6083105a206fa082e05a10128059a059905980597059605950590058f01240589058801200587011e0584011d011a05820581082c082b0828057d057c0579057705750574011801170116011508260825082306e8056e056d056a056805660564056301140560055f055d055c06da081f06d6055605530552054f054e054a05490546054505410540053905380535010d010b0531010a01090105010401f201f1052f052d052a0528052605250521051f051a05190517080e05120511050f050c050a0507050200ff00fe04f804f504f404f006b606b504ed04ec04e704e604e304e204dd04dc04d504d404ca04c904c604c204c100f900f500f400f3080604bb04ba04b704b504b404b204af04ad00f00805049504940492048f048e00ea00e8047e047d047c047a06930473047204710470046d046c0467046604630462043d00e500e4043a07fb0437043504320430041d041a0418041504130411040d07ef00d900d800d503f603f503f203f103eb07e403d907e000ce00cd00cc00c803cc07d603bd00b800b707d507d403b803b607c400ae00ad00aa03a2039a039007b707b50386038507af0380037f037e037d009f009e07a907a803760371036c079f03690368008b035f035a03530791034f034e00850340078607850781032d0327032603250324007f007e031c077d077b030e07790062060902f602e502e402e202dd02dc077602db02d802d702ca02c902c702c402bf02bb02ba02b80766076402b1076302ae076102ab07590002) (by decide +kernel) (by decide +kernel)) (z261Ok.routeTo (v:=(q82xRight.drop 97)) (code:=0x02890188085d085c05db016a084c05d8084d05d405d2084605ce05cb05ca05c5022802270226083c05c105c005bf014505ba014205b90220021f083a05b70839013d013a05b505b30134021a0219083405b105ae05ad05ab012e05a905a80212021105a5020f05a405a3082f05a0059f059e059d059c059b059405930592058e058d058b058a05860585011f011b020e082d020b020a0580057f057e057b057a05780576011905730572057102060205082702020570056f056c056b056905670565082005620561055e01fb01ff055a0559081d055705580555055405510550054d054c05480547053f053e053a053d05360534053305320108053001f901f801f5052e052c052b0529052705240522051e051b05180515051406c105130510050e050b050604fb04fa01ea01e501e404f704f204f1080b04ef04ee080904eb04ea04e504e404db04da04cd04cc04cb04c804c704c404c304bf04be080704bd04bc06a804b904b804b604b304b1049e04990497069e0496049304910480047f01d901d701d801d4047b047904780694047704750474046f046e046b046a068f043e043f01d101ce043904380436043401cb041e041c041904170414041007f004030402040103fd03fc03f803f703f007e503da07e100cf03d703d500cb03ce07d703be03bb00b901b401b301b603b903a803a503a600ac01af039f039607b907b607b207b107b0038203810384038300a1037c01aa01a90378037507a107a0036a036b03670361035e0354079203500351034d0347033107870783078203290328032b032a03230080019b077e077c031002ff02fa028c028e02e8077702e602df02de02e102e002da02d902cb077202c8076f02c102bc02bd02b9076702b602b402b302b0076202ac075a0004) (by decide +kernel) (by decide +kernel))
def z271 : Cubes := (q91xInput.drop 238)
theorem z271Ok : Cover pMidFive .post 274 z271 :=
  (q91xDone.slice (offset:=238) (m:=274) (by decide +kernel)).apply (z261Ok.routeTo (v:=(q91xLeft.drop 238)) (code:=0x04870486048406980483048200eb04610460045d045c04590458045604550451044e044d0690044a0449044804470446044204410440068c043b068a042f042d042b042a0427068506840425042404220683042000dc041b06800412040e040a067c067b067a04080407040504040675040003ff067003f903f403f303ed03ec03e703e6066a0669066803e303e203e1066603de03dd03dc06630661066003d803d400c603d203d103cf03cd03ca03c603c503c303c2065903c0065703bf065403bc00b400af065203b703b403b003af03ad03ac03aa064d03a9064b00a400a3064703a103a0039c039b039503940391038f038e038b038a063e063d0389063a063906380093009200910090037903730370036f036d063506330631008a00890088008701a603640362062e062d035c035903580356035506280352008400830082008101a003440343033f033e033d033c062103390338061f033503340332032f032c007c007b007900780076007500740073031b031a0619006f0617031706150315031303110069006700650064030b030903080613030606110304060f0302030002fd0060005f0778005a0605060400580601060002f1005505fd05fc02ee02ed02ea02e902e3005400520051004f004e004c019802d2019605f7004b05f5004a02ce05f102cc00490048004705ee02c305eb004102be003f003e02b50037003400310030002f002e002b002a0029002800220021001c001b0017000e000d0001) (by decide +kernel) (by decide +kernel)) (z261Ok.routeTo (v:=(q91xRight.drop 238)) (code:=0x048a0489048806990485069704810469046804650464045b045a045f045e045704540453069104520450044f044c044b044504440443068e043c068b04330431042c042e04290687068604280426042304210682041f01ca07f40416040f040c067f067e067d040b040904060679067801c501c4067403fe03fb03fa03ef03ee03ea03e9066d066c066b03e803e503e4066703e003df0665066403db0662065f03d600ca01bb01b803d303d003cb03c903c803c703c4065a03c1065806560655065300b600b101b503ba03b503b303b203b103ae03ab064e064c03a700a700a501b003a403a3039e039d03990398039703930392038d038c0640063f063c063b038803870099009800950094037a037703740372036e063606340632036603650299029801a801a7036301a501a40360035d035b0357062b062a0627034c034b034a029601a20349034803460345034203410623033b033a06200337033603330330032e032203210320007d031f007a02930077031e031d061a0319061803180616031603140312006d006a00680066030d030c030a061403070612030506100303030102fe02f9006102f802f70607060602f50603060202f302f205ff05fe02f002ef02ec02eb02e7077502d602d5005302d40050019902d3019705f802d105f602d002cf05f202cd05f005ef02c602c505ed05ec02c202c0076b02b705ea02b202af02ad05e9075d075c02aa02a9002d002c002302a8075802a5001902a102a00003) (by decide +kernel) (by decide +kernel))
def z272 : Cubes := (q92xInput.drop 0)
theorem z272Ok : Cover pMidFive .post 118 z272 :=
  (q92xDone.slice (offset:=0) (m:=118) (by decide +kernel)).apply (z261Ok.routeTo (v:=(q92xLeft.drop 0)) (code:=0x018e05e7018d05e605e50189075705e4018205e305e20866017f05e105e00862017a075605df0861086005de05dd05dc085b085a075408530852075305da074d074c084e05d605d501640748074707460745015805cf05cd07410740073e073d073c05c605c40730072f072e014d05bd014c0720071f07120711070b06fb0591058c06e906df0542053c053b0537081506cb0520051c06c306c205080504050104ff04fd04fc06be00fd04f604df04de04d704d604d304d204cf04ce06b106b006af04c006ab06aa06a904ac04aa04a904a704a404a204a0049f049d049b00ec06a6049a048d048b069b069a) (by decide +kernel) (by decide +kernel)) (z261Ok.routeTo (v:=(q92xRight.drop 0)) (code:=0x0280027c027b02770276027502740271026e0183026a026802660267017e0261025d025c0260025f025e01790178025702560255024f024e024d024c0247024602450244074b05d7023f01620161023c05d305d10159023405cc07420230022f022e05c8022c02250224022305c3072b05c2021c021b02150214070c06fe01270125020106e0054b05440543010e01f401f30523051d01f001ef050d05090505050304fe050006bf04f901e904e904e804e104e004d904d804d104d006b406b306b204c501e201e101e004b004ae06a704ab04a804a604a504a304a1049c00ef01dd01dc0490048c069d069c) (by decide +kernel) (by decide +kernel))
def z273 : Cubes := z262.append 215 z263
theorem z273Ok : Cover pMidFive .post 279 z273 :=
  z262Ok.append z263Ok
def z274 : Cubes := z264.append 250 z265
theorem z274Ok : Cover pMidFive .post 252 z274 :=
  z264Ok.append z265Ok
def z275 : Cubes := z266.append 5 z267
theorem z275Ok : Cover pMidFive .post 15 z275 :=
  z266Ok.append z267Ok
def z276 : Cubes := z268.append 10 z269
theorem z276Ok : Cover pMidFive .post 369 z276 :=
  z268Ok.append z269Ok
def z277 : Cubes := z270.append 327 z271
theorem z277Ok : Cover pMidFive .post 601 z277 :=
  z270Ok.append z271Ok
def z278 : Cubes := z273.append 279 z274
theorem z278Ok : Cover pMidFive .post 531 z278 :=
  z273Ok.append z274Ok
def z279 : Cubes := z275.append 15 z276
theorem z279Ok : Cover pMidFive .post 384 z279 :=
  z275Ok.append z276Ok
def z280 : Cubes := z277.append 601 z272
theorem z280Ok : Cover pMidFive .post 719 z280 :=
  z277Ok.append z272Ok
def z281 : Cubes := z278.append 531 z279
theorem z281Ok : Cover pMidFive .post 915 z281 :=
  z278Ok.append z279Ok
def z282 : Cubes := z281.append 915 z280
theorem z282Ok : Cover pMidFive .post 1634 z282 :=
  z281Ok.append z280Ok
def z283 : Cubes := (q41xInput.drop 249)
theorem z283Ok : Cover pMidFive .post 7 z283 :=
  (q41xDone.slice (a:=249) (m:=7) (by decide +kernel)).cover
def z284 : Cubes := (q42xInput.drop 0)
theorem z284Ok : Cover pMidFive .post 70 z284 :=
  (q42xDone.slice (a:=0) (m:=70) (by decide +kernel)).cover
def z285 : Cubes := (q53xInput.drop 250)
theorem z285Ok : Cover pMidFive .post 6 z285 :=
  (q53xDone.slice (a:=250) (m:=6) (by decide +kernel)).cover
def z286 : Cubes := (q54xInput.drop 0)
theorem z286Ok : Cover pMidFive .post 215 z286 :=
  (q54xDone.slice (a:=0) (m:=215) (by decide +kernel)).cover
def z287 : Cubes := (q58xInput.drop 4)
theorem z287Ok : Cover pMidFive .post 5 z287 :=
  (q58xDone.slice (a:=4) (m:=5) (by decide +kernel)).cover
def z288 : Cubes := (q59xInput.drop 10)
theorem z288Ok : Cover pMidFive .post 9 z288 :=
  (q59xDone.slice (a:=10) (m:=9) (by decide +kernel)).cover
def z289 : Cubes := (q60xInput.drop 23)
theorem z289Ok : Cover pMidFive .post 5 z289 :=
  (q60xDone.slice (a:=23) (m:=5) (by decide +kernel)).cover
def z290 : Cubes := (q61xInput.drop 12)
theorem z290Ok : Cover pMidFive .post 8 z290 :=
  (q61xDone.slice (a:=12) (m:=8) (by decide +kernel)).cover
def z291 : Cubes := (q74xInput.drop 420)
theorem z291Ok : Cover pMidFive .post 92 z291 :=
  (q74xDone.slice (offset:=420) (m:=92) (by decide +kernel)).apply (z282Ok.routeTo (v:=(q74xLeft.drop 420)) (code:=0x027505500274054f03c4054e03c3027303c203c103c0054b054a021e02170542053f053d053c026303b903b703b505340532021c0216021500de03b0025903af02580257021a0219050c0251050803ab03aa03a803a603a4050205010038003600340033024a0249039f039e039d039c002c002b00db021300da00d9002803980240039604e904e200260025001f001e0234001d022f001c001b001900d800d70016001400130011000e000c000a00080006000200010000) (by decide +kernel) (by decide +kernel)) (z282Ok.routeTo (v:=(q74xRight.drop 420)) (code:=0x027905600278055f03cb055e03ca027703c903c803c7055b055a021f00e702690268053e026503bc03ba03b803b605350533021d00e300df003a03b203b1025e05250524025d021b050d0252050903ac050703a903a703a50503024f021800370035003904fc04fa04f803a303a203a10032003100300029002f002e002d039904ea0397039504e30027002a0020023a0394023904dd02380022001a00180017022e0015022d0012022c000d000b00090007000500040003) (by decide +kernel) (by decide +kernel))
def z292 : Cubes := (q75xInput.drop 0)
theorem z292Ok : Cover pMidFive .post 172 z292 :=
  (q75xDone.slice (offset:=0) (m:=172) (by decide +kernel)).apply (z282Ok.routeTo (v:=(q75xLeft.drop 0)) (code:=0x020f020d02080205020301f601ee00d500d401e801e601e000d101d501cd00cb00c201b701b201b001ae01ac01a901a601a0064d00b7019a019801950191064804d6018e018b018606450180017a0178064206400360063b00a9035e00a70174016d009f016a01650632009b0161015f015a015804c904c7062e062c0090008c0155015204bd06270089014f04b3062501490146014404a7007d0079013d013a048f013604820620061f0071006e047306190125061500610060005f011c0603060102e1005a005805fe05fd0116011405f005ec005200510050004f010c05d9004c00480046004401090107010501030100040605c700f805ba02c102c0003e003d003c003b022b022a022905b105a905a703ed03eb059a02af02aa02a80227022503e4029b029a0580057f029803e003df03de057d057c0222057b028903da056e056c03d603d403d203d005680566022003ce05550276) (by decide +kernel) (by decide +kernel)) (z282Ok.routeTo (v:=(q75xRight.drop 0)) (code:=0x0210020e020c0209020401f701ef01f101f001ed01e701ea00d201d601d400cc00c301b801b301b101b601ad01aa01a701a1064e00b8019b019901960192064904d7018f018c01870646018a018501790644064100ab063c00aa035f00af0175016e00a0016b01660633009c0169016001640159063404c80631062d0091008d0156015304be0628008a015004b40626014e014a0145062300830081013e013b049001370483048104780074006f0480061a01260616006500630062011d060e0602005c005b005905ff042b0117011505f105ed0057005500540053011205e8004d004900470045010a010801060104010105ce05c800f905bb0043004200410040003f00ff00fe00fd00fc05bf05b905a803ee02b302b202b002ab02a90228022603e5059002a2058e058d03e803e703e6058a058902a002240588028a0288056f056d028603d503d303d105690567022103cf0556027a) (by decide +kernel) (by decide +kernel))
def z293 : Cubes := (q82xInput.drop 424)
theorem z293Ok : Cover pMidFive .post 88 z293 :=
  (q82xDone.slice (offset:=424) (m:=88) (by decide +kernel)).apply (z282Ok.routeTo (v:=(q82xLeft.drop 424)) (code:=0x058b03e305860583029c058103e102970223057805770574028c028b0571057003d803d702850284027e056505630561055c055705530551054c0271026a054605450541054003be03bd03bb053a0537053602610531052e052d052a03b3052805260522051f051e051b025c0519025a051705110510050b050a0505050404fd024d04f704f604f404f104ef024704ed024504ec039a04eb0241023d04e804e504e4023b04de023504db02320230000f) (by decide +kernel) (by decide +kernel)) (z282Ok.routeTo (v:=(q82xRight.drop 424)) (code:=0x058c021205870585058405820299057e0292057a0579028d057605750573057203d90287056b056a027f027b05640562055d055805540552054d0272026b0548054705440543026702660264053b053905380262025f0530052f052c052b05290527052305210520051d051c051a025b051805140513050f050e0506025004ff04fb04f9024c04f504f204f0024804ee0246039b024402430242023f023e04e704e6023c04df023604dc0233023104da) (by decide +kernel) (by decide +kernel))
def z294 : Cubes := (q83xInput.drop 0)
theorem z294Ok : Cover pMidFive .post 180 z294 :=
  (q83xDone.slice (offset:=0) (m:=180) (by decide +kernel)).apply (z282Ok.routeTo (v:=(q83xLeft.drop 0)) (code:=0x020001ff01fb01f401f201eb01e901e201e101d800cd01d1038b01c801c701bc0654037d019f064f00be00bd0378064b03760373037104d5036b00b100b0036a017d04d303640362036101710639035900a500a106350630009d009a015d062f04c504c406290093008e033c04bb008b033404b100850082032c0141032b032a032506210080007f007b031d007600730316007200700130012f030e030d030b030a0309061d061c02ff006c006b006702fc045902f606170066006402f306130610060f02ed011e02eb02e806090608060506040600005e005d011905fa05f905f605f505f302df005602de02dd05ee05e902da02d905e505e005df05de05dd05d805d705d605d305d205d102d105cf004e02cf004b004a02cc05cb05ca05c605c402c902c802c702c605c005bd05b805b603fa05b403f905b305b205b005ad05ac05a602b905a205a102b702b6059e059d03f002b403ec059b059702a50595059202a3058f03e9) (by decide +kernel) (by decide +kernel)) (z282Ok.routeTo (v:=(q83xRight.drop 0)) (code:=0x0202020101fe01f501f301ec039201e501e401da066101d3065f01cc01cb01be065601a801a2065206510650064c037901970374018d036f036e036c04d40182018103660365063f063e0173063a04cf063800a2063604cc009e034f01620157034a0349062b0095033e015104bc0336014c0333008600840148014701430142032906220320031f031e013c0077007501380310030f0134013301320131012e012d012c061e0301061b006d02fd006a012b012802f7061802f502f40127061406120611060d01230122060c060b060a0607060602e502e402e3011b05fc05fb05f805f705f4042205f20118011305ef05eb05ea05e705e605e405e305e205e105dc05db05da05d505d402d302d205d002d0040902ce02cd010205cd05cc05c905c502ca05c305c205c102c405be05bc05b702c305b502c200f400f202bd05af05ae05ab05aa05a505a402b805a305a0059f03f102b5059c03ef05990598059605940593059102a1) (by decide +kernel) (by decide +kernel))
def z295 : Cubes := (q92xInput.drop 118)
theorem z295Ok : Cover pMidFive .post 285 z295 :=
  (q92xDone.slice (offset:=118) (m:=285) (by decide +kernel)).apply (z282Ok.routeTo (v:=(q92xLeft.drop 118)) (code:=0x020a020601fc01f800d6039104d9039000d3038f00d000ce038e038d038c066001ce038a0389065e065d065c065b038804d800c8038700c700c60386065a03840658038300c40382065703810653038000bf037f037e037c037b037a019c00bc00b90377064a037500b6037200b306470370036d00b2064303690368036704d204d100ad00ac04d000a6035d035c035b04ce035700a304cd0356035503540352035103500098034e034d034c034b04c303440343034203410340033f009404c004bf008f033d04ba033804b8033704b604b50087014b0624033004af032f04ad032d04ab032804aa04a604a504a104a0049f049e03230322049b049a049904960495007c04930078031c031b048c031a0319048904880486031704840315047e03120311047b047a0477047503060305030404700303046f046b046a0469046804650464046102fe0460045d045c0068045b045a045802f90456045504530451044f02f2044e044d044a0449044702ee044502ec044202e9044102e702e6043c043b043a04390436043504310430042f042d042c02e0042804270424042304210420041d041c041a010b041902d8041802d7041502d404140413040e040d040c040b040802cb0403040200fa040103fe03fd03fb03f700f602bf02be03f603f503f202ba02ad02ac02a600f002a400ec029f029e029d0294029303dd00e9028f03dc03db02810280027c03cc055903c5026f026e026d00e403bf00e100e003b400dd03ad0515051202530500024e00dc03a00024002300210010) (by decide +kernel) (by decide +kernel)) (z282Ok.routeTo (v:=(q92xRight.drop 118)) (code:=0x020b020701fd01fa01f901e301de01df01dd01dc01db00cf01d901d701d201d001cf01ca01c901c601c501c401c301c201c101c000ca01bf00c901bd01bb01ba0385065900c501b901b501b4065500c100c001af01ab01a501a401a3019e019d00bb00ba01940193019000b500b40189018801840183017f017e017c017b0177017600ae063d036300a80172016f0170035a063700a40358016c0167016804cb035304ca00990163015c015b015e034804c6062a0097034703460345009604c204c100920154033b033a04b9033904b703350088014d033204b204b00331032e04ae04ac0140013f032704a904a8032604a4032404a304a20321049d049c04980497007e0494007a013904920491048e048d048b048a04870318048501350314047f0313047d047c04790476030c04740472030804710307046e0302046d046c04670466046203000463045f045e0069012a012902fb02fa02f80457045404520450012402f102f0044c044b044802ef044601210120011f044402ea04430440043f043e043d04380437043404330432042e02e2011a042a04290426042502dc02db041f041e041b01110110010f010e010d02d6041702d50416041204110410040f040a04070405040400fb02c5040003ff03fc03f800f700f500f302bc02bb03f403f302b102ae00f102a703ea00ee00ef00ed03e20296029500eb00ea02910290028e02830282027d03cd00e803c60270054900e600e5026c00e202110260025603ae051602550254021404fe024b04f304e104e002370393) (by decide +kernel) (by decide +kernel))
def z296 : Cubes := z283.append 7 z284
theorem z296Ok : Cover pMidFive .post 77 z296 :=
  z283Ok.append z284Ok
def z297 : Cubes := z285.append 6 z286
theorem z297Ok : Cover pMidFive .post 221 z297 :=
  z285Ok.append z286Ok
def z298 : Cubes := z287.append 5 z288
theorem z298Ok : Cover pMidFive .post 14 z298 :=
  z287Ok.append z288Ok
def z299 : Cubes := z289.append 5 z290
theorem z299Ok : Cover pMidFive .post 13 z299 :=
  z289Ok.append z290Ok
def z300 : Cubes := z291.append 92 z292
theorem z300Ok : Cover pMidFive .post 264 z300 :=
  z291Ok.append z292Ok
def z301 : Cubes := z293.append 88 z294
theorem z301Ok : Cover pMidFive .post 268 z301 :=
  z293Ok.append z294Ok
def z302 : Cubes := z296.append 77 z297
theorem z302Ok : Cover pMidFive .post 298 z302 :=
  z296Ok.append z297Ok
def z303 : Cubes := z298.append 14 z299
theorem z303Ok : Cover pMidFive .post 27 z303 :=
  z298Ok.append z299Ok
def z304 : Cubes := z300.append 264 z301
theorem z304Ok : Cover pMidFive .post 532 z304 :=
  z300Ok.append z301Ok
def z305 : Cubes := z302.append 298 z303
theorem z305Ok : Cover pMidFive .post 325 z305 :=
  z302Ok.append z303Ok
def z306 : Cubes := z304.append 532 z295
theorem z306Ok : Cover pMidFive .post 817 z306 :=
  z304Ok.append z295Ok
def z307 : Cubes := z305.append 325 z306
theorem z307Ok : Cover pMidFive .post 1142 z307 :=
  z305Ok.append z306Ok
def z308 : Cubes := (q42xInput.drop 70)
theorem z308Ok : Cover pMidFive .post 41 z308 :=
  (q42xDone.slice (a:=70) (m:=41) (by decide +kernel)).cover
def z309 : Cubes := (q54xInput.drop 215)
theorem z309Ok : Cover pMidFive .post 41 z309 :=
  (q54xDone.slice (a:=215) (m:=41) (by decide +kernel)).cover
def z310 : Cubes := (q55xInput.drop 0)
theorem z310Ok : Cover pMidFive .post 128 z310 :=
  (q55xDone.slice (a:=0) (m:=128) (by decide +kernel)).cover
def z311 : Cubes := (q58xInput.drop 9)
theorem z311Ok : Cover pMidFive .post 5 z311 :=
  (q58xDone.slice (a:=9) (m:=5) (by decide +kernel)).cover
def z312 : Cubes := (q59xInput.drop 19)
theorem z312Ok : Cover pMidFive .post 8 z312 :=
  (q59xDone.slice (a:=19) (m:=8) (by decide +kernel)).cover
def z313 : Cubes := (q61xInput.drop 20)
theorem z313Ok : Cover pMidFive .post 2 z313 :=
  (q61xDone.slice (a:=20) (m:=2) (by decide +kernel)).cover
def z314 : Cubes := (q75xInput.drop 172)
theorem z314Ok : Cover pMidFive .post 215 z314 :=
  (q75xDone.slice (offset:=172) (m:=215) (by decide +kernel)).apply (z307Ok.routeTo (v:=(q75xLeft.drop 172)) (code:=0x012401220120011e011b011a0114010e010b0104004b00f90246004900f3024200ef046c00e500e300e2046500e1034c004400dd00d9045b00cf0459004200c3044f044e00ba03430341003a033d033c0036003500af00ad00a70435043302210220003204250424032b002c0423002b041a03250415020e03240028020d0408040604050404009403fc031703f7031503f503f403f303f20021001f008c03e503e303e201f803e1030f03e0030e01f6001b03dc03d803d6030503d403d303d103cf03020301001703cc03c303c103c002f903bf02f802f703be03bd02f60014008302f102ef01ec03af02ee03ac02ec000f007d007b007801e403a603a503a403a302e101e302e002df02de0069039702db02d902d802d602d401d801d701d601d501440143014200680390038f02c3038e038d02c2038c01d002c102c002b602b401bd01bc013f02a0029f005c005a02970295029001a4013c013d028a02890288012d036a02840282027c027b0187013a026c02660172017101700133035e035d025e025d02560254015d0253015c025000090152024d014a00540053000500040051005000010000004e012f) (by decide +kernel) (by decide +kernel)) (z307Ok.routeTo (v:=(q75xRight.drop 172)) (code:=0x012701230121011f011d011c0115010f010d0105004c00fc0247004a00f4024300f0046d00ec00ea00e9023f00e8034e004700de00da045c00d0045a004300c40454045300bb03440342003b022c033f0038003700b000ae00a804360434043200340033042c042a032f002e021b002d041b04170416002a04140029002704100321040e040d009603fd03f903f8031603f60200031401ff00220020008d03ee03ec03eb03ea03e9031203e80311001e001d03dd03d903d7030603d5030403d203d0030303ce001803cd03cb03c903c802fe03c702fd03c603c502fc02fb0016008502f202f001ed03b003ae03ad02ed0010007e007c008201e803aa03a903a803a702ea02e902e802e702e6006a039802dc02da01dd02d702d50073007200710070006f006e006d007701d401d303930392039102cb02ca01d202c902c802b702b501c70141014002a702a6005d005b02980296029c01b0013e0061028e028d028c0192036b02850283027d02870193013b02740267017e017d01380360035f02650262026102570255025c016801670252005500080359015400070006014901480052000300020145004f004d) (by decide +kernel) (by decide +kernel))
def z315 : Cubes := (q83xInput.drop 180)
theorem z315Ok : Cover pMidFive .post 176 z315 :=
  (q83xDone.slice (offset:=180) (m:=176) (by decide +kernel)).apply (z307Ok.routeTo (v:=(q83xLeft.drop 180)) (code:=0x012801250118024c0110024a0106046e0048046804660046004500df04620461045e045d00cc00ca045700c8045500c6004100c10451023a03480040003f00b7044b044803450233003e003d003c02320442022d0039043f043d0228043b00a60339033804380437022402230031003000a40333042f042e0330002f00a1021a0428042704260217021604210420041f0326041e0419041804130412040f00260025040b040a040700240023020302020401040003fb03fa01fe03f003ed01f903e4001c008803db03da001903ca03c403c201f0001502f503bc03b803b703b603b503b203b101e90013001101e701e5039e039d039c039b0396039501d101ca01c802bc03890387038602b902b801c501c4038201be02a902a8037c02a202a1037901b1029b029a0299037401ad01ab037201a5028b036e01a0019d01940190018e018801350366017f0365036201730134016d0132035b0155014b01300146) (by decide +kernel) (by decide +kernel)) (z307Ok.routeTo (v:=(q83xRight.drop 180)) (code:=0x01290126011901130111010a01070470046b04690467023e023d00e0046404630460045f00ce00cb045800c9045600c7023c00c2045200c004500239044d00b8044c0234044a04490447044604450444022e0443044104400229043e043c00a900ac00ab02260225043a0439021e043100a5021d021c0430042d042b00a200a3021904290218032c00a00214021304220210020f041d041c020b020904110208040c009502050409031e031d009200910403040203ff03fe008f03f103ef03e703e601f7008903df03de001a01f401f301f201f101ef0137008003bb03ba03b902f303b403b301eb01ea001203ab007401de03a103a0039f039a0399006601cb01c9038a006402bb038801c602ba03850384038301bf02ab037f037d01bb037b037a01b201af03780376037501ae01ac037301a6036f01a201a1019f01950191018f0189013903670180012b03630174016f016e015b035c0156014c01310147) (by decide +kernel) (by decide +kernel))
def z316 : Cubes := (q92xInput.drop 403)
theorem z316Ok : Cover pMidFive .post 109 z316 :=
  (q92xDone.slice (offset:=403) (m:=109) (by decide +kernel)).apply (z307Ok.routeTo (v:=(q92xLeft.drop 403)) (code:=0x01fb01fa008700860309030801f5030702ff02fa01ee02f4007902eb02e401e602e203a201e001df000d000b006b039402d102ce02cd01db01d902cc02c602c402be038b01ce01cc0063006202b102b002ad02ac01c201c0038002aa02a4037e02a301b801b7029d01b501b303770292029101a901a701a30370019b01990198019603690286027f027e018c018a03680279027702750185018402720270026e026d01810058036102690268017a0178017701750263025f016b0169016400570162000a025902580160015e015a01590157024e0151014f014d) (by decide +kernel) (by decide +kernel)) (z307Ok.routeTo (v:=(q92xRight.drop 403)) (code:=0x008e0310008b008a030d030c030b030a030000840081007f007a007602e5007502e302dd01e201e1000e000c006c02d302d202d002cf01dc01da006702c702c502bf02bd01cf01cd0065013602b302b202af02ae01c301c10060038102a5012e005f01ba01b9029e01b601b4005e0294029301aa01a80371028f019e019c019a0197036d036c02810280018d018b0186027a02780276012c005902730271026f01830182012a0364026b026a017c017b0179017602640260016c016a0166016501630056025b025a0161015f035a02510158024f01530150014e) (by decide +kernel) (by decide +kernel))
def z317 : Cubes := (q93xInput.drop 0)
theorem z317Ok : Cover pMidFive .post 71 z317 :=
  (q93xDone.slice (offset:=0) (m:=71) (by decide +kernel)).apply (z307Ok.routeTo (v:=(q93xLeft.drop 0)) (code:=0x0116024b047504740249024803580357047303560472047103550354035303520245024403510350046f0240046a034f00e6034d034b034a00d600d500d200d10349023b00be023802370235034703460231022f034000b2022a033e033a022703350334021f0331032d009c009b021503290328032700990323032200970320031f031c031b0318020101fd01fc) (by decide +kernel) (by decide +kernel)) (z307Ok.routeTo (v:=(q93xRight.drop 0)) (code:=0x01170112010c01090108010301020101010000ff00fe00fd00fb00fa00f800f700f600f500f200f1024100ee00ed00eb00e700e400dc00db00d800d700d400d300cd00c500bf00bd00bc00b9023600b600b500b4023000b300b1022b033b00aa0337033602220332032e009f009e009d032a02120211009a020c020a00980207020602040093031a031900900313) (by decide +kernel) (by decide +kernel))
def z318 : Cubes := z308.append 41 z309
theorem z318Ok : Cover pMidFive .post 82 z318 :=
  z308Ok.append z309Ok
def z319 : Cubes := z310.append 128 z311
theorem z319Ok : Cover pMidFive .post 133 z319 :=
  z310Ok.append z311Ok
def z320 : Cubes := z312.append 8 z313
theorem z320Ok : Cover pMidFive .post 10 z320 :=
  z312Ok.append z313Ok
def z321 : Cubes := z314.append 215 z315
theorem z321Ok : Cover pMidFive .post 391 z321 :=
  z314Ok.append z315Ok
def z322 : Cubes := z316.append 109 z317
theorem z322Ok : Cover pMidFive .post 180 z322 :=
  z316Ok.append z317Ok
def z323 : Cubes := z318.append 82 z319
theorem z323Ok : Cover pMidFive .post 215 z323 :=
  z318Ok.append z319Ok
def z324 : Cubes := z320.append 10 z321
theorem z324Ok : Cover pMidFive .post 401 z324 :=
  z320Ok.append z321Ok
def z325 : Cubes := z323.append 215 z324
theorem z325Ok : Cover pMidFive .post 616 z325 :=
  z323Ok.append z324Ok
def z326 : Cubes := z325.append 616 z322
theorem z326Ok : Cover pMidFive .post 796 z326 :=
  z325Ok.append z322Ok
def z327 : Cubes := (q42xInput.drop 111)
theorem z327Ok : Cover pMidFive .post 13 z327 :=
  (q42xDone.slice (a:=111) (m:=13) (by decide +kernel)).cover
def z328 : Cubes := (q55xInput.drop 128)
theorem z328Ok : Cover pMidFive .post 127 z328 :=
  (q55xDone.slice (a:=128) (m:=127) (by decide +kernel)).cover
def z329 : Cubes := (q58xInput.drop 14)
theorem z329Ok : Cover pMidFive .post 11 z329 :=
  (q58xDone.slice (a:=14) (m:=11) (by decide +kernel)).cover
def z330 : Cubes := (q59xInput.drop 27)
theorem z330Ok : Cover pMidFive .post 13 z330 :=
  (q59xDone.slice (a:=27) (m:=13) (by decide +kernel)).cover
def z331 : Cubes := (q75xInput.drop 387)
theorem z331Ok : Cover pMidFive .post 125 z331 :=
  (q75xDone.slice (offset:=387) (m:=125) (by decide +kernel)).apply (z326Ok.routeTo (v:=(q75xLeft.drop 387)) (code:=0x02f602f5024602440242024002f002ef02ee023b023a023902ed023802360234023202ea023002290227022602e70225022402e5022102e302e1021e021c000e02dd021602dc02db0215021402130212000a004f02d902d7020e020c004e02d402d30208020702d102cf02cd020300420041003e003b020001ff02c901f9013f013e013d02c801f002c402c3013101ee02bc02ba012601250124003201e902b402b302af02ad02ab01de01dd00dc02a501da02a1002f029e029c01cf01ce010b02920290010201c602870286028502820281027f00fd01c00279027100f400f3026e026800ec01ba002c002b00e600e500e400da00d9002900e1) (by decide +kernel) (by decide +kernel)) (z326Ok.routeTo (v:=(q75xRight.drop 387)) (code:=0x0248024702f402450243024102f302f202f1023f023e023d023c02ec02370235023302eb0231022f022d022c02e8022b022a02e60222022002e2021f021d000f02e0021b02df02de021a021902180217000d017402da02d8020f020d005202d602d5020a020902d202d002ce020400480047004d003c02cc020101fb01fa000100380037014702c701f102c602be01ef02bd02bb013c00e000df003302b702b602b502b002ae02ac01e801e7003102a802a702a6003002a4029d01d701d6011402930291010701c9028c028b028a01c201c1028000fe01c3027a027200f600f501bc00ef026b01bb00ea00e900e800e701b8002a000000e200e3) (by decide +kernel) (by decide +kernel))
def z332 : Cubes := (q76xInput.drop 0)
theorem z332Ok : Cover pMidFive .post 49 z332 :=
  (q76xDone.slice (offset:=0) (m:=49) (by decide +kernel)).apply (z326Ok.routeTo (v:=(q76xLeft.drop 0)) (code:=0x00c400c200bb00ba00b900b800ad00a4009b00950092008f03180088008603140084031200820310030d030c007203080260006c025f002500680302025d019e030002fe025802fc0256005d0021005902fa024e024d024c024b024a0249005602f7) (by decide +kernel) (by decide +kernel)) (z326Ok.routeTo (v:=(q76xRight.drop 0)) (code:=0x00c700c300c100c000bf00be00ae00a5009c009d0094009303190089008703150085031300830311030f030e007303090307007603050026006b0304025e025a030102ff025902fd025700620061005c02fb02540253025202510250024f02f902f8) (by decide +kernel) (by decide +kernel))
def z333 : Cubes := (q83xInput.drop 356)
theorem z333Ok : Cover pMidFive .post 110 z333 :=
  (q83xDone.slice (offset:=356) (m:=110) (by decide +kernel)).apply (z326Ok.routeTo (v:=(q83xLeft.drop 356)) (code:=0x00cc00ca00c800c5009e007c007b030a00270070006d0306006500630024019a00230022019801960058001e0195001c001b001a0018018b018902e901860015001302280184018100120011022302e4017e017b017a001001770175021102100172016f016e016c00090008020b0167016401630161020501590157003f00de015302cb014d014b000202ca0145014302c50136013402c102bf02b80129012700dd02b102a9011502a2029f029a010c00db029802960294028e010001c50283027d027b00fb01bf00f701be0277026f00f101bd026c026901b900d7) (by decide +kernel) (by decide +kernel)) (z326Ok.routeTo (v:=(q83xRight.drop 356)) (code:=0x00cd00cb00c900c6009f007f007d030b01aa0071006e01a601a10064019f019c019b0199005a01970020001f0057001d0192018f018e018d018a018801870016001400d6018501830182018000d50053017f017d017c01790178017600510050017301710170016d016b016a004c016801660165016200d4015b01580040003d003a0039014f014c014800d30146014400d20138013502c202c002b9012a0128012302b202aa011602a302a0029b010d010a029902970295028f010100ff0284027e027c00fc00fa00f900f80278027000f200f0026d026a00eb00d8) (by decide +kernel) (by decide +kernel))
def z334 : Cubes := (q93xInput.drop 71)
theorem z334Ok : Cover pMidFive .post 114 z334 :=
  (q93xDone.slice (offset:=71) (m:=114) (by decide +kernel)).apply (z326Ok.routeTo (v:=(q93xLeft.drop 71)) (code:=0x00d000ce00bc026700b5026601b700b100af00ab01b601b501b400a601b301b20265031b01b10264031a026301b001af026203170261002801ae031601ad01ac01ab0079007701a901a801a7030301a501a401a301a0025b005f019d0255019301900017018c022e000b016901600007000500490045015c015a01550154000300430150014e014901fd01fc01f601f5014101f401f2003401390137013201eb01ea012e012d012b0120011e011c011b011901e401e301e001df011701db01d80112011001d301d2010e01d001cc010801ca0105010301c701c4028802740273002d00ed) (by decide +kernel) (by decide +kernel)) (z326Ok.routeTo (v:=(q93xRight.drop 71)) (code:=0x00d100cf00bd00b700b600b400b300b200b000ac00aa00a900a800a700a300a200a100a0009a009900980097009600910090008e008d008c008b008a00810080007e007a007800750074006f006a00690067006601a2025c0060005e005b01940191001900550054000c004b0206015f0006004a0046015e015d015602020004004401520151014a01fe003601f801f70142014001f30035013b013a013301ed01ec0130012f012c01220121011f011d011a01e601e501e201e1011801dc01d90113011101d501d4010f01d101cd010901cb0106010401c8028d028902760275002e00ee) (by decide +kernel) (by decide +kernel))
def z335 : Cubes := z327.append 13 z328
theorem z335Ok : Cover pMidFive .post 140 z335 :=
  z327Ok.append z328Ok
def z336 : Cubes := z329.append 11 z330
theorem z336Ok : Cover pMidFive .post 24 z336 :=
  z329Ok.append z330Ok
def z337 : Cubes := z331.append 125 z332
theorem z337Ok : Cover pMidFive .post 174 z337 :=
  z331Ok.append z332Ok
def z338 : Cubes := z333.append 110 z334
theorem z338Ok : Cover pMidFive .post 224 z338 :=
  z333Ok.append z334Ok
def z339 : Cubes := z335.append 140 z336
theorem z339Ok : Cover pMidFive .post 164 z339 :=
  z335Ok.append z336Ok
def z340 : Cubes := z337.append 174 z338
theorem z340Ok : Cover pMidFive .post 398 z340 :=
  z337Ok.append z338Ok
def z341 : Cubes := z339.append 164 z340
theorem z341Ok : Cover pMidFive .post 562 z341 :=
  z339Ok.append z340Ok
def z342 : Cubes := (q42xInput.drop 124)
theorem z342Ok : Cover pMidFive .post 3 z342 :=
  (q42xDone.slice (a:=124) (m:=3) (by decide +kernel)).cover
def z343 : Cubes := (q55xInput.drop 255)
theorem z343Ok : Cover pMidFive .post 1 z343 :=
  (q55xDone.slice (a:=255) (m:=1) (by decide +kernel)).cover
def z344 : Cubes := (q56xInput.drop 0)
theorem z344Ok : Cover pMidFive .post 101 z344 :=
  (q56xDone.slice (a:=0) (m:=101) (by decide +kernel)).cover
def z345 : Cubes := (q58xInput.drop 25)
theorem z345Ok : Cover pMidFive .post 9 z345 :=
  (q58xDone.slice (a:=25) (m:=9) (by decide +kernel)).cover
def z346 : Cubes := (q59xInput.drop 40)
theorem z346Ok : Cover pMidFive .post 3 z346 :=
  (q59xDone.slice (a:=40) (m:=3) (by decide +kernel)).cover
def z347 : Cubes := (q76xInput.drop 49)
theorem z347Ok : Cover pMidFive .post 71 z347 :=
  (q76xDone.slice (offset:=49) (m:=71) (by decide +kernel)).apply (z341Ok.routeTo (v:=(q76xLeft.drop 49)) (code:=0x0082007e007b0068022c00570053021b004300400141013f013e02130039003300080005002c002800270024001f001e019001fc01f701f201f100e900e801810018017e0016017a01ea01e70177001401e100d7017201d701d500cd016d01d2001301d001ce00c40169016801cb00bf016301c4015f015e015d015c01c200b30158000f01c0015400ad015300a5) (by decide +kernel) (by decide +kernel)) (z341Ok.routeTo (v:=(q76xRight.drop 49)) (code:=0x00830081007c006f022e005d005901bb004b0042003e003d02170216003c00340035002f002e002a002900260023002b01910189018401f901f8001a001900f200e6017f001701ec01eb017b01e6001501e20174017301d801d600d0016e01d300c600c501cf00c7016a016c01660165016401c500ba01600162016101c300b4015901c100b001550157015600a8) (by decide +kernel) (by decide +kernel))
def z348 : Cubes := (q83xInput.drop 466)
theorem z348Ok : Cover pMidFive .post 46 z348 :=
  (q83xDone.slice (offset:=466) (m:=46) (by decide +kernel)).apply (z341Ok.routeTo (v:=(q83xLeft.drop 466)) (code:=0x01040002009800f800f700f500f001fa00ec01f501f3018001ef01ed01e800e000de01e400db01df00d8017000d5016f01dc01da00d100ce00cb00c8016b01cc00c2016701c900c001c600bd00bb00b700b500b100ae00a900a60152) (by decide +kernel) (by decide +kernel)) (z341Ok.routeTo (v:=(q83xRight.drop 466)) (code:=0x01050101001d01fd008f00f600f101fb00ed01f601f400e701f001ee01e900e100df01e501e301e001de017100d600d401dd01db01d901d400cc00c901d101cd00c300c101ca01c801c700be00bc00b800b600b200af00aa00a700a4) (by decide +kernel) (by decide +kernel))
def z349 : Cubes := (q84xInput.drop 0)
theorem z349Ok : Cover pMidFive .post 83 z349 :=
  (q84xDone.slice (offset:=0) (m:=83) (by decide +kernel)).apply (z341Ok.routeTo (v:=(q84xLeft.drop 0)) (code:=0x00a300a200a100a0009f009e009d009c009b007900770075006d0150022f009a022a0227005502250222004e0220004c021e0046021c0044000c02190214014301400038021101ba01b9013c020f01b7020d01b6013901b50137000a00090099020a0209013301b302060204012f012e01b000070006020301ad0127012601ac01a9011f011e0202011801170201000401ff01a401120111010f01fe010c010a002101980106) (by decide +kernel) (by decide +kernel)) (z341Ok.routeTo (v:=(q84xRight.drop 0)) (code:=0x008b008a008900880087008600850084007d007a00780230006e00670066005f022b0228005602260223004f0221004d021f0047021d00450148021a021501440142000b021200370036013d021001b8020e013b013a020c01b4013801360032020b0135013402080207020501310130012d012c012b00960095012901280125009401210120011d011a011901160200009300920025011301100091010d010b000300900107) (by decide +kernel) (by decide +kernel))
def z350 : Cubes := (q93xInput.drop 185)
theorem z350Ok : Cover pMidFive .post 81 z350 :=
  (q93xDone.slice (offset:=185) (m:=81) (by decide +kernel)).apply (z341Ok.routeTo (v:=(q93xLeft.drop 185)) (code:=0x007f0231007301bf01be01bd01bc01510069014f014e014d014c0060022d005b0229014b0224014a005001490048014701450218003a01b1013201ae012a012301aa0122011b01a7011401a501a2010e019f019e019d019c019a019901020196019400fe00fd00fb019200f900f3018e018c018a0000001b00ee0187018500ea018200e4017c00e2017800dc017500d900d200cf00ca0011001000b9015a00ab000d) (by decide +kernel) (by decide +kernel)) (z341Ok.routeTo (v:=(q93xRight.drop 185)) (code:=0x008000760074007200710070006c006b006a00650064006300620061005e005c005a0058005400520051004a00490041003f0146003b01b2003101af0030012401ab002d011c01a8011501a601a301a101a0002201090108019b0020010301970195010000ff00fc019300fa00f4018f018d018b0001001c00ef0188018600eb018300e5017d00e3017900dd017600da00d3008e008d0012008c0097015b00ac000e) (by decide +kernel) (by decide +kernel))
def z351 : Cubes := z342.append 3 z343
theorem z351Ok : Cover pMidFive .post 4 z351 :=
  z342Ok.append z343Ok
def z352 : Cubes := z344.append 101 z345
theorem z352Ok : Cover pMidFive .post 110 z352 :=
  z344Ok.append z345Ok
def z353 : Cubes := z346.append 3 z347
theorem z353Ok : Cover pMidFive .post 74 z353 :=
  z346Ok.append z347Ok
def z354 : Cubes := z348.append 46 z349
theorem z354Ok : Cover pMidFive .post 129 z354 :=
  z348Ok.append z349Ok
def z355 : Cubes := z351.append 4 z352
theorem z355Ok : Cover pMidFive .post 114 z355 :=
  z351Ok.append z352Ok
def z356 : Cubes := z353.append 74 z354
theorem z356Ok : Cover pMidFive .post 203 z356 :=
  z353Ok.append z354Ok
def z357 : Cubes := z355.append 114 z356
theorem z357Ok : Cover pMidFive .post 317 z357 :=
  z355Ok.append z356Ok
def z358 : Cubes := z357.append 317 z350
theorem z358Ok : Cover pMidFive .post 398 z358 :=
  z357Ok.append z350Ok
def z359 : Cubes := (q56xInput.drop 101)
theorem z359Ok : Cover pMidFive .post 154 z359 :=
  (q56xDone.slice (a:=101) (m:=154) (by decide +kernel)).cover
def z360 : Cubes := (q58xInput.drop 34)
theorem z360Ok : Cover pMidFive .post 4 z360 :=
  (q58xDone.slice (a:=34) (m:=4) (by decide +kernel)).cover
def z361 : Cubes := (q59xInput.drop 43)
theorem z361Ok : Cover pMidFive .post 5 z361 :=
  (q59xDone.slice (a:=43) (m:=5) (by decide +kernel)).cover
def z362 : Cubes := (q76xInput.drop 120)
theorem z362Ok : Cover pMidFive .post 65 z362 :=
  (q76xDone.slice (offset:=120) (m:=65) (by decide +kernel)).apply (z358Ok.routeTo (v:=(q76xLeft.drop 120)) (code:=0x005900530051004700450044018a018900430187012b012a0129017b01770124012301220121002400230173011e001d01110110001c0170016b016a00aa00a90165000b016400eb015d00e8000a000900a501550154014d00df014900db00d600d500d4008f00ce008900ca00c9014100c600c5014000c200c1007d00bf013d00bd) (by decide +kernel) (by decide +kernel)) (z358Ok.routeTo (v:=(q76xRight.drop 120)) (code:=0x005e00580054004e0048004b018c01310049018800b7017e012c017d017901280127012601250028002600b2011f001e01160115001f0172016e016d0000001800f5000c00ef0160016100ec000e000d0011015800e6014f00e2014b00dc014700d700d900d000cf008c00cb00cd0142008500c7008200c300c4013f00c0013e00be) (by decide +kernel) (by decide +kernel))
def z363 : Cubes := (q84xInput.drop 83)
theorem z363Ok : Cover pMidFive .post 90 z363 :=
  (q84xDone.slice (offset:=83) (m:=90) (by decide +kernel)).apply (z358Ok.routeTo (v:=(q84xLeft.drop 83)) (code:=0x013c013b013a01390138013701360135005a00bb0055005001340185003a0039003501830033018100310030012d017f017c00b6017a017801200176017400b000ae002000020117011301120001010d010b010a010701060101010000ff00fc00fb001400f8016800f40166000f0162015e000700e7015b015900e501560152015000e0009f009d00de00dd009700da00d80093009100d200d10090008d00cc008700c800830080007e007b0078007600bc0072) (by decide +kernel) (by decide +kernel)) (z358Ok.routeTo (v:=(q84xRight.drop 83)) (code:=0x00680067006600650064006300620061005b0057005600ba004f0186003b00b8003601840034018200320180002f002e002d002c0027007100b40070017500b100af00ad011b011a00ac011400ab001b001a010c00190171006f006e016f006d016c001500a80169006c016700a60163015f000800a4015c015a006b015701530151014e00a0009e009c014c014a009601480146009200d301450144008e01430088008600840081007f007c0079007700750073) (by decide +kernel) (by decide +kernel))
def z364 : Cubes := (q93xInput.drop 266)
theorem z364Ok : Cover pMidFive .post 44 z364 :=
  (q93xDone.slice (offset:=266) (m:=44) (by decide +kernel)).apply (z358Ok.routeTo (v:=(q93xLeft.drop 266)) (code:=0x005f005c018d00b901330132018b00410130003e003c012f012e00b5002900b30021011c0118010e010801040102001600fd00f9001200a700f600f200f000ed00e90005000300e400e300e1009a009800950094008a007a) (by decide +kernel) (by decide +kernel)) (z358Ok.routeTo (v:=(q93xRight.drop 266)) (code:=0x0060005d0052004d004c004a004600420040003f003d00380037002b002a00250022011d0119010f010901050103001700fe00fa0013001000f700f300f100ee00ea0006000400a300a200a1009b0099006a0069008b0074) (by decide +kernel) (by decide +kernel))
def z365 : Cubes := z359.append 154 z360
theorem z365Ok : Cover pMidFive .post 158 z365 :=
  z359Ok.append z360Ok
def z366 : Cubes := z361.append 5 z362
theorem z366Ok : Cover pMidFive .post 70 z366 :=
  z361Ok.append z362Ok
def z367 : Cubes := z363.append 90 z364
theorem z367Ok : Cover pMidFive .post 134 z367 :=
  z363Ok.append z364Ok
def z368 : Cubes := z365.append 158 z366
theorem z368Ok : Cover pMidFive .post 228 z368 :=
  z365Ok.append z366Ok
def z369 : Cubes := z368.append 228 z367
theorem z369Ok : Cover pMidFive .post 362 z369 :=
  z368Ok.append z367Ok
def z370 : Cubes := (q56xInput.drop 255)
theorem z370Ok : Cover pMidFive .post 1 z370 :=
  (q56xDone.slice (a:=255) (m:=1) (by decide +kernel)).cover
def z371 : Cubes := (q57xInput.drop 0)
theorem z371Ok : Cover pMidFive .post 156 z371 :=
  (q57xDone.slice (a:=0) (m:=156) (by decide +kernel)).cover
def z372 : Cubes := (q58xInput.drop 38)
theorem z372Ok : Cover pMidFive .post 5 z372 :=
  (q58xDone.slice (a:=38) (m:=5) (by decide +kernel)).cover
def z373 : Cubes := (q59xInput.drop 48)
theorem z373Ok : Cover pMidFive .post 3 z373 :=
  (q59xDone.slice (a:=48) (m:=3) (by decide +kernel)).cover
def z374 : Cubes := (q76xInput.drop 185)
theorem z374Ok : Cover pMidFive .post 52 z374 :=
  (q76xDone.slice (offset:=185) (m:=52) (by decide +kernel)).apply (z369Ok.routeTo (v:=(q76xLeft.drop 185)) (code:=0x002d016701320024001f016300df00dd00dc015d012901280122015a0158011901180113011201540110010d0150010c014b0108000000c00149010500bd00bc01040147014600ff014400fc00fb014200f7014000f400f300f0013f00ed00a200ea00a000e7009f) (by decide +kernel) (by decide +kernel)) (z369Ok.routeTo (v:=(q76xRight.drop 185)) (code:=0x003001340133002b00220166002101650164015e012f012e0123015b011f0157011a0115011401550111010f01510152014d010a00c200c1014a010600020001014f014801020101014500fd00fe014300f8014100f500f600f100ee00ef00ac00eb013e00e800a4) (by decide +kernel) (by decide +kernel))
def z375 : Cubes := (q84xInput.drop 173)
theorem z375Ok : Cover pMidFive .post 73 z375 :=
  (q84xDone.slice (offset:=173) (m:=73) (by decide +kernel)).apply (z369Ok.routeTo (v:=(q84xLeft.drop 173)) (code:=0x0094008e013d00870081013c007a0074013b006d0067013a0060005a01390053004d0138004600400137003900350033013601690168002c002900e10131001e001c001b015f0130012b012a012700d800d7015c000c00d300d2000b000a011700090116015300c600c4010700be0103010000b900b700f900b500b300f200b000ae00ec00aa00a800e900a600e600e500e4) (by decide +kernel) (by decide +kernel)) (z369Ok.routeTo (v:=(q84xRight.drop 173)) (code:=0x0095008f008d008800820080007b00750073006e006800660061005b00590054004e004c00470041003f003a0036003400320031002f00e3002a0025002300de001d00db016000da012d012c0010012400d900d6000d00d500d400d000cf015600c9000400c800c700c500c300bf00bb009a00ba00b800fa00b600b400b200b100af00ad00ab00a900a700a100a500a3009e) (by decide +kernel) (by decide +kernel))
def z376 : Cubes := (q93xInput.drop 310)
theorem z376Ok : Cover pMidFive .post 56 z376 :=
  (q93xDone.slice (offset:=310) (m:=56) (by decide +kernel)).apply (z369Ok.routeTo (v:=(q93xLeft.drop 310)) (code:=0x0098009600920090008b008900850083007e007c007800760071006f006b006900640062005e005c005700550051004f004a004800440042003d003b00370135002700e200e00019016201610015001300110126012501210120015900cd011d011b00cc00ca00070005010e010b014c) (by decide +kernel) (by decide +kernel)) (z369Ok.routeTo (v:=(q93xRight.drop 310)) (code:=0x0099009700930091008c008a00860084007f007d0079007700720070006c006a00650063005f005d0058005600520050004b004900450043003e003c0038002e002800260020001a00180017001600140012000f000e00d1009d009c00ce011e011c009b00cb000800060003014e0109) (by decide +kernel) (by decide +kernel))
def z377 : Cubes := z370.append 1 z371
theorem z377Ok : Cover pMidFive .post 157 z377 :=
  z370Ok.append z371Ok
def z378 : Cubes := z372.append 5 z373
theorem z378Ok : Cover pMidFive .post 8 z378 :=
  z372Ok.append z373Ok
def z379 : Cubes := z374.append 52 z375
theorem z379Ok : Cover pMidFive .post 125 z379 :=
  z374Ok.append z375Ok
def z380 : Cubes := z377.append 157 z378
theorem z380Ok : Cover pMidFive .post 165 z380 :=
  z377Ok.append z378Ok
def z381 : Cubes := z379.append 125 z376
theorem z381Ok : Cover pMidFive .post 181 z381 :=
  z379Ok.append z376Ok
def z382 : Cubes := z380.append 165 z381
theorem z382Ok : Cover pMidFive .post 346 z382 :=
  z380Ok.append z381Ok
def z383 : Cubes := (q57xInput.drop 156)
theorem z383Ok : Cover pMidFive .post 60 z383 :=
  (q57xDone.slice (a:=156) (m:=60) (by decide +kernel)).cover
def z384 : Cubes := (q58xInput.drop 43)
theorem z384Ok : Cover pMidFive .post 3 z384 :=
  (q58xDone.slice (a:=43) (m:=3) (by decide +kernel)).cover
def z385 : Cubes := (q59xInput.drop 51)
theorem z385Ok : Cover pMidFive .post 4 z385 :=
  (q59xDone.slice (a:=51) (m:=4) (by decide +kernel)).cover
def z386 : Cubes := (q76xInput.drop 237)
theorem z386Ok : Cover pMidFive .post 31 z386 :=
  (q76xDone.slice (offset:=237) (m:=31) (by decide +kernel)).apply (z382Ok.routeTo (v:=(q76xLeft.drop 237)) (code:=0x01570153014f014b01470143013f002b013b002401070104000e00fd00fc012f012e00f3012c0003012700f20124012200eb00a400e700e400e100de00a7) (by decide +kernel) (by decide +kernel)) (z382Ok.routeTo (v:=(q76xRight.drop 237)) (code:=0x015901550151014d0149014501410031013d002e01080105000f00ff00fe013000f800f7012d0128012a012900c4012300ec000000e800e500e200df00dc) (by decide +kernel) (by decide +kernel))
def z387 : Cubes := (q84xInput.drop 246)
theorem z387Ok : Cover pMidFive .post 67 z387 :=
  (q84xDone.slice (offset:=246) (m:=67) (by decide +kernel)).apply (z382Ok.routeTo (v:=(q84xLeft.drop 246)) (code:=0x00930091011f00840082011c00750073011900660064011600570055011300480046011000390037010d00270025010900d801060018013800d600160015010300d3010200d0000c000a01340131000800fb00f400ca0126000100f000ef00c300ee00c100bf00bb00b900ea00b500b300e600b000ae00e300ac00ab00e000dd00db00da00d9) (by decide +kernel) (by decide +kernel)) (z382Ok.routeTo (v:=(q84xRight.drop 246)) (code:=0x00940092008e00850083007f007600740070006700650061005800560052004900470043003a00380034002800260021001c013a001a013900d7001700d50010013700d200d10136000b013501320009000500cb012b00f10002012500c500a100c200ed00c000bc00ba00b800b600b400b200b100af00ad00a3009e00aa00a800a600a500a2) (by decide +kernel) (by decide +kernel))
def z388 : Cubes := (q93xInput.drop 366)
theorem z388Ok : Cover pMidFive .post 75 z388 :=
  (q93xDone.slice (offset:=366) (m:=75) (by decide +kernel)).apply (z382Ok.routeTo (v:=(q93xLeft.drop 366)) (code:=0x009b01580121009701560120008f008c0154011e00880152011d0080007d0150011b0079014e011a0071006e014c0118006a014a01170062005f01480115005b014601140053005001440112004c01420111004400410140010f003d013e010e00350032013c010c002c010b010a0022001f001d00190013001100d4010000cf00cd000600f900cc00f500c800c600bd00b700e900a9) (by decide +kernel) (by decide +kernel)) (z382Ok.routeTo (v:=(q93xRight.drop 366)) (code:=0x009c009a00990098009600950090008d008b008a0089008700860081007e007c007b007a007800770072006f006d006c006b0069006800630060005e005d005c005a005900540051004f004e004d004b004a004500420040003f003e003c003b003600330030002f002d002a002900230020001e001b00140012000d0101013300ce000700fa000400f600c900c700be00a0009f009d) (by decide +kernel) (by decide +kernel))
def z389 : Cubes := z383.append 60 z384
theorem z389Ok : Cover pMidFive .post 63 z389 :=
  z383Ok.append z384Ok
def z390 : Cubes := z385.append 4 z386
theorem z390Ok : Cover pMidFive .post 35 z390 :=
  z385Ok.append z386Ok
def z391 : Cubes := z387.append 67 z388
theorem z391Ok : Cover pMidFive .post 142 z391 :=
  z387Ok.append z388Ok
def z392 : Cubes := z389.append 63 z390
theorem z392Ok : Cover pMidFive .post 98 z392 :=
  z389Ok.append z390Ok
def z393 : Cubes := z392.append 98 z391
theorem z393Ok : Cover pMidFive .post 240 z393 :=
  z392Ok.append z391Ok
def z394 : Cubes := (q57xInput.drop 216)
theorem z394Ok : Cover pMidFive .post 9 z394 :=
  (q57xDone.slice (a:=216) (m:=9) (by decide +kernel)).cover
def z395 : Cubes := (q58xInput.drop 46)
theorem z395Ok : Cover pMidFive .post 4 z395 :=
  (q58xDone.slice (a:=46) (m:=4) (by decide +kernel)).cover
def z396 : Cubes := (q59xInput.drop 55)
theorem z396Ok : Cover pMidFive .post 1 z396 :=
  (q59xDone.slice (a:=55) (m:=1) (by decide +kernel)).cover
def z397 : Cubes := (q76xInput.drop 268)
theorem z397Ok : Cover pMidFive .post 46 z397 :=
  (q76xDone.slice (offset:=268) (m:=46) (by decide +kernel)).apply (z393Ok.routeTo (v:=(q76xLeft.drop 268)) (code:=0x00ec00eb00ea00e500e400e300de00dd00dc00d700d600d500d000cf00ce00c900c800c700c200c100c000bb00ba00b900b5008a008900560088000000b000af007e007d00ac00ab007900740071004900a60041006d006a0067003c) (by decide +kernel) (by decide +kernel)) (z393Ok.routeTo (v:=(q76xRight.drop 268)) (code:=0x00ef00ee00ed00e800e700e600e100e000df00da00d900d800d300d200d100cc00cb00ca00c500c400c300be00bd00bc000400b60057008c008b0055007f00b100810080005200ad005000760072007300a70048006e006b006800a5) (by decide +kernel) (by decide +kernel))
def z398 : Cubes := (q84xInput.drop 313)
theorem z398Ok : Cover pMidFive .post 59 z398 :=
  (q84xDone.slice (offset:=313) (m:=59) (by decide +kernel)).apply (z393Ok.routeTo (v:=(q84xLeft.drop 313)) (code:=0x003900610037003500a2003200600030002e009f002b005f00290027009c0024005e002200200099001d005d001b001900960016005c001400120093000f005b000d000b009000080006008d00b7000300010085007c007b007a00aa004c007700a9004a00a8006f006c006900660065006400630062) (by decide +kernel) (by decide +kernel)) (z393Ok.routeTo (v:=(q84xRight.drop 313)) (code:=0x003b003a0038003600e9003400330031002f00e2002d002c002a002800db002600250023002100d4001f001e001c001a00cd001800170015001300c600110010000e000c00bf0058000700b8000500b4000200b300ae0051004f004e004d00780042003e003d0070004700460045004400430040003f) (by decide +kernel) (by decide +kernel))
def z399 : Cubes := (q93xInput.drop 441)
theorem z399Ok : Cover pMidFive .post 15 z399 :=
  (q93xDone.slice (offset:=441) (m:=15) (by decide +kernel)).apply (z393Ok.routeTo (v:=(q93xLeft.drop 441)) (code:=0x00a300a0009d009a009700940091005a0059008e00860084008200530075) (by decide +kernel) (by decide +kernel)) (z393Ok.routeTo (v:=(q93xRight.drop 441)) (code:=0x00a400a1009e009b009800950092000a0009008f008700b200830054004b) (by decide +kernel) (by decide +kernel))
def z400 : Cubes := z394.append 9 z395
theorem z400Ok : Cover pMidFive .post 13 z400 :=
  z394Ok.append z395Ok
def z401 : Cubes := z396.append 1 z397
theorem z401Ok : Cover pMidFive .post 47 z401 :=
  z396Ok.append z397Ok
def z402 : Cubes := z398.append 59 z399
theorem z402Ok : Cover pMidFive .post 74 z402 :=
  z398Ok.append z399Ok
def z403 : Cubes := z400.append 13 z401
theorem z403Ok : Cover pMidFive .post 60 z403 :=
  z400Ok.append z401Ok
def z404 : Cubes := z403.append 60 z402
theorem z404Ok : Cover pMidFive .post 134 z404 :=
  z403Ok.append z402Ok
def z405 : Cubes := (q57xInput.drop 225)
theorem z405Ok : Cover pMidFive .post 6 z405 :=
  (q57xDone.slice (a:=225) (m:=6) (by decide +kernel)).cover
def z406 : Cubes := (q58xInput.drop 50)
theorem z406Ok : Cover pMidFive .post 5 z406 :=
  (q58xDone.slice (a:=50) (m:=5) (by decide +kernel)).cover
def z407 : Cubes := (q59xInput.drop 56)
theorem z407Ok : Cover pMidFive .post 1 z407 :=
  (q59xDone.slice (a:=56) (m:=1) (by decide +kernel)).cover
def z408 : Cubes := (q63xInput.drop 0)
theorem z408Ok : Cover pMidFive .post 9 z408 :=
  (q63xDone.slice (a:=0) (m:=9) (by decide +kernel)).cover
def z409 : Cubes := (q76xInput.drop 314)
theorem z409Ok : Cover pMidFive .post 6 z409 :=
  (q76xDone.slice (offset:=314) (m:=6) (by decide +kernel)).apply (z404Ok.routeTo (v:=(q76xLeft.drop 314)) (code:=0x004900480077004400150012) (by decide +kernel) (by decide +kernel)) (z404Ok.routeTo (v:=(q76xRight.drop 314)) (code:=0x004a004b0046004500160013) (by decide +kernel) (by decide +kernel))
def z410 : Cubes := (q84xInput.drop 372)
theorem z410Ok : Cover pMidFive .post 43 z410 :=
  (q84xDone.slice (offset:=372) (m:=43) (by decide +kernel)).apply (z404Ok.routeTo (v:=(q84xLeft.drop 372)) (code:=0x0039007400720036006f006d0033006a0068003000650063002d0060005e002a005b0059002700560054007d0024005300510050004f004d001e00790078001b004c001800470043004200410040003f003e003d003c) (by decide +kernel) (by decide +kernel)) (z404Ok.routeTo (v:=(q84xRight.drop 372)) (code:=0x003a0085007300370084006e003400830069003100820064002e0081005f002b0080005a0028007f0055007e0025007c0052000c007b004e000b007a001d001c001a00190017001400110010000f000e000a0009000d) (by decide +kernel) (by decide +kernel))
def z411 : Cubes := (q93xInput.drop 456)
theorem z411Ok : Cover pMidFive .post 18 z411 :=
  (q93xDone.slice (offset:=456) (m:=18) (by decide +kernel)).apply (z404Ok.routeTo (v:=(q93xLeft.drop 456)) (code:=0x003b0075003800700035006b00320066002f0061002c005c00290057002600230021001f) (by decide +kernel) (by decide +kernel)) (z404Ok.routeTo (v:=(q93xRight.drop 456)) (code:=0x00080076000700710006006c00050067000400620003005d000200580001000000220020) (by decide +kernel) (by decide +kernel))
def z412 : Cubes := z405.append 6 z406
theorem z412Ok : Cover pMidFive .post 11 z412 :=
  z405Ok.append z406Ok
def z413 : Cubes := z407.append 1 z408
theorem z413Ok : Cover pMidFive .post 10 z413 :=
  z407Ok.append z408Ok
def z414 : Cubes := z409.append 6 z410
theorem z414Ok : Cover pMidFive .post 49 z414 :=
  z409Ok.append z410Ok
def z415 : Cubes := z412.append 11 z413
theorem z415Ok : Cover pMidFive .post 21 z415 :=
  z412Ok.append z413Ok
def z416 : Cubes := z414.append 49 z411
theorem z416Ok : Cover pMidFive .post 67 z416 :=
  z414Ok.append z411Ok
def z417 : Cubes := z415.append 21 z416
theorem z417Ok : Cover pMidFive .post 88 z417 :=
  z415Ok.append z416Ok
def z418 : Cubes := (q57xInput.drop 231)
theorem z418Ok : Cover pMidFive .post 3 z418 :=
  (q57xDone.slice (a:=231) (m:=3) (by decide +kernel)).cover
def z419 : Cubes := (q58xInput.drop 55)
theorem z419Ok : Cover pMidFive .post 2 z419 :=
  (q58xDone.slice (a:=55) (m:=2) (by decide +kernel)).cover
def z420 : Cubes := (q63xInput.drop 9)
theorem z420Ok : Cover pMidFive .post 3 z420 :=
  (q63xDone.slice (a:=9) (m:=3) (by decide +kernel)).cover
def z421 : Cubes := (q76xInput.drop 320)
theorem z421Ok : Cover pMidFive .post 6 z421 :=
  (q76xDone.slice (offset:=320) (m:=6) (by decide +kernel)).apply (z417Ok.routeTo (v:=(q76xLeft.drop 320)) (code:=0x0001000b0027001a0017001c) (by decide +kernel) (by decide +kernel)) (z417Ok.routeTo (v:=(q76xRight.drop 320)) (code:=0x00290000002800240018001d) (by decide +kernel) (by decide +kernel))
def z422 : Cubes := (q84xInput.drop 415)
theorem z422Ok : Cover pMidFive .post 35 z422 :=
  (q84xDone.slice (offset:=415) (m:=35) (by decide +kernel)).apply (z417Ok.routeTo (v:=(q84xLeft.drop 415)) (code:=0x0057004500430055004200400053003f003d0051003c003a004f00390037004d00360034004b003300310049002f002d00480046002a00250023002200210020001f001e001b) (by decide +kernel) (by decide +kernel)) (z417Ok.routeTo (v:=(q84xRight.drop 415)) (code:=0x001200560044000f00540041000e0052003e000d0050003b000c004e00380005004c00350004004a003200030030002e000a0047002b00260019001600150009000800070006) (by decide +kernel) (by decide +kernel))
def z423 : Cubes := (q93xInput.drop 474)
theorem z423Ok : Cover pMidFive .post 3 z423 :=
  (q93xDone.slice (offset:=474) (m:=3) (by decide +kernel)).apply (z417Ok.routeTo (v:=(q93xLeft.drop 474)) (code:=0x00130010002c) (by decide +kernel) (by decide +kernel)) (z417Ok.routeTo (v:=(q93xRight.drop 474)) (code:=0x001400110002) (by decide +kernel) (by decide +kernel))
def z424 : Cubes := z418.append 3 z419
theorem z424Ok : Cover pMidFive .post 5 z424 :=
  z418Ok.append z419Ok
def z425 : Cubes := z420.append 3 z421
theorem z425Ok : Cover pMidFive .post 9 z425 :=
  z420Ok.append z421Ok
def z426 : Cubes := z422.append 35 z423
theorem z426Ok : Cover pMidFive .post 38 z426 :=
  z422Ok.append z423Ok
def z427 : Cubes := z424.append 5 z425
theorem z427Ok : Cover pMidFive .post 14 z427 :=
  z424Ok.append z425Ok
def z428 : Cubes := z427.append 14 z426
theorem z428Ok : Cover pMidFive .post 52 z428 :=
  z427Ok.append z426Ok
def z429 : Cubes := (q58xInput.drop 57)
theorem z429Ok : Cover pMidFive .post 6 z429 :=
  (q58xDone.slice (a:=57) (m:=6) (by decide +kernel)).cover
def z430 : Cubes := (q76xInput.drop 326)
theorem z430Ok : Cover pMidFive .post 4 z430 :=
  (q76xDone.slice (offset:=326) (m:=4) (by decide +kernel)).apply (z428Ok.routeTo (v:=(q76xLeft.drop 326)) (code:=0x0018000c0011000f) (by decide +kernel) (by decide +kernel)) (z428Ok.routeTo (v:=(q76xRight.drop 326)) (code:=0x0031000d00120010) (by decide +kernel) (by decide +kernel))
def z431 : Cubes := (q84xInput.drop 450)
theorem z431Ok : Cover pMidFive .post 22 z431 :=
  (q84xDone.slice (offset:=450) (m:=22) (by decide +kernel)).apply (z428Ok.routeTo (v:=(q84xLeft.drop 450)) (code:=0x0030002e002d002b002a002800270025002400220021001f001e001c001b001900160015001400130008000e) (by decide +kernel) (by decide +kernel)) (z428Ok.routeTo (v:=(q84xRight.drop 450)) (code:=0x0033002f0032002c000700290006002600050023000200200001001d0000001a0017000b000a000900040003) (by decide +kernel) (by decide +kernel))
def z432 : Cubes := z429.append 6 z430
theorem z432Ok : Cover pMidFive .post 10 z432 :=
  z429Ok.append z430Ok
def z433 : Cubes := z432.append 10 z431
theorem z433Ok : Cover pMidFive .post 32 z433 :=
  z432Ok.append z431Ok
def z434 : Cubes := (q58xInput.drop 63)
theorem z434Ok : Cover pMidFive .post 11 z434 :=
  (q58xDone.slice (a:=63) (m:=11) (by decide +kernel)).cover
def z435 : Cubes := (q63xInput.drop 12)
theorem z435Ok : Cover pMidFive .post 5 z435 :=
  (q63xDone.slice (a:=12) (m:=5) (by decide +kernel)).cover
def z436 : Cubes := (q84xInput.drop 472)
theorem z436Ok : Cover pMidFive .post 16 z436 :=
  (q84xDone.slice (offset:=472) (m:=16) (by decide +kernel)).apply (z433Ok.routeTo (v:=(q84xLeft.drop 472)) (code:=0x001e001c001a00180016001400120010000f000e000d000c00070006000b000a) (by decide +kernel) (by decide +kernel)) (z433Ok.routeTo (v:=(q84xRight.drop 472)) (code:=0x001f001d001b0019001700150013001100090008000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z437 : Cubes := z434.append 11 z435
theorem z437Ok : Cover pMidFive .post 16 z437 :=
  z434Ok.append z435Ok
def z438 : Cubes := z437.append 16 z436
theorem z438Ok : Cover pMidFive .post 32 z438 :=
  z437Ok.append z436Ok
def z439 : Cubes := (q58xInput.drop 74)
theorem z439Ok : Cover pMidFive .post 11 z439 :=
  (q58xDone.slice (a:=74) (m:=11) (by decide +kernel)).cover
def z440 : Cubes := (q62xInput.drop 0)
theorem z440Ok : Cover pMidFive .post 5 z440 :=
  (q62xDone.slice (a:=0) (m:=5) (by decide +kernel)).cover
def z441 : Cubes := (q84xInput.drop 488)
theorem z441Ok : Cover pMidFive .post 16 z441 :=
  (q84xDone.slice (offset:=488) (m:=16) (by decide +kernel)).apply (z438Ok.routeTo (v:=(q84xLeft.drop 488)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z438Ok.routeTo (v:=(q84xRight.drop 488)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z442 : Cubes := z439.append 11 z440
theorem z442Ok : Cover pMidFive .post 16 z442 :=
  z439Ok.append z440Ok
def z443 : Cubes := z442.append 16 z441
theorem z443Ok : Cover pMidFive .post 32 z443 :=
  z442Ok.append z441Ok
def z444 : Cubes := (q58xInput.drop 85)
theorem z444Ok : Cover pMidFive .post 11 z444 :=
  (q58xDone.slice (a:=85) (m:=11) (by decide +kernel)).cover
def z445 : Cubes := (q62xInput.drop 5)
theorem z445Ok : Cover pMidFive .post 5 z445 :=
  (q62xDone.slice (a:=5) (m:=5) (by decide +kernel)).cover
def z446 : Cubes := (q84xInput.drop 504)
theorem z446Ok : Cover pMidFive .post 8 z446 :=
  (q84xDone.slice (offset:=504) (m:=8) (by decide +kernel)).apply (z443Ok.routeTo (v:=(q84xLeft.drop 504)) (code:=0x00170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z443Ok.routeTo (v:=(q84xRight.drop 504)) (code:=0x00070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z447 : Cubes := (q85xInput.drop 0)
theorem z447Ok : Cover pMidFive .post 8 z447 :=
  (q85xDone.slice (offset:=0) (m:=8) (by decide +kernel)).apply (z443Ok.routeTo (v:=(q85xLeft.drop 0)) (code:=0x001f001e001d001c001b001a00190018) (by decide +kernel) (by decide +kernel)) (z443Ok.routeTo (v:=(q85xRight.drop 0)) (code:=0x000f000e000d000c000b000a00090008) (by decide +kernel) (by decide +kernel))
def z448 : Cubes := z444.append 11 z445
theorem z448Ok : Cover pMidFive .post 16 z448 :=
  z444Ok.append z445Ok
def z449 : Cubes := z446.append 8 z447
theorem z449Ok : Cover pMidFive .post 16 z449 :=
  z446Ok.append z447Ok
def z450 : Cubes := z448.append 16 z449
theorem z450Ok : Cover pMidFive .post 32 z450 :=
  z448Ok.append z449Ok
def z451 : Cubes := (q58xInput.drop 96)
theorem z451Ok : Cover pMidFive .post 11 z451 :=
  (q58xDone.slice (a:=96) (m:=11) (by decide +kernel)).cover
def z452 : Cubes := (q62xInput.drop 10)
theorem z452Ok : Cover pMidFive .post 5 z452 :=
  (q62xDone.slice (a:=10) (m:=5) (by decide +kernel)).cover
def z453 : Cubes := (q85xInput.drop 8)
theorem z453Ok : Cover pMidFive .post 16 z453 :=
  (q85xDone.slice (offset:=8) (m:=16) (by decide +kernel)).apply (z450Ok.routeTo (v:=(q85xLeft.drop 8)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z450Ok.routeTo (v:=(q85xRight.drop 8)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z454 : Cubes := z451.append 11 z452
theorem z454Ok : Cover pMidFive .post 16 z454 :=
  z451Ok.append z452Ok
def z455 : Cubes := z454.append 16 z453
theorem z455Ok : Cover pMidFive .post 32 z455 :=
  z454Ok.append z453Ok
def z456 : Cubes := (q58xInput.drop 107)
theorem z456Ok : Cover pMidFive .post 11 z456 :=
  (q58xDone.slice (a:=107) (m:=11) (by decide +kernel)).cover
def z457 : Cubes := (q62xInput.drop 15)
theorem z457Ok : Cover pMidFive .post 5 z457 :=
  (q62xDone.slice (a:=15) (m:=5) (by decide +kernel)).cover
def z458 : Cubes := (q85xInput.drop 24)
theorem z458Ok : Cover pMidFive .post 16 z458 :=
  (q85xDone.slice (offset:=24) (m:=16) (by decide +kernel)).apply (z455Ok.routeTo (v:=(q85xLeft.drop 24)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z455Ok.routeTo (v:=(q85xRight.drop 24)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z459 : Cubes := z456.append 11 z457
theorem z459Ok : Cover pMidFive .post 16 z459 :=
  z456Ok.append z457Ok
def z460 : Cubes := z459.append 16 z458
theorem z460Ok : Cover pMidFive .post 32 z460 :=
  z459Ok.append z458Ok
def z461 : Cubes := (q85xInput.drop 40)
theorem z461Ok : Cover pMidFive .post 16 z461 :=
  (q85xDone.slice (offset:=40) (m:=16) (by decide +kernel)).apply (z460Ok.routeTo (v:=(q85xLeft.drop 40)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z460Ok.routeTo (v:=(q85xRight.drop 40)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z462 : Cubes := (q76xInput.drop 330)
theorem z462Ok : Cover pMidFive .post 8 z462 :=
  (q76xDone.slice (offset:=330) (m:=8) (by decide +kernel)).apply (z461Ok.routeTo (v:=(q76xLeft.drop 330)) (code:=0x000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z461Ok.routeTo (v:=(q76xRight.drop 330)) (code:=0x000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z463 : Cubes := (q76xInput.drop 338)
theorem z463Ok : Cover pMidFive .post 4 z463 :=
  (q76xDone.slice (offset:=338) (m:=4) (by decide +kernel)).apply (z462Ok.routeTo (v:=(q76xLeft.drop 338)) (code:=0x0006000400020000) (by decide +kernel) (by decide +kernel)) (z462Ok.routeTo (v:=(q76xRight.drop 338)) (code:=0x0007000500030001) (by decide +kernel) (by decide +kernel))
def z464 : Cubes := (q76xInput.drop 342)
theorem z464Ok : Cover pMidFive .post 2 z464 :=
  (q76xDone.slice (offset:=342) (m:=2) (by decide +kernel)).apply (z463Ok.routeTo (v:=(q76xLeft.drop 342)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z463Ok.routeTo (v:=(q76xRight.drop 342)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z465 : Cubes := (q76xInput.drop 344)
theorem z465Ok : Cover pMidFive .post 1 z465 :=
  (q76xDone.slice (offset:=344) (m:=1) (by decide +kernel)).apply (z464Ok.routeTo (v:=(q76xLeft.drop 344)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z464Ok.routeTo (v:=(q76xRight.drop 344)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
theorem complete : Certified pMidFive .post (start pMidFive .post) :=
  z465Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenFivePost
