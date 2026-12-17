import FreeOrder.FullInfo.MidNinePost.B0001
import FreeOrder.FullInfo.MidNinePost.B0002
import FreeOrder.FullInfo.MidNinePost.B0003
import FreeOrder.FullInfo.MidNinePost.B0004
import FreeOrder.FullInfo.MidNinePost.B0005
import FreeOrder.FullInfo.MidNinePost.B0006
import FreeOrder.FullInfo.MidNinePost.B0007
import FreeOrder.FullInfo.MidNinePost.B0008
import FreeOrder.FullInfo.MidNinePost.B0009
import FreeOrder.FullInfo.MidNinePost.B0010
import FreeOrder.FullInfo.MidNinePost.B0011
import FreeOrder.FullInfo.MidNinePost.B0012
import FreeOrder.FullInfo.MidNinePost.B0013
import FreeOrder.FullInfo.MidNinePost.B0014
import FreeOrder.FullInfo.MidNinePost.B0015
import FreeOrder.FullInfo.MidNinePost.B0016
import FreeOrder.FullInfo.MidNinePost.B0017
import FreeOrder.FullInfo.MidNinePost.B0018
import FreeOrder.FullInfo.MidNinePost.B0019
import FreeOrder.FullInfo.MidNinePost.B0020
import FreeOrder.FullInfo.MidNinePost.B0021
import FreeOrder.FullInfo.MidNinePost.B0022
import FreeOrder.FullInfo.MidNinePost.B0023
import FreeOrder.FullInfo.MidNinePost.B0024
import FreeOrder.FullInfo.MidNinePost.B0025
import FreeOrder.FullInfo.MidNinePost.B0026
import FreeOrder.FullInfo.MidNinePost.B0027
import FreeOrder.FullInfo.MidNinePost.B0028
import FreeOrder.FullInfo.MidNinePost.B0029
import FreeOrder.FullInfo.MidNinePost.B0030
import FreeOrder.FullInfo.MidNinePost.B0031
import FreeOrder.FullInfo.MidNinePost.B0032
import FreeOrder.FullInfo.MidNinePost.B0033
import FreeOrder.FullInfo.MidNinePost.B0034
import FreeOrder.FullInfo.MidNinePost.B0035
import FreeOrder.FullInfo.MidNinePost.B0036
import FreeOrder.FullInfo.MidNinePost.B0037
import FreeOrder.FullInfo.MidNinePost.B0038
import FreeOrder.FullInfo.MidNinePost.B0039
import FreeOrder.FullInfo.MidNinePost.B0040
import FreeOrder.FullInfo.MidNinePost.B0041
import FreeOrder.FullInfo.MidNinePost.B0042
import FreeOrder.FullInfo.MidNinePost.B0043
import FreeOrder.FullInfo.MidNinePost.B0044
import FreeOrder.FullInfo.MidNinePost.B0045
import FreeOrder.FullInfo.MidNinePost.B0046
import FreeOrder.FullInfo.MidNinePost.B0047
import FreeOrder.FullInfo.MidNinePost.B0048
import FreeOrder.FullInfo.MidNinePost.B0049
import FreeOrder.FullInfo.MidNinePost.B0050
import FreeOrder.FullInfo.MidNinePost.B0051
import FreeOrder.FullInfo.MidNinePost.B0052
import FreeOrder.FullInfo.MidNinePost.B0053
import FreeOrder.FullInfo.MidNinePost.B0054
import FreeOrder.FullInfo.MidNinePost.B0055
import FreeOrder.FullInfo.MidNinePost.B0056
import FreeOrder.FullInfo.MidNinePost.B0057
import FreeOrder.FullInfo.MidNinePost.B0058
import FreeOrder.FullInfo.MidNinePost.B0059
import FreeOrder.FullInfo.MidNinePost.B0060
import FreeOrder.FullInfo.MidNinePost.B0061
import FreeOrder.FullInfo.MidNinePost.B0062
import FreeOrder.FullInfo.MidNinePost.B0063
import FreeOrder.FullInfo.MidNinePost.B0064
import FreeOrder.FullInfo.MidNinePost.B0065
import FreeOrder.FullInfo.MidNinePost.B0066
import FreeOrder.FullInfo.MidNinePost.B0067
import FreeOrder.FullInfo.MidNinePost.B0068
import FreeOrder.FullInfo.MidNinePost.B0069
import FreeOrder.FullInfo.MidNinePost.B0070
import FreeOrder.FullInfo.MidNinePost.B0071
import FreeOrder.FullInfo.MidNinePost.B0072
import FreeOrder.FullInfo.MidNinePost.B0073
import FreeOrder.FullInfo.MidNinePost.B0074
import FreeOrder.FullInfo.MidNinePost.B0075
import FreeOrder.FullInfo.MidNinePost.B0076
import FreeOrder.FullInfo.MidNinePost.B0077
import FreeOrder.FullInfo.MidNinePost.B0078
import FreeOrder.FullInfo.MidNinePost.B0079
import FreeOrder.FullInfo.MidNinePost.B0080
import FreeOrder.FullInfo.MidNinePost.B0081
import FreeOrder.FullInfo.MidNinePost.B0082
import FreeOrder.FullInfo.MidNinePost.B0083
import FreeOrder.FullInfo.MidNinePost.B0084
import FreeOrder.FullInfo.MidNinePost.B0085
import FreeOrder.FullInfo.MidNinePost.B0086
import FreeOrder.FullInfo.MidNinePost.B0087
import FreeOrder.FullInfo.MidNinePost.B0088
import FreeOrder.FullInfo.MidNinePost.B0089
import FreeOrder.FullInfo.MidNinePost.B0090
import FreeOrder.FullInfo.MidNinePost.B0091
import FreeOrder.FullInfo.MidNinePost.B0092
import FreeOrder.FullInfo.MidNinePost.B0093
import FreeOrder.FullInfo.MidNinePost.B0094
import FreeOrder.FullInfo.MidNinePost.B0095
import FreeOrder.FullInfo.MidNinePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidNinePost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q27xInput.drop 0)
theorem z1Ok : Solved pMidNine .post 62 40 z1 :=
  (q27xDone.slice (a:=0) (m:=40) (by decide +kernel)).of_first
def z2 : Cubes := (q27xInput.drop 40)
theorem z2Ok : Solved pMidNine .post 63 94 z2 :=
  (q27xDone.slice (a:=40) (m:=94) (by decide +kernel)).of_first
def z3 : Cubes := (q81xInput.drop 0)
theorem z3Ok : Solved pMidNine .post 63 20 z3 :=
  (q81xDone.slice (offset:=0) (m:=20) (by decide +kernel)).apply (z1Ok.routeTo (v:=(q81xLeft.drop 0)) (code:=0x0026002400220020001e001c001a00180016001400120010000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z1Ok.routeTo (v:=(q81xRight.drop 0)) (code:=0x0027002500230021001f001d001b00190017001500130011000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z4 : Cubes := z2.append 94 z3
theorem z4Ok : Solved pMidNine .post 63 114 z4 :=
  z2Ok.append z3Ok
def z5 : Cubes := (q1xInput.drop 0)
theorem z5Ok : Solved pMidNine .post 64 8 z5 :=
  (q1xDone.slice (a:=0) (m:=8) (by decide +kernel)).of_first
def z6 : Cubes := (q27xInput.drop 134)
theorem z6Ok : Solved pMidNine .post 64 90 z6 :=
  (q27xDone.slice (a:=134) (m:=90) (by decide +kernel)).of_first
def z7 : Cubes := (q28xInput.drop 0)
theorem z7Ok : Solved pMidNine .post 64 103 z7 :=
  (q28xDone.slice (a:=0) (m:=103) (by decide +kernel)).of_first
def z8 : Cubes := (q66xInput.drop 0)
theorem z8Ok : Solved pMidNine .post 64 57 z8 :=
  (q66xDone.slice (offset:=0) (m:=57) (by decide +kernel)).apply (z4Ok.routeTo (v:=(q66xLeft.drop 0)) (code:=0x00560055005300520051004f004d004c004b004900710046004400420040003e003c003b0070006f00370035006d006b003300320068006600310030002e0063002b0061005f00290027005e002400220020001e001c001a00180016001400120010000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z4Ok.routeTo (v:=(q66xRight.drop 0)) (code:=0x005d005c0054005b005a0050004e00590058004a00480047004500430041003f003d0057003a003900380036006e006c0034006a0069006700650064002f002d002c00620060002a00280026002500230021001f001d001b00190017001500130011000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z9 : Cubes := z5.append 8 z6
theorem z9Ok : Solved pMidNine .post 64 98 z9 :=
  z5Ok.append z6Ok
def z10 : Cubes := z7.append 103 z8
theorem z10Ok : Solved pMidNine .post 64 160 z10 :=
  z7Ok.append z8Ok
def z11 : Cubes := z9.append 98 z10
theorem z11Ok : Solved pMidNine .post 64 258 z11 :=
  z9Ok.append z10Ok
def z12 : Cubes := (q1xInput.drop 8)
theorem z12Ok : Solved pMidNine .post 65 11 z12 :=
  (q1xDone.slice (a:=8) (m:=11) (by decide +kernel)).of_first
def z13 : Cubes := (q28xInput.drop 103)
theorem z13Ok : Solved pMidNine .post 65 108 z13 :=
  (q28xDone.slice (a:=103) (m:=108) (by decide +kernel)).of_first
def z14 : Cubes := (q51xInput.drop 0)
theorem z14Ok : Solved pMidNine .post 65 129 z14 :=
  (q51xDone.slice (offset:=0) (m:=129) (by decide +kernel)).apply (z11Ok.routeTo (v:=(q51xLeft.drop 0)) (code:=0x00c400c300c200c100a700a600a500a400a300a200a100a0009f009e009d009c009b004c004b004a004901010100004800ff004700460045004400fe00fd00fc00fb00fa00f900f800f700f600f50043004200f400f300f200f100f0004100ef00ee0040003f00ed00ec00eb00ea00e900e800e700e600e500e400e3003e003d003c00e200e100e000df00de00dd00dc00db003b003a003900da00d900d800d700d600d500d40038003700d300d200360035003400d100d000cf0033003200290028002700ce00cd00cc00cb00260025002400ca00c90023002200210020001f001e001d001c0018001500140013001200040010000f000e000c000b000a00090008) (by decide +kernel) (by decide +kernel)) (z11Ok.routeTo (v:=(q51xRight.drop 0)) (code:=0x00c800c700c600c500c000bf00be00bd00bc00bb00ba00b900b800b700b600b500ac00b400b3009a009900b200b100980097009600950094009300b000af0092009100ae00ad0090008f008e008d008c008b008a00890088008700ab00aa0086008500a900a800840083008200810080007f007e007d007c007b007a0079007800770076007500740073007200710070006f006e006d006c006b006900680065006400610060005d005c005b005a0059005800570056005500520051004e006a0067006600630062005f005e00310030002f005400530050004f002e002d002c002b004d002a001b001a0019001700160007000600110005000d0003000200010000) (by decide +kernel) (by decide +kernel))
def z15 : Cubes := z12.append 11 z13
theorem z15Ok : Solved pMidNine .post 65 119 z15 :=
  z12Ok.append z13Ok
def z16 : Cubes := z15.append 119 z14
theorem z16Ok : Solved pMidNine .post 65 248 z16 :=
  z15Ok.append z14Ok
def z17 : Cubes := (q1xInput.drop 19)
theorem z17Ok : Solved pMidNine .post 66 32 z17 :=
  (q1xDone.slice (a:=19) (m:=32) (by decide +kernel)).of_first
def z18 : Cubes := (q28xInput.drop 211)
theorem z18Ok : Solved pMidNine .post 66 13 z18 :=
  (q28xDone.slice (a:=211) (m:=13) (by decide +kernel)).of_first
def z19 : Cubes := (q29xInput.drop 0)
theorem z19Ok : Solved pMidNine .post 66 133 z19 :=
  (q29xDone.slice (a:=0) (m:=133) (by decide +kernel)).of_first
def z20 : Cubes := (q81xInput.drop 20)
theorem z20Ok : Solved pMidNine .post 66 124 z20 :=
  (q81xDone.slice (offset:=20) (m:=124) (by decide +kernel)).apply (z16Ok.routeTo (v:=(q81xLeft.drop 20)) (code:=0x007500730071006f006d006b006900f700f50066006400f40061005f005d005b00f200f000ee00ec005900ea005700e80056005400e500e300e100df00de005100dc00db00d900d700d500d300d100cf00cd00cb00c900c700c500c300c100bf00bd00bb004e00b9004c00b700b500b300b100af004a00ad00ab00a900a700a5004800a300a10046009f009c009a0044009800960041009400920091008f003e008d008b0089003c0087003a003800360084003400320083003100810030002f002d002b0029002700250023000a007f007e00080007001d001b00060005007d00040015007a00130079000300100002000e0001000c0000) (by decide +kernel) (by decide +kernel)) (z16Ok.routeTo (v:=(q81xRight.drop 20)) (code:=0x0076007400720070006e006c006a006800f600670065006300620060005e005c00f300f100ef00ed005a00eb005800e900e7005500e600e400e200e00053005200dd005000da00d800d600d400d200d000ce00cc00ca00c800c600c400c200c000be00bc004f00ba004d00b800b600b400b200b0004b00ae00ac00aa00a800a6004900a400a2004700a0009d009b00450043009700420095009300400090003f008e008c008a003d0088003b009e003700990035003300860082008500390080002e002c002a0028002600240022002100200009001f001e001c001a00190018007c0017007b00140012007800110077000f0016000d000b) (by decide +kernel) (by decide +kernel))
def z21 : Cubes := z17.append 32 z18
theorem z21Ok : Solved pMidNine .post 66 45 z21 :=
  z17Ok.append z18Ok
def z22 : Cubes := z19.append 133 z20
theorem z22Ok : Solved pMidNine .post 66 257 z22 :=
  z19Ok.append z20Ok
def z23 : Cubes := z21.append 45 z22
theorem z23Ok : Solved pMidNine .post 66 302 z23 :=
  z21Ok.append z22Ok
def z24 : Cubes := (q1xInput.drop 51)
theorem z24Ok : Solved pMidNine .post 67 55 z24 :=
  (q1xDone.slice (a:=51) (m:=55) (by decide +kernel)).of_first
def z25 : Cubes := (q29xInput.drop 133)
theorem z25Ok : Solved pMidNine .post 67 91 z25 :=
  (q29xDone.slice (a:=133) (m:=91) (by decide +kernel)).of_first
def z26 : Cubes := q30xInput
theorem z26Ok : Solved pMidNine .post 67 224 z26 :=
  q30xDone.of_first
def z27 : Cubes := (q31xInput.drop 0)
theorem z27Ok : Solved pMidNine .post 67 1 z27 :=
  (q31xDone.slice (a:=0) (m:=1) (by decide +kernel)).of_first
def z28 : Cubes := (q51xInput.drop 129)
theorem z28Ok : Solved pMidNine .post 67 1 z28 :=
  (q51xDone.slice (offset:=129) (m:=1) (by decide +kernel)).apply (z23Ok.routeTo (v:=(q51xLeft.drop 129)) (code:=0x001e) (by decide +kernel) (by decide +kernel)) (z23Ok.routeTo (v:=(q51xRight.drop 129)) (code:=0x001f) (by decide +kernel) (by decide +kernel))
def z29 : Cubes := (q66xInput.drop 57)
theorem z29Ok : Solved pMidNine .post 67 150 z29 :=
  (q66xDone.slice (offset:=57) (m:=150) (by decide +kernel)).apply (z23Ok.routeTo (v:=(q66xLeft.drop 57)) (code:=0x00b000ae00ac00aa00a800a600a400a200a0012d009d012b012a012901270125009900970123012100950094011f011e011c011a0090008e0118011601150114008a008801120110010e010c010a0108010601040102010000fe00fc00fa00f800f600f400ed008300eb00e900820081008000e6007e00e500e4007c007b00e200e1007a00de007800dd00dc00da00d800760074007200d700d6006e00d200d100cf00cd006a006800cc006700ca00c80066006400620060005e005c005a00580057005500540052005100c6004f004e00c3004d00c100c0004c004a00490047004600450044000e0043004200be0040003e003d003c00bd003b00ba00b900b800390038003700b50035003300310030002f00b3002d002b002a002900270026000300250023002200210020) (by decide +kernel) (by decide +kernel)) (z23Ok.routeTo (v:=(q66xRight.drop 57)) (code:=0x00b100af00ad00ab00a900a700a500a300a1009f009e012c009c009b01280126009a0098012401220096012000930092011d011b0091008f01190117008d008c008b008901130111010f010d010b0109010701050103010100ff00fd00fb00f900f700f50085008400ec00ea0087008600f300f2007f00f100f0007d00e300ef00ee00e000df007900e800e700db00d900770075007300710070006f00d500d400d000ce006b006900d3006d00cb00c9006c006500630061005f005d005b0059001d0056001c005300c7001b001a0019001800c2001700160015004b00140013001200110010000f005000c500c40041003f004800bf000d00bc00bb000b000a003a00b700b60009003600340032000800b40007002e002c00b20006002800050004000c0024000200010000) (by decide +kernel) (by decide +kernel))
def z30 : Cubes := z24.append 55 z25
theorem z30Ok : Solved pMidNine .post 67 146 z30 :=
  z24Ok.append z25Ok
def z31 : Cubes := z26.append 224 z27
theorem z31Ok : Solved pMidNine .post 67 225 z31 :=
  z26Ok.append z27Ok
def z32 : Cubes := z28.append 1 z29
theorem z32Ok : Solved pMidNine .post 67 151 z32 :=
  z28Ok.append z29Ok
def z33 : Cubes := z30.append 146 z31
theorem z33Ok : Solved pMidNine .post 67 371 z33 :=
  z30Ok.append z31Ok
def z34 : Cubes := z33.append 371 z32
theorem z34Ok : Solved pMidNine .post 67 522 z34 :=
  z33Ok.append z32Ok
def z35 : Cubes := (q1xInput.drop 106)
theorem z35Ok : Solved pMidNine .post 68 89 z35 :=
  (q1xDone.slice (a:=106) (m:=89) (by decide +kernel)).of_first
def z36 : Cubes := (q31xInput.drop 1)
theorem z36Ok : Solved pMidNine .post 68 223 z36 :=
  (q31xDone.slice (a:=1) (m:=223) (by decide +kernel)).of_first
def z37 : Cubes := (q32xInput.drop 0)
theorem z37Ok : Solved pMidNine .post 68 17 z37 :=
  (q32xDone.slice (a:=0) (m:=17) (by decide +kernel)).of_first
def z38 : Cubes := (q51xInput.drop 130)
theorem z38Ok : Solved pMidNine .post 68 126 z38 :=
  (q51xDone.slice (offset:=130) (m:=126) (by decide +kernel)).apply (z34Ok.routeTo (v:=(q51xLeft.drop 130)) (code:=0x01b801b701b601b501b401b301b201b100b001b001af01ae01ad01ac01ab00af01aa00ae00ad00ac00ab00aa00a9009e009d009c009b009a009900980097009600950094009300920091002f00880086008501a30084008301a20082008101a1008001a0019f019e007c007b007a0079007800770076019a00750074007301990198006f006e006d006c006b006a00690068006700660065006400610060005f0191005e005d005c005b005a00590058018101800055017f0009017e017d017c0054005300520051017b017a0179004c0174004b004a00040049004800470046004500440043004100400000003f003d003c003b003a003900380037) (by decide +kernel) (by decide +kernel)) (z34Ok.routeTo (v:=(q51xRight.drop 130)) (code:=0x00c200c100c000cc00cb00bf00be00ca00c900bd00bc00bb00ba00b900b800c800b700b600b500b400b300b200b100a800a700a600a500a400a300a200a100a0009f00340033003200310030002701a90022002101a801a70020008701a6001f01a501a4001e001d0026007f001c001b007e019d001a0019007d019c019b001800170025002400720016001500710197001400230012001100100063019501940193006201920190018f007001960013018e000f018d018c000e018b018a000d00570189018801870186000c000b0178000800500177000701760175004f0006004e004d0005004200030002000100560185018401830182000a003e) (by decide +kernel) (by decide +kernel))
def z39 : Cubes := (q52xInput.drop 0)
theorem z39Ok : Solved pMidNine .post 68 126 z39 :=
  (q52xDone.slice (offset:=0) (m:=126) (by decide +kernel)).apply (z34Ok.routeTo (v:=(q52xLeft.drop 0)) (code:=0x015f015e015d015c015b015a0159015801570156015502090154015302080207015202060151013f013e013d013c013b02050204020302020201020001ff01fe01fd01fc01fb01fa012e012d01f901f8012c012b01f701f601f501f4012a01290126012501f301f201f101f001ef01ee01ed01ec0113011201eb01ea011101e901e80110010f01e701e601e501e401e301e201e101e001df01de01dd01dc01db01da01d901d801d701d601d501d401d301d200e101d101d000e001cf01ce01cd01cc01cb01ca01c901c801c700df00de00dd01c601c501c401c301c201c101c000da00d900d701bf00c701be01bd00c601bc00c500c401bb01ba01b9) (by decide +kernel) (by decide +kernel)) (z34Ok.routeTo (v:=(q52xRight.drop 0)) (code:=0x017201710170016f016e016d016c016b016a01690168016701660165016401630162016101600150014f014e014d014c014b014a0149014801470146014501440143014201410140013a0139013801370136013501340133013201310130012f0128012701240123012201210120011f011e011d011c011b011a011901180117011601150114010e010d010c010b010a010901080107010601050104010301020101010000ff00f600f500f400f300fe00fd00f000fc00fb00ef00ee00fa00f900ed00ec00f800f700eb00ea00e900e800e700e600f200f100e500e400e300e200dc00db003500d600d500d400d300d200d100d000cf00ce00cd00c3) (by decide +kernel) (by decide +kernel))
def z40 : Cubes := (q66xInput.drop 207)
theorem z40Ok : Solved pMidNine .post 68 9 z40 :=
  (q66xDone.slice (offset:=207) (m:=9) (by decide +kernel)).apply (z34Ok.routeTo (v:=(q66xLeft.drop 207)) (code:=0x00d80090008f008e008d008c008b008a0089) (by decide +kernel) (by decide +kernel)) (z34Ok.routeTo (v:=(q66xRight.drop 207)) (code:=0x0036002e002d002b002a002900280173002c) (by decide +kernel) (by decide +kernel))
def z41 : Cubes := z35.append 89 z36
theorem z41Ok : Solved pMidNine .post 68 312 z41 :=
  z35Ok.append z36Ok
def z42 : Cubes := z37.append 17 z38
theorem z42Ok : Solved pMidNine .post 68 143 z42 :=
  z37Ok.append z38Ok
def z43 : Cubes := z39.append 126 z40
theorem z43Ok : Solved pMidNine .post 68 135 z43 :=
  z39Ok.append z40Ok
def z44 : Cubes := z41.append 312 z42
theorem z44Ok : Solved pMidNine .post 68 455 z44 :=
  z41Ok.append z42Ok
def z45 : Cubes := z44.append 455 z43
theorem z45Ok : Solved pMidNine .post 68 590 z45 :=
  z44Ok.append z43Ok
def z46 : Cubes := (q1xInput.drop 195)
theorem z46Ok : Solved pMidNine .post 69 29 z46 :=
  (q1xDone.slice (a:=195) (m:=29) (by decide +kernel)).of_first
def z47 : Cubes := (q2xInput.drop 0)
theorem z47Ok : Solved pMidNine .post 69 81 z47 :=
  (q2xDone.slice (a:=0) (m:=81) (by decide +kernel)).of_first
def z48 : Cubes := (q32xInput.drop 17)
theorem z48Ok : Solved pMidNine .post 69 207 z48 :=
  (q32xDone.slice (a:=17) (m:=207) (by decide +kernel)).of_first
def z49 : Cubes := (q33xInput.drop 0)
theorem z49Ok : Solved pMidNine .post 69 64 z49 :=
  (q33xDone.slice (a:=0) (m:=64) (by decide +kernel)).of_first
def z50 : Cubes := (q52xInput.drop 126)
theorem z50Ok : Solved pMidNine .post 69 10 z50 :=
  (q52xDone.slice (offset:=126) (m:=10) (by decide +kernel)).apply (z45Ok.routeTo (v:=(q52xLeft.drop 126)) (code:=0x01270126012501240123004f010d010c010b024d) (by decide +kernel) (by decide +kernel)) (z45Ok.routeTo (v:=(q52xRight.drop 126)) (code:=0x005500540053005200510050004d004c004b004a) (by decide +kernel) (by decide +kernel))
def z51 : Cubes := (q66xInput.drop 216)
theorem z51Ok : Solved pMidNine .post 69 40 z51 :=
  (q66xDone.slice (offset:=216) (m:=40) (by decide +kernel)).apply (z45Ok.routeTo (v:=(q66xLeft.drop 216)) (code:=0x01a500ed00ec00ea00e900e800e701a300e500e400e300e200d901a1003900d800d700d600d500d400d200d100d000cf003000cd00cc00cb00ca00c900c800c600c500c400c300c200c100c000bf0095) (by decide +kernel) (by decide +kernel)) (z45Ok.routeTo (v:=(q66xRight.drop 216)) (code:=0x00450044004300eb01a400410040003f004200e601a2003e003b003a003d0038003c00370036003500d3003400330032003100ce002c002b002f002e002d00c7002800270026002a002900250024001a) (by decide +kernel) (by decide +kernel))
def z52 : Cubes := (q67xInput.drop 0)
theorem z52Ok : Solved pMidNine .post 69 14 z52 :=
  (q67xDone.slice (offset:=0) (m:=14) (by decide +kernel)).apply (z45Ok.routeTo (v:=(q67xLeft.drop 0)) (code:=0x0148005602140213011f011d011b01190110010f010e010a01090108) (by decide +kernel) (by decide +kernel)) (z45Ok.routeTo (v:=(q67xRight.drop 0)) (code:=0x00580057012201210120011e011c011a004e0049004801d200470046) (by decide +kernel) (by decide +kernel))
def z53 : Cubes := (q81xInput.drop 144)
theorem z53Ok : Solved pMidNine .post 69 112 z53 :=
  (q81xDone.slice (offset:=144) (m:=112) (by decide +kernel)).apply (z45Ok.routeTo (v:=(q81xLeft.drop 144)) (code:=0x002000b9024900b700b5024800b2024700af001f001e02460245001d001b019f019d019c00a7019a019800190195019300180191018f018e0016018c0015018a01880186018400a2018200a00014017f0013017d0011009d0010009b017a000f000e0097000d00930178009101760174008f008d0172008b008901710086016f008400820080016d016b000c0168000b0166016401620160015e015c007d000a015901580009015500080152007a000700780006007600050073000400020070006e014e006c014c014a006a0068014900650061005f005d005b005a00590000) (by decide +kernel) (by decide +kernel)) (z45Ok.routeTo (v:=(q81xRight.drop 144)) (code:=0x002100ba024a00b800b600b400b300b100b000ae00ad00ac00ab01a0001c00aa019e00a900a8019b0199019701960194019200a6019000a50017018d018b00a401890187018500a3018300a101810180017e009f0012009e017c009c017b009a009900980096009401790092017701750090008e0173008c008a008800870170008500830081016e016c016a01690167007f016501630161015f015d007e015b015a007c0157015601540153007b015100790150007700750074007200030071006f014f006d014d014b006b00690067006600620060005e005c006400630001) (by decide +kernel) (by decide +kernel))
def z54 : Cubes := (q82xInput.drop 0)
theorem z54Ok : Solved pMidNine .post 69 119 z54 :=
  (q82xDone.slice (offset:=0) (m:=119) (by decide +kernel)).apply (z45Ok.routeTo (v:=(q82xLeft.drop 0)) (code:=0x01460144013f013d013c013b0243024101390137023f023d023b023901350237023501340232013302310130022f022d022b02290227022502230221012e021f012c021d021b02190217012a021501280211020f020d020b020902070118020401160202020001fe01fc01fa01f801f601f401f201f001ee01ec01eb01e901e7011301e501e301e101df01dd01db01d901d701d5011101d3010601d001ce010501cb01030102010001c801c601c401c201c001be01bc01ba01b800ff01b500fd00fc01b201b001ae01ac01aa00f800f600f401a801a600f100ef00e100e000de00dd00db00da002300bd002200bb) (by decide +kernel) (by decide +kernel)) (z45Ok.routeTo (v:=(q82xRight.drop 0)) (code:=0x014701450143013e0142014102440242013a01380240023e023c023a013602380236023402330140013201310230022e022c022a0228022602240222012f0220012d021e021c021a0218012b0216012902120210020e020c020a02080206020501170203020101ff01fd01fb01f901f701f501f301f101ef01ed011501ea01e8011401e601e401e201e001de01dc01da01d801d6011201d4010701d101cf01cd01cc010401ca010101c901c701c501c301c101bf01bd01bb01b901b701b600fe01b401b301b101af01ad01ab00f900f700f501a901a700f200f000fb00fa00df00f300dc00ee024c00be024b00bc) (by decide +kernel) (by decide +kernel))
def z55 : Cubes := z46.append 29 z47
theorem z55Ok : Solved pMidNine .post 69 110 z55 :=
  z46Ok.append z47Ok
def z56 : Cubes := z48.append 207 z49
theorem z56Ok : Solved pMidNine .post 69 271 z56 :=
  z48Ok.append z49Ok
def z57 : Cubes := z50.append 10 z51
theorem z57Ok : Solved pMidNine .post 69 50 z57 :=
  z50Ok.append z51Ok
def z58 : Cubes := z52.append 14 z53
theorem z58Ok : Solved pMidNine .post 69 126 z58 :=
  z52Ok.append z53Ok
def z59 : Cubes := z55.append 110 z56
theorem z59Ok : Solved pMidNine .post 69 381 z59 :=
  z55Ok.append z56Ok
def z60 : Cubes := z57.append 50 z58
theorem z60Ok : Solved pMidNine .post 69 176 z60 :=
  z57Ok.append z58Ok
def z61 : Cubes := z59.append 381 z60
theorem z61Ok : Solved pMidNine .post 69 557 z61 :=
  z59Ok.append z60Ok
def z62 : Cubes := z61.append 557 z54
theorem z62Ok : Solved pMidNine .post 69 676 z62 :=
  z61Ok.append z54Ok
def z63 : Cubes := (q2xInput.drop 81)
theorem z63Ok : Solved pMidNine .post 70 143 z63 :=
  (q2xDone.slice (a:=81) (m:=143) (by decide +kernel)).of_first
def z64 : Cubes := (q3xInput.drop 0)
theorem z64Ok : Solved pMidNine .post 70 59 z64 :=
  (q3xDone.slice (a:=0) (m:=59) (by decide +kernel)).of_first
def z65 : Cubes := (q33xInput.drop 64)
theorem z65Ok : Solved pMidNine .post 70 160 z65 :=
  (q33xDone.slice (a:=64) (m:=160) (by decide +kernel)).of_first
def z66 : Cubes := q34xInput
theorem z66Ok : Solved pMidNine .post 70 224 z66 :=
  q34xDone.of_first
def z67 : Cubes := (q35xInput.drop 0)
theorem z67Ok : Solved pMidNine .post 70 138 z67 :=
  (q35xDone.slice (a:=0) (m:=138) (by decide +kernel)).of_first
def z68 : Cubes := (q52xInput.drop 136)
theorem z68Ok : Solved pMidNine .post 70 23 z68 :=
  (q52xDone.slice (offset:=136) (m:=23) (by decide +kernel)).apply (z62Ok.routeTo (v:=(q52xLeft.drop 136)) (code:=0x00f100f0022f022e00ee00ed00ec00eb022900ea00360228022700d000cf00ce022000cd00cc00ca00c900c800c4) (by decide +kernel) (by decide +kernel)) (z62Ok.routeTo (v:=(q52xRight.drop 136)) (code:=0x0048003e003d003c0047004600ef003a0039022d0038022c003700f2023000d2003b022100d1022b022a00cb00c7) (by decide +kernel) (by decide +kernel))
def z69 : Cubes := (q67xInput.drop 14)
theorem z69Ok : Solved pMidNine .post 70 242 z69 :=
  (q67xDone.slice (offset:=14) (m:=242) (by decide +kernel)).apply (z62Ok.routeTo (v:=(q67xLeft.drop 14)) (code:=0x015d015a02a102a0029e029c029b029a0298029602950155029302910154028e028c028a0288028601520150014f02830281027f014d014b014a027c0148027a02780276027402720270026e026c026a0268026602640261025f025b013f013e013d02590258013a013902570130012e0255025302510250012b024e024b0249024502430240023f023e023a0239012a012901280126012501220121012001190236011601140233023201110110010c010b0108010701050104010300fd005300fa00f900f8004d00f6004b00f500f400f300e900e800e600e500e4022500e200e1022400df00de00dc00db022200da00d900d7002d00d600d500d400d300c600c500c3021e021d021c002200c1021a021802160215021400c00211020f020e0209020802060203020200bd00bc01ff01fe00ba00b901fc00b700b600b400b3001600b100b000af01f701f500ad00ac01f300aa01f200a900a801f001ef00a600a501ed00a400a200a100a0009f009e009d009c009b001201e801e601e501e001de01dd01db01d901d8000a01d601d401d301d001cf009700950093009201ce0090008e008d01cd008b01cc01cb0089008801c901c801c601c400860085008400830082007f007e007d007c007b0079007700760075000201be0074007300720070006e) (by decide +kernel) (by decide +kernel)) (z62Ok.routeTo (v:=(q67xRight.drop 14)) (code:=0x0160015f015c015b029f029d015901580299029701570156029402920290028f028d028b02890287015301510285028402820280014e014c027e027d0149027b02790277027502730271026f026d026b02690267026502620260025c01400263025e025d025a013c013b01320131012f025602540252012d012c024f024c024a02460244024d0248024702420241023d023c023b02380237012701240123011a01180117011502350234011301120231010f010e010d010a010901060059005400510050004f0052004e004c004a0049003f0045004400e702260035003400e3003300320043004200dd00310030002f002e00410040002c002b002a002900e0022300d80023021f0028002700c2021b02190217002100260213021202100020020a001f001e0025002400be02010200001c00bb01fd001b01fa001900b5001800170015001401f901f801f600bf020d020c00ab020b01f102070205020400a701ee001d01ec00a301eb01ea00b801fb001a00ae01f4001301e901e7000d001101df001001dc01da000b000f01d701d50009000700060098009600940005000e0091008f000401e4008c01e301e2008a01ca01e1000c01c701c5008701c301c201c101c0009a009901d201d10008007a007800810080000301bf01bd000100000071006f) (by decide +kernel) (by decide +kernel))
def z70 : Cubes := (q68xInput.drop 0)
theorem z70Ok : Solved pMidNine .post 70 16 z70 :=
  (q68xDone.slice (offset:=0) (m:=16) (by decide +kernel)).apply (z62Ok.routeTo (v:=(q68xLeft.drop 0)) (code:=0x0176017401730170016e016d02a3016b016a016801660069016401630162015e) (by decide +kernel) (by decide +kernel)) (z62Ok.routeTo (v:=(q68xRight.drop 0)) (code:=0x0179017801770175016f01720171016c02a201690167006d0165006b006a0161) (by decide +kernel) (by decide +kernel))
def z71 : Cubes := (q82xInput.drop 119)
theorem z71Ok : Solved pMidNine .post 70 57 z71 :=
  (q82xDone.slice (offset:=119) (m:=57) (by decide +kernel)).apply (z62Ok.routeTo (v:=(q82xLeft.drop 119)) (code:=0x017b01bc006c01860068014501830181014301b901b701b5014101b4006601b30135017f017d013301b0006501ae0063006201ad006101ab01a901a7005f01a601a501a301a1005e005d005c019c005b019a019801960195005a0194005801910057018f018d0056018b005500f701880187) (by decide +kernel) (by decide +kernel)) (z62Ok.routeTo (v:=(q82xRight.drop 119)) (code:=0x017c017a01bb01470185014601840182014401ba01b801b6014201380067013701360180017e013401b101b201af0064011f011e01ac011d01aa01a80060011c011b01a401a201a0019f019e019d019b0102019901970101010000ff01930192019000fe018e018c00fc018a00fb018900b2) (by decide +kernel) (by decide +kernel))
def z72 : Cubes := z63.append 143 z64
theorem z72Ok : Solved pMidNine .post 70 202 z72 :=
  z63Ok.append z64Ok
def z73 : Cubes := z65.append 160 z66
theorem z73Ok : Solved pMidNine .post 70 384 z73 :=
  z65Ok.append z66Ok
def z74 : Cubes := z67.append 138 z68
theorem z74Ok : Solved pMidNine .post 70 161 z74 :=
  z67Ok.append z68Ok
def z75 : Cubes := z69.append 242 z70
theorem z75Ok : Solved pMidNine .post 70 258 z75 :=
  z69Ok.append z70Ok
def z76 : Cubes := z72.append 202 z73
theorem z76Ok : Solved pMidNine .post 70 586 z76 :=
  z72Ok.append z73Ok
def z77 : Cubes := z74.append 161 z75
theorem z77Ok : Solved pMidNine .post 70 419 z77 :=
  z74Ok.append z75Ok
def z78 : Cubes := z76.append 586 z77
theorem z78Ok : Solved pMidNine .post 70 1005 z78 :=
  z76Ok.append z77Ok
def z79 : Cubes := z78.append 1005 z71
theorem z79Ok : Solved pMidNine .post 70 1062 z79 :=
  z78Ok.append z71Ok
def z80 : Cubes := (q3xInput.drop 59)
theorem z80Ok : Solved pMidNine .post 71 165 z80 :=
  (q3xDone.slice (a:=59) (m:=165) (by decide +kernel)).of_first
def z81 : Cubes := (q4xInput.drop 0)
theorem z81Ok : Solved pMidNine .post 71 29 z81 :=
  (q4xDone.slice (a:=0) (m:=29) (by decide +kernel)).of_first
def z82 : Cubes := (q35xInput.drop 138)
theorem z82Ok : Solved pMidNine .post 71 86 z82 :=
  (q35xDone.slice (a:=138) (m:=86) (by decide +kernel)).of_first
def z83 : Cubes := q36xInput
theorem z83Ok : Solved pMidNine .post 71 224 z83 :=
  q36xDone.of_first
def z84 : Cubes := (q37xInput.drop 0)
theorem z84Ok : Solved pMidNine .post 71 117 z84 :=
  (q37xDone.slice (a:=0) (m:=117) (by decide +kernel)).of_first
def z85 : Cubes := (q52xInput.drop 159)
theorem z85Ok : Solved pMidNine .post 71 97 z85 :=
  (q52xDone.slice (offset:=159) (m:=97) (by decide +kernel)).apply (z79Ok.routeTo (v:=(q52xLeft.drop 159)) (code:=0x01240123012201200336011f03350334011e033303320331011b011a0329032801190118011703270116011201110110010f010d010c010b010a01090108010501040103010000ff00fe00fd00fc031d031c031b031a031903180313031203110310030f030e00fb00fa00f800f702ff02fe02fd02fc02fb00f200f100f000ef00ee00ed00ec00eb00ea00e700e600e500e400e302f302f200e200e100e000df00de00dd00db02ed000100d900d600d500d400d300d200d100d000cf00ce00cb00ca) (by decide +kernel) (by decide +kernel)) (z79Ok.routeTo (v:=(q52xRight.drop 159)) (code:=0x00170125000b035603550121035403530339033803520337011d0330032f032e011c032d032c032b032a0115032603250324012a0129033b033a000d010e0107032303220102010101140113010603210320000a031f031e0009031700080316031503140007030d000600f900040309030703060303030202fa02f902f802f702f6030c030b030a000503080305030400e900e80301030002f502f400f600f500f400f300dc02f10003000002f002ef02ec02eb02ee000200d800d700da00cd00cc) (by decide +kernel) (by decide +kernel))
def z86 : Cubes := q53xInput
theorem z86Ok : Solved pMidNine .post 71 256 z86 :=
  q53xDone.apply (z79Ok.routeTo (v:=q53xLeft) (code:=0x03b003af03ae03ad03ac03ab03aa021f021e03a903a8021d0097021c021b021a021902180215021402130412041102120211020f03a703a603a50209020803a403a303a203a103a0039f039e039d039c039b039a03990398039703960395039403930392039101ee01ed0390038f038e008b040f040e01ec01eb01ea01e9040d01e7040a04090408040701e601e501e401e301e101e001df040501de040401dd038d01da038c038b038a01ce01cd038903880387038601c601c5038503840383038201be01bd0381038001b701b6037f01b501b401b301b201b101b00403007901af040201ac01ab01aa040101a803fd03fc03fb01a701a601a501a401a201a101a003fa019f019e019d019c019a03f903f6019903f5019803f403f303f2019701960195019301920191037e0190018e018d018c018b018a01890188037c03ef03ee0053018601850184018301810180017f017e017c017b017a01790378017801770171037701700376016f016e0375016c016b016a003a016901660164016300370374015d036d036c036b0029015b015a036503640025015601550154035f00220152001f01510150014f014e014c01440143035d035c013f013e013d035b013c013b013a013901360135012e012d035100150350034f034e034d03490348034703460345034400120340033f012c012b033e033d033c000c012801270126) (by decide +kernel) (by decide +kernel)) (z79Ok.routeTo (v:=q53xRight) (code:=0x02290226022c022b022802270225022402230222022102200098009e009d00960095009402170418041700930092021604160210020e020d020c020b020a020702060205020402030202020001ff01fc01fb020101fe01fd01fa01f901f801f701f601f501f401f301f201f101f001ef0090008a00890084008f008e008d008c04100088008700860085007e00830082008101e8040c040b008001e2007f040601dc01db01d901d801d501d401d101d701d601d301d201d001cf01cc01cb01ca01c901c801c701c401c301bc01bb01c201c101c001bf01ba01b901b8007b007a007d007c01ae00760075007404000072007100700078007701ad007301a903ff03fe006f01a3006900680067006e006d006c03f8006b03f700610060005f006a00660065019b0064006300620194018f03f103f0005d005e037d005a00590058005700560052005c005b0051018203790050004f0187037b037a00550054017d004e00430042004100400049003f003e0048016d003d0047003c01670165003b0038003603730372002c002b002a036a036900280027002601590363036200240023003500340153035e00210020001e03710370036f036e015c03680367036601580157036103600138013701410140001d001c0359035803570016001b001a034c034b034a00140013035a001903430342034100110010001803ed000f000e) (by decide +kernel) (by decide +kernel))
def z87 : Cubes := (q54xInput.drop 0)
theorem z87Ok : Solved pMidNine .post 71 132 z87 :=
  (q54xDone.slice (offset:=0) (m:=132) (by decide +kernel)).apply (z79Ok.routeTo (v:=(q54xLeft.drop 0)) (code:=0x00c802d300c402d202d102d002cf02ce02cd02c602c502c402c102c002bf02bd02bc02bb042500b700b602b902b802b7042402b602ab02aa02a902a802a702a102a003ec03eb03ea029a0299029803e9029703e803e703e603e503e40292029103e303e2028e028d0423028c028b00ac0289028803e003df028703de02860285027c027b03dd03dc03db02740273027203da03d903d803d703d603d503d403d303d203d103d003cf03ce03cd03cc03cb03ca03c903c803c703c603c503c403c30256025503c203c103c003bf0254025303be0251025000a0024b0242041d041c023c041b023b041a023a0419023903bd03bc03bb03ba03b903b803b703b603b503b403b303b203b1) (by decide +kernel) (by decide +kernel)) (z79Ok.routeTo (v:=(q54xRight.drop 0)) (code:=0x00c900c700c600c500c300c200c100c000bf02cc02cb02ca02c902c802c702c302c202be00be00bd00bc00bb00ba00b900b802ba02b502b402b302b202b102b002af02ae02ad02ac02a6029f02a502a4029e029d02a302a2029c029b02960295029402930290028f00b500b400b300b200b100b000af00ae028a00ad03e100ab02840283028202810280027f027e027d027a02790271027002780277026f026e02760275026d026c026b026a0269026802670266026502640263026202610260025f025e025d025c025a0259025b0258025700aa00a900a800a1024702460241024502400244023f0243023e023d023802370236023502340233023202310230022f022e022d022a) (by decide +kernel) (by decide +kernel))
def z88 : Cubes := (q68xInput.drop 16)
theorem z88Ok : Solved pMidNine .post 71 46 z88 :=
  (q68xDone.slice (offset:=16) (m:=46) (by decide +kernel)).apply (z79Ok.routeTo (v:=(q68xLeft.drop 16)) (code:=0x04220421024f024e024d0420009f024a02490248041504140413009101760175017401730172004401680161016002e902e802e7015f02e402e302e202e0014d014a014902db02d90147014602d702d601340133013201310130012f) (by decide +kernel) (by decide +kernel)) (z79Ok.routeTo (v:=(q68xRight.drop 16)) (code:=0x00a300a2025200a700a600a500a4024c041f041e009c009b009a0099004d004c004b004a004600450039016202ea00320031003002e602e5002f002e002d0033014b02dd02dc02da015e02e102df02de014802d8014502d5014202d4) (by decide +kernel) (by decide +kernel))
def z89 : Cubes := z80.append 165 z81
theorem z89Ok : Solved pMidNine .post 71 194 z89 :=
  z80Ok.append z81Ok
def z90 : Cubes := z82.append 86 z83
theorem z90Ok : Solved pMidNine .post 71 310 z90 :=
  z82Ok.append z83Ok
def z91 : Cubes := z84.append 117 z85
theorem z91Ok : Solved pMidNine .post 71 214 z91 :=
  z84Ok.append z85Ok
def z92 : Cubes := z86.append 256 z87
theorem z92Ok : Solved pMidNine .post 71 388 z92 :=
  z86Ok.append z87Ok
def z93 : Cubes := z89.append 194 z90
theorem z93Ok : Solved pMidNine .post 71 504 z93 :=
  z89Ok.append z90Ok
def z94 : Cubes := z91.append 214 z92
theorem z94Ok : Solved pMidNine .post 71 602 z94 :=
  z91Ok.append z92Ok
def z95 : Cubes := z93.append 504 z94
theorem z95Ok : Solved pMidNine .post 71 1106 z95 :=
  z93Ok.append z94Ok
def z96 : Cubes := z95.append 1106 z88
theorem z96Ok : Solved pMidNine .post 71 1152 z96 :=
  z95Ok.append z88Ok
def z97 : Cubes := (q4xInput.drop 29)
theorem z97Ok : Solved pMidNine .post 72 139 z97 :=
  (q4xDone.slice (a:=29) (m:=139) (by decide +kernel)).of_first
def z98 : Cubes := (q37xInput.drop 117)
theorem z98Ok : Solved pMidNine .post 72 107 z98 :=
  (q37xDone.slice (a:=117) (m:=107) (by decide +kernel)).of_first
def z99 : Cubes := q38xInput
theorem z99Ok : Solved pMidNine .post 72 224 z99 :=
  q38xDone.of_first
def z100 : Cubes := (q39xInput.drop 0)
theorem z100Ok : Solved pMidNine .post 72 138 z100 :=
  (q39xDone.slice (a:=0) (m:=138) (by decide +kernel)).of_first
def z101 : Cubes := (q54xInput.drop 132)
theorem z101Ok : Solved pMidNine .post 72 39 z101 :=
  (q54xDone.slice (offset:=132) (m:=39) (by decide +kernel)).apply (z96Ok.routeTo (v:=(q54xLeft.drop 132)) (code:=0x047f047e009c021b021a0478047704760475047404730472019804710470046f0192046e018d018c018b018a018901880179003801770035016a016901680167016601650460001f015f015e015d) (by decide +kernel) (by decide +kernel)) (z96Ok.routeTo (v:=(q54xRight.drop 132)) (code:=0x00a0009f009e047d047c047b047a0479009300920091009000540053005200510050004f01960195004a01940193004900410040003f003e017a046b0039017800370036002a0029016101600020) (by decide +kernel) (by decide +kernel))
def z102 : Cubes := (q68xInput.drop 62)
theorem z102Ok : Solved pMidNine .post 72 161 z102 :=
  (q68xDone.slice (offset:=62) (m:=161) (by decide +kernel)).apply (z96Ok.routeTo (v:=(q68xLeft.drop 62)) (code:=0x026c026b026a026900bc00b9026702660265026402630450044f00b302610260044d044c00af0257025602550254023e043c043b043a0439041d00a6009d022202210220021f021e021d021c03e5021803e402150213021103e203e003de03dc03db020c03c003bf008f02090208020702060205020402030202020103b603b503b401fe01fc01fa01f301f20392008203910390038f038e038d038c038b038a038901ed01ec01eb01ea01e801e701e601e50380037e01e3035f035e035d035c007b01d101d001cf0351035001ce034f034e034d034c01ca01c901c803470346006b03450343006a01b101b0033603350334032e032d032c019c019b019a01990190018f018e017f0315003b017c0312016e016d030e02fc02fb014e014d014c014b014a02d002cf02ce02cd001501270126012501240123012201210120011f0005) (by decide +kernel) (by decide +kernel)) (z96Ok.routeTo (v:=(q68xRight.drop 62)) (code:=0x00c100c000bf00be00bd00bb0268045100ba00b800b700b600b500b40262044e00b200b100b00258044b044a0449043f043e00ad00ac00ab00aa00a900a1009b009a0099022303e803e703e600980219021702160214021203e303e103df03dd02100097009600950094020b03c1020a03be03bd03bc03bb03ba03b903b803b7020001ff01fd01fb008e008d008c008b0395008a008900880394039300870086008501ee03870386038501e90384038303820381037f01e4007e007d00810080007f035b035a03590358007a0357035603550354007901cd01cc034b0077007600750074007300720344034203410340033f0068006700660058005700560055004c0197004b00460045004400430042017b0311003a002c002b0163016202f60022002102d100170016001e001d013102cc02cb001400130130012f00120011000d) (by decide +kernel) (by decide +kernel))
def z103 : Cubes := (q82xInput.drop 176)
theorem z103Ok : Solved pMidNine .post 72 80 z103 :=
  (q82xDone.slice (offset:=176) (m:=80) (by decide +kernel)).apply (z96Ok.routeTo (v:=(q82xLeft.drop 176)) (code:=0x000f000e02a602a5000c02a2000b02a0000a029e029c0009029a00080007029800060296029402920291028f028d028c028a0105010300040101010000fe00030288028600fc02840282028000fb00fa027e00f8027c00f600f500f300f100f000ee00ec027b00e900e700e500e300e1027900020001027602740272027000de00dd00db000000d800d6026d00d400d200d000ce00cc00ca00c800c600c400c2) (by decide +kernel) (by decide +kernel)) (z96Ok.routeTo (v:=(q82xRight.drop 176)) (code:=0x02d902d202c302c202a402a302a102ba029f02b9029d029b02b5029902b002af029702ac0295029302aa0290028e02a8028b0114010402890102011100ff00fd02a70287010c02850283028101090108027f00f9027d00f7010700f400f2010600ef00ed00eb00ea00e800e600e400e2027a027800e0027702750273027100df026f00dc00da00d900d7026e00d500d300d100cf00cd00cb00c900c700c500c3) (by decide +kernel) (by decide +kernel))
def z104 : Cubes := q83xInput
theorem z104Ok : Solved pMidNine .post 72 256 z104 :=
  q83xDone.apply (z96Ok.routeTo (v:=q83xLeft) (code:=0x00a4041b00a304180416041500a20412022f022d022b041002290227040e040c040a0408040604040402040003fe03fc03fa03f803f603f403f203f003ee03ec03eb03e9022403d903d703d403d203cf03cd03ca03c803c603c4020d03b303b103af03ae03ac03aa01f803a903a703a503a403a203a0039f039d039b039a039801f6039601f4008301f0038801e1037c01df01dd037a037801dc037503730371036f036d036b0369036703650363036101db01d901d7007c01d3035201c601c401c201c001be01bc01ba01b80070006f006e034a0348006c01b6006901b4033c01b3033a0338033701ae0064033300620061005f0330005e01ab005c01a9032b01a60329005a032801a3032603240322032001a10059031d019f004d004800470186046c0184031b018203190318003c01800316017d0313017501730310030f016f016b00330031002f002e002d046904670028046404620027030a03080026030503030025030002fe002402fa02f80023015b045e045c0159045a0458015702f402f2015502f002ee015302ec02ea0151014f02e801480146045601440454014204520140013e02e6013c013a013801360134013202e402e202e002de001a02dc02da02d702d5001802d302c902c802c602c402c002be02bd02bb02b802b602b3012a02b10128011d02ad011b02ab011802a901150112010f010d010a0010) (by decide +kernel) (by decide +kernel)) (z96Ok.routeTo (v:=q83xRight) (code:=0x00a5041c041a041904170231041404130230022e022c0411022a0228040f040d040b0409040704050403040103ff03fd03fb03f903f703f503f303f103ef03ed022603ea022503da03d803d503d303d003ce03cb03c9020f03c5020e03d603b203b003d103ad03ab01f903cc03a803a603c703a303a103c3039e039c03c2039901f7039701f5008401f101ef01e2037d01e001de037b037903770376037403720370036e036c036a0368036603640362036001da01d801d601d4035301c701c501c301c101bf01bd01bb01b9007101d5007801d20349006d01b7033e01b5033d01cb033b033901b201af006501ad0063033200600331032f01ac005d01aa01a801a7032a005b01a501a4032703250323032101a2031f031e01a0019e004e019d0187046d0185031c0183031a0191003d01810317017e031401760174017201710170016c003400320030030d030c046a04680466046504630461030b03090307030603040302030102ff02fd016402f902f7015c045f045d015a045b0459015802f502f3015602f102ef015402ed02eb0152015002e901490147045701450455014304530141013f02e7013d013b013901370135013302e502e302e102df001b02dd02db02d802d6001902d402ca012e02c702c502c102bf012d02bc012c02b702b4012b02b20129011e02ae011c011a01190117011601130110010e010b001c) (by decide +kernel) (by decide +kernel))
def z105 : Cubes := (q84xInput.drop 0)
theorem z105Ok : Solved pMidNine .post 72 40 z105 :=
  (q84xDone.slice (offset:=0) (m:=40) (by decide +kernel)).apply (z96Ok.routeTo (v:=(q84xLeft.drop 0)) (code:=0x025e025c025a02520250024d024b024804470246044402440442024100ae043d0438023c023b0239023704370435043304320430042e042d042c042a0428042604240236042204200234041e023200a7) (by decide +kernel) (by decide +kernel)) (z96Ok.routeTo (v:=(q84xRight.drop 0)) (code:=0x025f025d025b02530251024e024c02490448024704450245024302420259023f023d024f024a023a023804460436043404430431042f04410440042b0429042704250240042304210235041f023300a8) (by decide +kernel) (by decide +kernel))
def z106 : Cubes := z97.append 139 z98
theorem z106Ok : Solved pMidNine .post 72 246 z106 :=
  z97Ok.append z98Ok
def z107 : Cubes := z99.append 224 z100
theorem z107Ok : Solved pMidNine .post 72 362 z107 :=
  z99Ok.append z100Ok
def z108 : Cubes := z101.append 39 z102
theorem z108Ok : Solved pMidNine .post 72 200 z108 :=
  z101Ok.append z102Ok
def z109 : Cubes := z103.append 80 z104
theorem z109Ok : Solved pMidNine .post 72 336 z109 :=
  z103Ok.append z104Ok
def z110 : Cubes := z106.append 246 z107
theorem z110Ok : Solved pMidNine .post 72 608 z110 :=
  z106Ok.append z107Ok
def z111 : Cubes := z108.append 200 z109
theorem z111Ok : Solved pMidNine .post 72 536 z111 :=
  z108Ok.append z109Ok
def z112 : Cubes := z110.append 608 z111
theorem z112Ok : Solved pMidNine .post 72 1144 z112 :=
  z110Ok.append z111Ok
def z113 : Cubes := z112.append 1144 z105
theorem z113Ok : Solved pMidNine .post 72 1184 z113 :=
  z112Ok.append z105Ok
def z114 : Cubes := (q4xInput.drop 168)
theorem z114Ok : Solved pMidNine .post 73 56 z114 :=
  (q4xDone.slice (a:=168) (m:=56) (by decide +kernel)).of_first
def z115 : Cubes := (q5xInput.drop 0)
theorem z115Ok : Solved pMidNine .post 73 132 z115 :=
  (q5xDone.slice (a:=0) (m:=132) (by decide +kernel)).of_first
def z116 : Cubes := (q39xInput.drop 138)
theorem z116Ok : Solved pMidNine .post 73 86 z116 :=
  (q39xDone.slice (a:=138) (m:=86) (by decide +kernel)).of_first
def z117 : Cubes := q40xInput
theorem z117Ok : Solved pMidNine .post 73 224 z117 :=
  q40xDone.of_first
def z118 : Cubes := (q41xInput.drop 0)
theorem z118Ok : Solved pMidNine .post 73 220 z118 :=
  (q41xDone.slice (a:=0) (m:=220) (by decide +kernel)).of_first
def z119 : Cubes := (q54xInput.drop 171)
theorem z119Ok : Solved pMidNine .post 73 35 z119 :=
  (q54xDone.slice (offset:=171) (m:=35) (by decide +kernel)).apply (z113Ok.routeTo (v:=(q54xLeft.drop 171)) (code:=0x013803da012903cd03cc03cb03bb03ba03b9011803a903a801060105039d010401030101010000fc00fb00b600b400b3009e009c009b0097009600950094009300920090008b) (by decide +kernel) (by decide +kernel)) (z113Ok.routeTo (v:=(q54xRight.drop 171)) (code:=0x03e703e603db03d50027002603d003cf03ce03be03bd03bc011903ab03aa0107039e011603a500fd010200ba00b900b80329032800a100a300a200a0009a009900980091008c) (by decide +kernel) (by decide +kernel))
def z120 : Cubes := (q68xInput.drop 223)
theorem z120Ok : Solved pMidNine .post 73 33 z120 :=
  (q68xDone.slice (offset:=223) (m:=33) (by decide +kernel)).apply (z113Ok.routeTo (v:=(q68xLeft.drop 223)) (code:=0x00c200c000bf034000bc00bb00b700b5033e00b2033c033a00020336033400b1033300b003320331033000ad00ab00a900a800a7032b032a00a6009f009d008f008d) (by decide +kernel) (by decide +kernel)) (z113Ok.routeTo (v:=(q68xRight.drop 223)) (code:=0x00d000c90346034400c300c100be00bd00070003033f00060005033703350001033d0004033b03390338032c00ac00aa00af00ae032f032e032d00a500a40000008e) (by decide +kernel) (by decide +kernel))
def z121 : Cubes := q69xInput
theorem z121Ok : Solved pMidNine .post 73 256 z121 :=
  q69xDone.apply (z113Ok.routeTo (v:=q69xLeft) (code:=0x04460445044401d201d10443043f043e043d01cd01cc01cb01c901c701c504390438043601c301c201c1006001c001bf043301bb01ba01b901b40430042f042e01ae01ad01ac042a0429042801a801a701a601a401a201a0042404220421019e041e041d019d019901980197041c0057019601950194019201910190018e018a018604190185041604150182018104130180017d017c0053040e040d040c004d017a01790178040b040a0176017504040174017301720171016e016d016c016a016801660164040203fd03fc01630162016103f903f803f703f603f5015f03ee03ec015e015d015b015a0159015701560155015403eb015201510150014f003f014d014c014b0149003203e8002d013c03e503e4013a03df03de0137013603d90134013303d70127012601240123011e011d03d403d203ca03c903c803c403c303c203b503b403b303af03ae03ad011703a703a60114011303a2011203a103a0010e010c010b010a0109010800ff00fe039b039a03990398039403920390038e038d038c0386038403810380037f037e00f300f200f100f000ea037b00e700e600e500e400e100e000df00dd00dc037803760374037203710370036f036803670363036203610360035f035c00d900d800d700d600d500d40357035603530350034e034c034b034a034900ce00cc00ca03480347034500c700c6034100c500c4) (by decide +kernel) (by decide +kernel)) (z113Ok.routeTo (v:=q69xRight) (code:=0x04490448044701d501d401d304420441044001d001cf01ce01ca01c801c6043c043b043a01c4043704350068043400670066005f01be043201b8043101b301b201b101b001af042d042c042b01ab01aa01a901a501a301a104270426042504230420041f019f019c019b019a005e005d005a00590058041b041a0193018f018b018901880187041804170184018304140412017f017e0055040f004f004e005404110052041000510050040704060405017b017704090408016f04030170016b016901670165004c03fe0046004b004a04010400004903ff0048004703f003ef03ed00440043015c03fb03fa016003f403f303f203f10158015300410040004203ea003e014e014a0033002f002e03e90031003003e103e0002c013b03e303e2013903dd03dc013503d8013003d6012801250028002303d30025002403d10022002103c703c603c503c103c003bf03b803b703b6011503a403a303b203b103b0010f010d039f011b011a03ac01110110039c001500190018039503930391038f0397039603870385038b038a0389038800f4037c00fa00f90383038200e8037900f5037d00e200e9037a00de00e3000f000d03750373000c0377000e0369000a036e036d036c036b036a000b035a0359035800db00da00090366036503640351034f034d035e035d035b00cf00cd00cb03550354035200c80343034200d200d1) (by decide +kernel) (by decide +kernel))
def z122 : Cubes := (q70xInput.drop 0)
theorem z122Ok : Solved pMidNine .post 73 106 z122 :=
  (q70xDone.slice (offset:=0) (m:=106) (by decide +kernel)).apply (z113Ok.routeTo (v:=(q70xLeft.drop 0)) (code:=0x025f025e025d008402580257025502490248049f02450244049d0240023f023e023c02390237049a049904960495023604920233023202310230022f022e0490022c022a0229048d048c048b04870486048504830481047f0226047b047a02230222022100760478021f04720470021e021d021c046f046d02190218021402130212046904680467046504630461020e020d020c045d045c045b0208020702060204045704560203020001ff01fe01f401f30452045101f001ef044e044d01ec01eb01ea044a01e801e7006901e201d801d701d6) (by decide +kernel) (by decide +kernel)) (z113Ok.routeTo (v:=(q70xRight.drop 0)) (code:=0x0088008700860085025a02590256024c024b024a02470246049e024302420241023d023a0238049c049b049804970494049302350234007a00790491007c007b022d022b048f048e02280227048a04890488048404820480047e047d047c022502240479007700780474047304710477022004760475021b021a046e021702160215046c046b046a04660464046202110210020f0460045f045e020b020a0209045a04590458020502020201045501f601f50454045301f201f10450044f01ee01ed044c044b01e90071007001e601dc01db01da) (by decide +kernel) (by decide +kernel))
def z123 : Cubes := (q84xInput.drop 40)
theorem z123Ok : Solved pMidNine .post 73 162 z123 :=
  (q84xDone.slice (offset:=40) (m:=162) (by decide +kernel)).apply (z113Ok.routeTo (v:=(q84xLeft.drop 40)) (code:=0x008903260324008303220321031f0081031d031b0080025303180251024f024d007e0316007d031403120310030e030c030a00740073028500720307030403020282028001fa01f802fe02fc02fa02f8006f02f6006d02f502f3006b027e027c006a01e402f101e302ef02ed02ec02ea02e801e101df01dd02e702e501d902e202e0006402de02dc006202da02d8006101bc02d502d302d102cf02cd01b602cc02ca005b005602c702c502c302c002be018c02bb02b902b702b602b402b302b102af02ad004502aa003c02a8003a0279003802770036027500340147014502a6014202730140027002a402a202a1002b026e002a026c00290132029f029d012f026a0268012d02670265012a0121011f029b001f001e001d02620260001b02990297001a00160294001402910012028f028d028a028800f7001000ee00ec0287000800d3) (by decide +kernel) (by decide +kernel)) (z113Ok.routeTo (v:=(q84xRight.drop 40)) (code:=0x008a032703250323025c025b03200082031e031c031a0254031902520250024e007f03170315023b03130311030f030d030b00750309028602840308030503030283028101fb01f902ff02fd02fb02f901fd0306006e030102f4006c027f027d027b01e502f201fc02f002ee030002eb02e901f701e001de02f702e602e402e302e1006502df02dd006302db02d902d701bd02d602d402d202d002ce01b701b502cb005c02c902c802c602c402c102bf018d02bc02c202b802bd02b502ba02b202b002ae02ac02ab003d02a9003b027a00390278003702760035014801460144014302740141027102a702a302a502a00272026d026f026b013f0131029e013e012e0269013d012c0266012b01220120029c002002640263011c0261001c029a02980296001702950293029200130290028e028b028900f800f600ef00ed028c001100eb) (by decide +kernel) (by decide +kernel))
def z124 : Cubes := z114.append 56 z115
theorem z124Ok : Solved pMidNine .post 73 188 z124 :=
  z114Ok.append z115Ok
def z125 : Cubes := z116.append 86 z117
theorem z125Ok : Solved pMidNine .post 73 310 z125 :=
  z116Ok.append z117Ok
def z126 : Cubes := z118.append 220 z119
theorem z126Ok : Solved pMidNine .post 73 255 z126 :=
  z118Ok.append z119Ok
def z127 : Cubes := z120.append 33 z121
theorem z127Ok : Solved pMidNine .post 73 289 z127 :=
  z120Ok.append z121Ok
def z128 : Cubes := z122.append 106 z123
theorem z128Ok : Solved pMidNine .post 73 268 z128 :=
  z122Ok.append z123Ok
def z129 : Cubes := z124.append 188 z125
theorem z129Ok : Solved pMidNine .post 73 498 z129 :=
  z124Ok.append z125Ok
def z130 : Cubes := z126.append 255 z127
theorem z130Ok : Solved pMidNine .post 73 544 z130 :=
  z126Ok.append z127Ok
def z131 : Cubes := z129.append 498 z130
theorem z131Ok : Solved pMidNine .post 73 1042 z131 :=
  z129Ok.append z130Ok
def z132 : Cubes := z131.append 1042 z128
theorem z132Ok : Solved pMidNine .post 73 1310 z132 :=
  z131Ok.append z128Ok
def z133 : Cubes := (q5xInput.drop 132)
theorem z133Ok : Solved pMidNine .post 74 92 z133 :=
  (q5xDone.slice (a:=132) (m:=92) (by decide +kernel)).of_first
def z134 : Cubes := (q6xInput.drop 0)
theorem z134Ok : Solved pMidNine .post 74 60 z134 :=
  (q6xDone.slice (a:=0) (m:=60) (by decide +kernel)).of_first
def z135 : Cubes := (q41xInput.drop 220)
theorem z135Ok : Solved pMidNine .post 74 4 z135 :=
  (q41xDone.slice (a:=220) (m:=4) (by decide +kernel)).of_first
def z136 : Cubes := q42xInput
theorem z136Ok : Solved pMidNine .post 74 224 z136 :=
  q42xDone.of_first
def z137 : Cubes := q43xInput
theorem z137Ok : Solved pMidNine .post 74 224 z137 :=
  q43xDone.of_first
def z138 : Cubes := (q44xInput.drop 0)
theorem z138Ok : Solved pMidNine .post 74 21 z138 :=
  (q44xDone.slice (a:=0) (m:=21) (by decide +kernel)).of_first
def z139 : Cubes := (q54xInput.drop 206)
theorem z139Ok : Solved pMidNine .post 74 50 z139 :=
  (q54xDone.slice (offset:=206) (m:=50) (by decide +kernel)).apply (z132Ok.routeTo (v:=(q54xLeft.drop 206)) (code:=0x03150314011c011b011a011801170116011501140113030b030a010e010d010c010601050104010103090004030803040303030200fe00fd00fc00fa02fc02fb02fa00f800f400f300f202f402f300f100ee00ed00ec00ea00e900e600d700d600d400d3) (by decide +kernel) (by decide +kernel)) (z132Ok.routeTo (v:=(q54xRight.drop 206)) (code:=0x03180317012401230122031303120311011e011d0310030f030e0119030d030c01110110010f0107000600050003030703060305030103000001000202ff02fe02fd00fb02f902f800f902f702f602f500f700f600f500f000ef00eb02f2000002f100d5) (by decide +kernel) (by decide +kernel))
def z140 : Cubes := q55xInput
theorem z140Ok : Solved pMidNine .post 74 256 z140 :=
  q55xDone.apply (z132Ok.routeTo (v:=q55xLeft) (code:=0x01f501f401f303ee03ed03ec01ef01ee01ed03e503e403e303e203e103e003de03dd03dc04cb005603d803d703d603d504c704c601e101e001df04c504c401db01da03d201d901d803d003cf01d001cf03ce03cd01ce01cd03ca03c903c803c701c801c7004803c503c403c304c104c0004601c603c201c503c103c004bf04be04bd01c103b703b601c003b503b401bf01be01bd01bc01bb01b401b301b201af03b201ae01ad01ac01ab03b103b001a703af01a0019f019e019d019c03ae004104bc04bb03a603a503a403a303a203a1019a03a0039f0198039d039c0197039b039a0196019501940190018f0395018e018d018c018b01890187039204ba04b90186038f0185038e04af04ae01820181017d038a0389038803870386038504a704a6002804a104a0049f0176037e037d0175037c037b016e016d016b016a0165016401630378002203770021049504940370036f036e036d036c036b03670366036503610360035f015901580157015201510150014f014e014d0145014403570356048a0489048703510350034f034e0484048301410140034d034c034903480480047f013d013c03430342013b033f013801370136033c01330132012f012e012d012c012b000d03350334000b03330332047d012a03310330032f032b032a0329047c0129000701260125032203210320031c031b031a01210120011f0316) (by decide +kernel) (by decide +kernel)) (z132Ok.routeTo (v:=q55xRight) (code:=0x01f801f701f603f103f003ef01f201f101f003eb03ea03e903e803e703e601e601e503df005a00590058005703db03da04ca0055005401e203d904c904c801de03d401dd03d301dc01d701d601d501d403d101d301d201d103cc03cb01cc01cb01ca01c90053005200510050004f004e004d004c004b03c6004a004904c304c2004703bf03be03bd03bc03bb03ba01c401c303b901c203b801ba01b903b301b801b701b601b501b101b001aa01a901a801a601a501a401a301a201a100450044004300420040003f003e03ad03ac003d003c003b003a03ab03aa003903a903a803a7019b0199039e0399039803970193039601920191018a0188003600350034039403930391039004b804b7018404b00183038d00310030038c038b002f002e002d002c04a904a8002903840383038203810380037f016f037a016c037901690168016600260025002400230020001f037603750374037303720371036a03690368036403630362035e035d035c015d035b035a015c015b015a01470146001b001a048b001900180359035803550354048800160482048103530352034b034a04860485013f013e034503440341034003470346033e033d013a01390135033b0134013101300011033a0010000f0339000e000c0008033803370336032e032d032c047e000a000901280127032503240323031f031e031d0328032703260319) (by decide +kernel) (by decide +kernel))
def z141 : Cubes := (q56xInput.drop 0)
theorem z141Ok : Solved pMidNine .post 74 244 z141 :=
  (q56xDone.slice (offset:=0) (m:=244) (by decide +kernel)).apply (z132Ok.routeTo (v:=(q56xLeft.drop 0)) (code:=0x02cd02cc02cb051d00b602ca00b302c902c8047b047a0479047802c702c602c502c102c002bf02bb02ba02b9051c051b02b602b502b202b102ae02ad02ab02aa02a9051a00a302a605180517009e02a202a102a0029c029b029a02960477047602950294047502910290051505140513028c05120511028b028a0510050f050e04740473047204710470046f046e046d046c027d027c027b050c050b027a0279050a0509046a046904680467046604650464046304620461026d026c008d026b0460045f050805070506045b045a04590269045804570456045504540453045204510450044f044e044d044c044b044a025702560449008505050504044704460445007e0255025404440440043f043e043a04390438024e024d043704360435024b04310430042f042b042a042904270426042502460245007a0243050002420241024004f904f80239023804f704f6023502340422042102310230041e041d041a0419022d041804f404f30067022c04170416022b04ec04eb04e404e304e2022402230222022104e104e004df021d021c021b04110410040f021702160215040b040a040902110210020f04020401040003ff03fe03fd02090208020704de04dd04dc04d204d104d00204020303f8020203f703f604cf020104ce01fb01fa01f903f403f303f2) (by decide +kernel) (by decide +kernel)) (z132Ok.routeTo (v:=(q56xRight.drop 0)) (code:=0x00bb00ba00b900b800b700b500b400b200b100b000af00ae00ad00ac00ab00aa02c402c302c202be02bd02bc00a900a800a700a602b802b702b402b302b002af02ac00a500a400a100a0009f00a202a802a7051902a502a402a3029f029e029d02990298029702930292009d009c009b0516009a009900980097028f028e028d0289028802870286028502840283028202810280027f027e0096009500930092050d00940278046b02770276027502740273027202710270026f026e0091008c008b008a0090008f008e045e045d045c026a026802670266026502640263026202610260025f025e025d025c025b025a025902580087008600890088044800840083008200810080007f0443044204410253025202510250024f043d043c043b024c043404330432042e042d042c024a0249042802480247007d00780077007600750244023f023e023d023c023b023a0237023604240423023302320420041f041c041b022f022e006f006e006d006c006b006a04f50069006804ea04e904e8022a0229022804150227022602250220021f021e041404130412021a02190218040e040d040c021402130212040804070406040504040403020c020b020a00660065006404db04da04d903fc005e005d03fb03fa03f904d504d404d3020001ff01fe03f501fd01fc) (by decide +kernel) (by decide +kernel))
def z142 : Cubes := (q70xInput.drop 106)
theorem z142Ok : Solved pMidNine .post 74 100 z142 :=
  (q70xDone.slice (offset:=106) (m:=100) (by decide +kernel)).apply (z132Ok.routeTo (v:=(q70xLeft.drop 106)) (code:=0x0502050104ff04fe04fb04fa007004f204f104f004e704e604e5020d04d804d704d60206020501e901e801e701e304cd04cc04b604b504b204b104ad04ac017f017e017c04a504a4049b049a04990178017702ee0174049704960173017201710167049202ea02e902e8048e048d048c01620161016002e402e302e20156015502dd0154015302dc014a01480143001501420012010b010a02d90103010200ff02d502d402d300e802cf00e700e400e200e000dc00db00da00d100d000cd00cc00ca00c800c500c4) (by decide +kernel) (by decide +kernel)) (z132Ok.routeTo (v:=(q70xRight.drop 106)) (code:=0x007c007b0503007904fd04fc007400730072007104ef04ee04ed020e0063006200610060005f01ec01eb01ea01e4005c005b003800370033003204b404b304ab04aa0180002b002a04a304a20027017b02f002ef049e049d049c017a017904980170001e02ed02ec02eb0493001d001c04910490048f02e702e602e5015f02e102e0015e02df02de014b0149014c001700140013011202db02da01090108010002d802d702d602d202d102d000e500e300e100df00de00dd02ce00d200cf00ce00cb00c900c700c6) (by decide +kernel) (by decide +kernel))
def z143 : Cubes := (q84xInput.drop 202)
theorem z143Ok : Solved pMidNine .post 74 5 z143 :=
  (q84xDone.slice (offset:=202) (m:=5) (by decide +kernel)).apply (z132Ok.routeTo (v:=(q84xLeft.drop 202)) (code:=0x00d800c200c000be00bc) (by decide +kernel) (by decide +kernel)) (z132Ok.routeTo (v:=(q84xRight.drop 202)) (code:=0x00d900c300c100bf00bd) (by decide +kernel) (by decide +kernel))
def z144 : Cubes := z133.append 92 z134
theorem z144Ok : Solved pMidNine .post 74 152 z144 :=
  z133Ok.append z134Ok
def z145 : Cubes := z135.append 4 z136
theorem z145Ok : Solved pMidNine .post 74 228 z145 :=
  z135Ok.append z136Ok
def z146 : Cubes := z137.append 224 z138
theorem z146Ok : Solved pMidNine .post 74 245 z146 :=
  z137Ok.append z138Ok
def z147 : Cubes := z139.append 50 z140
theorem z147Ok : Solved pMidNine .post 74 306 z147 :=
  z139Ok.append z140Ok
def z148 : Cubes := z141.append 244 z142
theorem z148Ok : Solved pMidNine .post 74 344 z148 :=
  z141Ok.append z142Ok
def z149 : Cubes := z144.append 152 z145
theorem z149Ok : Solved pMidNine .post 74 380 z149 :=
  z144Ok.append z145Ok
def z150 : Cubes := z146.append 245 z147
theorem z150Ok : Solved pMidNine .post 74 551 z150 :=
  z146Ok.append z147Ok
def z151 : Cubes := z148.append 344 z143
theorem z151Ok : Solved pMidNine .post 74 349 z151 :=
  z148Ok.append z143Ok
def z152 : Cubes := z149.append 380 z150
theorem z152Ok : Solved pMidNine .post 74 931 z152 :=
  z149Ok.append z150Ok
def z153 : Cubes := z152.append 931 z151
theorem z153Ok : Solved pMidNine .post 74 1280 z153 :=
  z152Ok.append z151Ok
def z154 : Cubes := (q6xInput.drop 60)
theorem z154Ok : Solved pMidNine .post 75 164 z154 :=
  (q6xDone.slice (a:=60) (m:=164) (by decide +kernel)).of_first
def z155 : Cubes := q7xInput
theorem z155Ok : Solved pMidNine .post 75 224 z155 :=
  q7xDone.of_first
def z156 : Cubes := (q8xInput.drop 0)
theorem z156Ok : Solved pMidNine .post 75 180 z156 :=
  (q8xDone.slice (a:=0) (m:=180) (by decide +kernel)).of_first
def z157 : Cubes := (q44xInput.drop 21)
theorem z157Ok : Solved pMidNine .post 75 203 z157 :=
  (q44xDone.slice (a:=21) (m:=203) (by decide +kernel)).of_first
def z158 : Cubes := (q45xInput.drop 0)
theorem z158Ok : Solved pMidNine .post 75 107 z158 :=
  (q45xDone.slice (a:=0) (m:=107) (by decide +kernel)).of_first
def z159 : Cubes := (q56xInput.drop 244)
theorem z159Ok : Solved pMidNine .post 75 12 z159 :=
  (q56xDone.slice (offset:=244) (m:=12) (by decide +kernel)).apply (z153Ok.routeTo (v:=(q56xLeft.drop 244)) (code:=0x04c204c104c004b204b100e600c500c400a300a200990098) (by decide +kernel) (by decide +kernel)) (z153Ok.routeTo (v:=(q56xRight.drop 244)) (code:=0x04c504c404c304b3001500e800c800c700a500a4009b009a) (by decide +kernel) (by decide +kernel))
def z160 : Cubes := (q57xInput.drop 0)
theorem z160Ok : Solved pMidNine .post 75 33 z160 :=
  (q57xDone.slice (offset:=0) (m:=33) (by decide +kernel)).apply (z153Ok.routeTo (v:=(q57xLeft.drop 0)) (code:=0x0076007504fa04f904f604f504f404f004ef04ee04ec04eb04ea04e304e2003c04e104e004df04de04db04da01bc01bb002304d604d504d404cd04cc04cb04c9001b) (by decide +kernel) (by decide +kernel)) (z153Ok.routeTo (v:=(q57xRight.drop 0)) (code:=0x007800770055005404f804f7005004f304f204f1004a0049004800420041003d002d002c002b002a04dd04dc01bd04d9002704d804d7002204d004cf04ce001d001c) (by decide +kernel) (by decide +kernel))
def z161 : Cubes := (q70xInput.drop 206)
theorem z161Ok : Solved pMidNine .post 75 50 z161 :=
  (q70xDone.slice (offset:=206) (m:=50) (by decide +kernel)).apply (z153Ok.routeTo (v:=(q70xLeft.drop 206)) (code:=0x0341003003240323031c031b00240310030f030e02fc02fb017e001702e302e202dc02db02da02d902d002cf02ca02c901750174001302bb02ba000f02b902ae02ad015402a602a502a40150014f014e02850006011800eb00ea00e704fd00c604fb009c) (by decide +kernel) (by decide +kernel)) (z153Ok.routeTo (v:=(q70xRight.drop 206)) (code:=0x00340033002f002e031e031d0028031303120311001f001e01830018001a001902e102e002df001602d802d702d202d101770176001402bf00120011001002b8000e000d02b102b002af01530152015100080007011b00ef04ff00e904fe00c904fc009d) (by decide +kernel) (by decide +kernel))
def z162 : Cubes := (q71xInput.drop 0)
theorem z162Ok : Solved pMidNine .post 75 80 z162 :=
  (q71xDone.slice (offset:=0) (m:=80) (by decide +kernel)).apply (z153Ok.routeTo (v:=(q71xLeft.drop 0)) (code:=0x00930092008e008d008c026e026d008800870086026c026b026a0493049204900080007f007b007a0079047e047d02590258047a047904730472047102540470006e046c046b046a04610460045f00670066006504590458045704460445043404330432041a0419005a03fa0053022c03f503f003ef03dc03db03da03d203d103d003b703b603b503ab03aa03a90390038f03850384003b0364036303620342) (by decide +kernel) (by decide +kernel)) (z153Ok.routeTo (v:=(q71xRight.drop 0)) (code:=0x0095009400910090008f0270026f008b008a008904960495049400850084008300820081007e007d007c0480047f00740073047c047b04750474007200710070006f046f046e046d006d006c006b006a00690068045e045d045c044a0449043800620061005e005d005c0057005603f903f803f403f303e203e103e003d903d803d7004d004c004b03b403b303b200440043038a0389003e036c036b036a0035) (by decide +kernel) (by decide +kernel))
def z163 : Cubes := (q84xInput.drop 207)
theorem z163Ok : Solved pMidNine .post 75 49 z163 :=
  (q84xDone.slice (offset:=207) (m:=49) (by decide +kernel)).apply (z153Ok.routeTo (v:=(q84xLeft.drop 207)) (code:=0x049f00f800f600f500f300f200f000ee00ec0004027300e4027100e200e0049d00de00dc049b00da00d8049900d600d400d200d0049700ce00cc00ca000200c2000100bf00bc00ba00b700b500b200b000ae00ab00a900a6000000a100a0009f009e) (by decide +kernel) (by decide +kernel)) (z153Ok.routeTo (v:=(q84xRight.drop 207)) (code:=0x04a0012100f7012000f4011d00f1011c00ed0005027400e5027200e300e1049e00df00dd049c00db00d9049a00d700d500d300d1049800cf00cd00cb000300c300c100c000bd00bb00b800b600b300b100af00ac00aa00a700be00b900b400ad00a8) (by decide +kernel) (by decide +kernel))
def z164 : Cubes := q85xInput
theorem z164Ok : Solved pMidNine .post 75 256 z164 :=
  q85xDone.apply (z153Ok.routeTo (v:=q85xLeft) (code:=0x037d037b0379020503770375020303730201037101ff003a036e036803660360035d01fd035a035801f8035501f6035101f3034e034c01ee034901eb034601e801e5003800360032034400310340033e033d033b033a0338033703350334033201e3033101e1032f032e032c01e0032a01df032801de01dc01db01d9032701d701d601d401d301d1032601cf01ce01cc01cb01c901c801c601c501c300290321031f01c101bf031a01b901b701b501b301b100250318031504d2030c03090307030501ad030301aa01a701a401a2019e019b0300002102fe002004c804c602fa02f802f702f502f402f202f102ef04bf04bd02ee02ec04bc04ba04b904b702eb02e902e802e6019504b5019402e401930191019004b4018d018c018a01890187018601840181017f017c017a017802dd02d502d302cd02cb02c702c502c302c2017102c102c0016d016b01690167016501630161015f015d015b01590157015502bd02b602b302ab02a802a2029f029c0299014b029702940148014504af02910142013f04ad013b0139013601330131012e012b012801250122011e000c028e000b028c0009028b02890288028602840282028101190280027e011701150114027d027b027a027801130111011004aa04a80277010f010e010c010b04a704a50275010901080106010504a404a201040102010100ff00fe00fc00fb00f904a1) (by decide +kernel) (by decide +kernel)) (z153Ok.routeTo (v:=q85xRight) (code:=0x037e037c037a020603780376020403740202037202000370036f036903670361035e01fe01fc01fb01f903560353035201f4034f034d01ef034a01ec034701e901e6036d0037003903650343035f033f035c033c035b0339035903360357033301fa01e201f703300354032d01f5032b0350032901f201dd01f101da034b01d801f001d501ed01d2034801d001ea01cd034501ca01e701c701e401c403250322032001c201c001be01ba01b801b601b401b200260319031604d3030d030a01b001af01ae01ac01ab01a801a501a3019f019c031702ff031402fd04d104c7030b02f9030802f6030602f3030402f004ca04be030202ed01a904bb01a604b8030102ea01a102e701a004b6019d02e5019a01920199018f018e0198018b019701880196018501820180017d017b017902de02d602d402ce02cc02c802c602c4017301720170016f016e016c016a01680166016401620160015e015c015a0158015602be02b702b402ac02a902a302a0029d029a014c029802950149014604b0029201430140013d013c013a013701340132012f012c012901260123011f02bc02b5028d02b2000a02aa028a02a7028702a10283029e011a029b027f014d0116014a0296027c0293027901470112014404ae04a9029002760141010d013e04ac04a6028f010a01380107013504ab04a301300103012d0100012a00fd012700fa0124) (by decide +kernel) (by decide +kernel))
def z165 : Cubes := (q86xInput.drop 0)
theorem z165Ok : Solved pMidNine .post 75 160 z165 :=
  (q86xDone.slice (offset:=0) (m:=160) (by decide +kernel)).apply (z153Ok.routeTo (v:=(q86xLeft.drop 0)) (code:=0x00960491048e026702640261048c048a0489048704860484025e0482025d0481025a0477047602550468046504630250045a04560454045304510450044e044d044b024e0063044704430441024c043f043d043b0439005f04360430024a0247042c0245042902420426023f04230420041e041c005b0418041604150058041404120411040f023902380236040e040c0235040a0409040702340406040504030232023004020400022e03ff03fd022d03fb005103f603f103ed03eb03e903e7022a03e5022803e30226004e03de022303d403ce03cb03c803c503c203bf021f03bc03b900470045021c04e803b103af03ae03ac021b021903a803a603a503a30218021603a203a0039f039d0214039c039a0399039704e704e50396039402120211020f03930391020e04e4003f038d038b0388038603820380020a02090207) (by decide +kernel) (by decide +kernel)) (z153Ok.routeTo (v:=(q86xRight.drop 0)) (code:=0x00970269048f026802650262048d048b026604880263048502600483025f025c025b0478025702560469046602520253045b04670455046404520462044f0251044c024f0064044804440442024d0440043e043c043a006004370431024b0248042d0246042a02430427024004240421023c0435041b042f041702490059042e0413042b0410023a024402370428040d0241040b04250408023e023304220404023d0231041f0401022f041d03fe023b03fc005203f703f203ee03ec03ea03e8022b03e6022903e40227004f03df022403d503cf03cc03c903c603c303c0022003bd03ba03dd0046022504e903d603b003d303ad0222021a03cd03a703ca03a40221021703c703a103c4039e021503c1039b03be039804ed04e603bb03950213021e021003b80392021d020d0040038e038c020c038703830381020b037f0208) (by decide +kernel) (by decide +kernel))
def z166 : Cubes := z154.append 164 z155
theorem z166Ok : Solved pMidNine .post 75 388 z166 :=
  z154Ok.append z155Ok
def z167 : Cubes := z156.append 180 z157
theorem z167Ok : Solved pMidNine .post 75 383 z167 :=
  z156Ok.append z157Ok
def z168 : Cubes := z158.append 107 z159
theorem z168Ok : Solved pMidNine .post 75 119 z168 :=
  z158Ok.append z159Ok
def z169 : Cubes := z160.append 33 z161
theorem z169Ok : Solved pMidNine .post 75 83 z169 :=
  z160Ok.append z161Ok
def z170 : Cubes := z162.append 80 z163
theorem z170Ok : Solved pMidNine .post 75 129 z170 :=
  z162Ok.append z163Ok
def z171 : Cubes := z164.append 256 z165
theorem z171Ok : Solved pMidNine .post 75 416 z171 :=
  z164Ok.append z165Ok
def z172 : Cubes := z166.append 388 z167
theorem z172Ok : Solved pMidNine .post 75 771 z172 :=
  z166Ok.append z167Ok
def z173 : Cubes := z168.append 119 z169
theorem z173Ok : Solved pMidNine .post 75 202 z173 :=
  z168Ok.append z169Ok
def z174 : Cubes := z170.append 129 z171
theorem z174Ok : Solved pMidNine .post 75 545 z174 :=
  z170Ok.append z171Ok
def z175 : Cubes := z172.append 771 z173
theorem z175Ok : Solved pMidNine .post 75 973 z175 :=
  z172Ok.append z173Ok
def z176 : Cubes := z175.append 973 z174
theorem z176Ok : Solved pMidNine .post 75 1518 z176 :=
  z175Ok.append z174Ok
def z177 : Cubes := (q8xInput.drop 180)
theorem z177Ok : Solved pMidNine .post 76 44 z177 :=
  (q8xDone.slice (a:=180) (m:=44) (by decide +kernel)).of_first
def z178 : Cubes := q9xInput
theorem z178Ok : Solved pMidNine .post 76 224 z178 :=
  q9xDone.of_first
def z179 : Cubes := q10xInput
theorem z179Ok : Solved pMidNine .post 76 224 z179 :=
  q10xDone.of_first
def z180 : Cubes := q11xInput
theorem z180Ok : Solved pMidNine .post 76 224 z180 :=
  q11xDone.of_first
def z181 : Cubes := q12xInput
theorem z181Ok : Solved pMidNine .post 76 224 z181 :=
  q12xDone.of_first
def z182 : Cubes := q13xInput
theorem z182Ok : Solved pMidNine .post 76 224 z182 :=
  q13xDone.of_first
def z183 : Cubes := q14xInput
theorem z183Ok : Solved pMidNine .post 76 224 z183 :=
  q14xDone.of_first
def z184 : Cubes := (q15xInput.drop 0)
theorem z184Ok : Solved pMidNine .post 76 10 z184 :=
  (q15xDone.slice (a:=0) (m:=10) (by decide +kernel)).of_first
def z185 : Cubes := (q45xInput.drop 107)
theorem z185Ok : Solved pMidNine .post 76 117 z185 :=
  (q45xDone.slice (a:=107) (m:=117) (by decide +kernel)).of_first
def z186 : Cubes := (q46xInput.drop 0)
theorem z186Ok : Solved pMidNine .post 76 94 z186 :=
  (q46xDone.slice (a:=0) (m:=94) (by decide +kernel)).of_first
def z187 : Cubes := (q49xInput.drop 0)
theorem z187Ok : Solved pMidNine .post 76 10 z187 :=
  (q49xDone.slice (a:=0) (m:=10) (by decide +kernel)).of_first
def z188 : Cubes := (q57xInput.drop 33)
theorem z188Ok : Solved pMidNine .post 76 223 z188 :=
  (q57xDone.slice (offset:=33) (m:=223) (by decide +kernel)).apply (z176Ok.routeTo (v:=(q57xLeft.drop 33)) (code:=0x01c001bd01bc01b601b401b201ae01ac01aa01a501a401a101a0019d019c019601940192018e018c018a0185018401810180017d017c017601740172016e016c016a0165016401610160015d015c015601540152014e014c014a0145014401410140013d013c0136013401320130012c012a0128012601210120011d011c0119011801150114010e010c010a010801040102010000fe00f900f800f500f400f100f000ed00ec00e600e400e200e000de00dc00da00d800d500d400d100d000cd00cc00c900c800c600c400c200c000be00bc00ba00b800b500b400b100b000ad00ac00a900a800a600a400a200a0009e009c009900980095009400910090008e008c008a00880086008400810080007d007c007900780076007400710070006e006c006900680066030b02fb02f202f102e8056702e5055e02e402e302e002df02cc02be02bd02af02a702a504ca04c904c104c0029c04b9029a0296029502940293049f0291028d048604840481028502820456045504520451044c044b04460445026f026e026d039f026b026a0437043504320430025d039d025c042704260424042202510250024f0248024702460245024302420240023f023d023c) (by decide +kernel) (by decide +kernel)) (z176Ok.routeTo (v:=(q57xRight.drop 33)) (code:=0x01c201bf01be01b701b501b301af01ad01ab01a701a601a301a2019f019e019701950193018f018d018b0187018601830182017f017e017701750173016f016d016b0167016601630162015f015e015701550153014f014d014b0147014601430142013f013e0137013501330131012d012b0129012701230122011f011e011b011a01170116010f010d010b010901050103010100ff00fb00fa00f700f600f300f200ef00ee00e700e500e300e100df00dd00db00d900d700d600d300d200cf00ce00cb00ca00c700c500c300c100bf00bd00bb00b900b700b600b300b200af00ae00ab00aa00a700a500a300a1009f009d009b009a0097009600930092008f008d008b00890087008500830082007f007e007b007a0077007500730072006f006d006b006a0067030e02fd02f502f302ec02eb02ea02e902e702e602e202e102ce02c202c102b104ea02a604d204d104c404c3029f04c203c0029904b70298029704a404a0028e048b0487048204800284045f045e04580457044e044d044804470275027403a103a002710270043b0438043304310260039e025e042a0428042504230253039c02520420024b041f0249041e0244041d0241039b023e) (by decide +kernel) (by decide +kernel))
def z189 : Cubes := (q58xInput.drop 0)
theorem z189Ok : Solved pMidNine .post 76 45 z189 :=
  (q58xDone.slice (offset:=0) (m:=45) (by decide +kernel)).apply (z176Ok.routeTo (v:=(q58xLeft.drop 0)) (code:=0x023602340232022e022c022a0225022402210220021d021c021602140212020e020c020a020502040201020001fd01fc01f601f401f201ee01ec01ea01e501e401e101e001dd01dc01d601d401d201ce01cc01ca01c501c401c1) (by decide +kernel) (by decide +kernel)) (z176Ok.routeTo (v:=(q58xRight.drop 0)) (code:=0x023702350233022f022d022b0227022602230222021f021e021702150213020f020d020b020702060203020201ff01fe01f701f501f301ef01ed01eb01e701e601e301e201df01de01d701d501d301cf01cd01cb01c701c601c3) (by decide +kernel) (by decide +kernel))
def z190 : Cubes := (q71xInput.drop 80)
theorem z190Ok : Solved pMidNine .post 76 176 z190 :=
  (q71xDone.slice (offset:=80) (m:=176) (by decide +kernel)).apply (z176Ok.routeTo (v:=(q71xLeft.drop 80)) (code:=0x02d502d305420540053e053b02d20538053705350533053202cf02cd052f02cb052d02c902c7001c052a001b0527052605210520051d051c051905180517051605130512050f050e050b050a02c402c302c002bf0505050402bc02bb0501050002b802b702b402b304fe04fb04f802b202b004f502ae02ab02aa02a804f304f004ed04ec04e904e704e602a302a202a004e404e304de04dd04d804d704d604d504d004cf04cc04cb04c804c704bd04bc029e04bb029b04b804b504b204b104ae04ab04a904a804a604a304a1049e028f028c028a049c04990498049504920490048f048d048a04880485028802870283047e047d04780477047604750470046f046b046a0467027e0466046504620461045d045c0459027c0454045302790278044a0449027302720269026804430440043e043c043a0265043602630262025f0372025a042f042d042c02580429025602540370024d0421024a036e023a0238) (by decide +kernel) (by decide +kernel)) (z176Ok.routeTo (v:=(q71xRight.drop 80)) (code:=0x02d702d4002300210541053f053c053d053a05390536053402d102d005310530052e02ca02c8001f001e001d052c052b052905280523052205250524051f051e051b051a051505140511051002c602c5050d050c05090508050705060503050202ba02b902b602b504ff04fd04fa04fc04f904f704f602ad02ac02a904f404f204ef04f104ee04eb04e804e502a402a10015001404e204e104dc04db04e004df04da04d904d404d304ce04cd04c604c504bf04be029d04ba04b604b404b304b004af04ad04ac04aa04a704a504a202920290028b049d049b049a04970496049404930491048e048c0489028904830286047f0009047c047b047a04790474047304720471046e027f046d046c04690468046404630460027d045b045a027b027a0450044f02770276026c0374044404420441043f043d026604390264043402610373025b00020001042e0259042b025702550371024e0000024c036f023b0239) (by decide +kernel) (by decide +kernel))
def z191 : Cubes := (q72xInput.drop 0)
theorem z191Ok : Solved pMidNine .post 76 209 z191 :=
  (q72xDone.slice (offset:=0) (m:=209) (by decide +kernel)).apply (z176Ok.routeTo (v:=(q72xLeft.drop 0)) (code:=0x02300228021902180210020801f901f801f001e801d901d801d001c801b901b801b001a801990198019001880179017801700168015901580150014801390138012e012401110110010600fc00e900e800640062005f036d05ed036a036903670363036000570056035d035c0359035803570355035305ea035205e8035005e505e4034f034e004f05e105e0034c034a05dd034903460345004d034305db034103400048033e05d8033c033a0339033700430042004103350334033105d205d10330032f05ce05cd032c032b0329032805ca032705c805c705c5032405c30322032005c105bf05bd031f05bc031d05b905b8031b05b603190318031605b405b305b005af05ac05ab0315031405a905a80312031105a305a205a105a0030d030c059b059a030a05990596059503070306030303020594030002ff059102fc058e058d058a02fa02f90588058602f7058402f405810580057d02f002ef002600250577057602ee02ed05710570056d056c05690568056605650560055f055d055c05590558055605540552055002dd054d054c054a0548054702da02d9054402d802d6) (by decide +kernel) (by decide +kernel)) (z176Ok.routeTo (v:=(q72xRight.drop 0)) (code:=0x02310229021b021a0211020901fb01fa01f101e901db01da01d101c901bb01ba01b101a9019b019a01910189017b017a01710169015b015a01510149013b013a012f012501130112010700fd00eb00ea006500630060005b005a036c036b03680364036100590058035f035e035b035a05ec0356035405eb005305e9035105e705e600520051005005e305e2034d05df05de034b03480347004e034405dc034205da0049033f05d9033d05d7033b033800460045004405d605d5033605d405d30333033205d005cf032e032d032a05cc05cb003e05c9032605c6032505c40323032105c2003b05c0003a05be031e05bb05ba031c05b7031a05b50317003900380037003605b205b10035003405ae05ad031305aa05a705a605a505a40310030f059f059e059d059c059805970309030803050304003305930301059202fe0590058f058c058b0589002c058702f8058502f605830582057f057e057c00280027057b057a057905780575057405730572056f056e056b056a0564056305620561055b055a002405570555055302de0551054f054e054b054902dc02db054605450543) (by decide +kernel) (by decide +kernel))
def z192 : Cubes := (q86xInput.drop 160)
theorem z192Ok : Solved pMidNine .post 76 96 z192 :=
  (q86xDone.slice (offset:=160) (m:=96) (by decide +kernel)).apply (z176Ok.routeTo (v:=(q86xLeft.drop 160)) (code:=0x0054040e040c040a04080399040604040402004b040003fd03fa004703f803f603f503f303f203f0003f03ee003c03ec03ea03e803e60397003103e4039503e2002f002e002a03e0039203dd002903db03d90390038e03d803d6038c03d403d20022002003cf03cd03cb03c90389038703c703850383001a0017001603c40380037d001303c20012037b0011037903770010000e03bd037503bb03b903b703b503b3000d000b03b0000a03ac03a903a60008000703a4000603a2028000040003) (by decide +kernel) (by decide +kernel)) (z176Ok.routeTo (v:=(q86xRight.drop 160)) (code:=0x0055040f040d040b0409039a040704050403004c040103fe03fb004a03ff03f703fc03f403f903f1004003ef003d03ed03eb03e903e70398003203e5039603e300300394002b03e1039303de002d03df03da0391038f03dc03d7038d03d503d3038b03d103d003ce03cc03ca038a038803c80386038403c60018038203c50381037e001903c303c1037f037a037c037803bf000f03be037603bc03ba03b803b603b403b2000c03b103ae03ad03aa03a703af03ab03a803a303a5028100050267) (by decide +kernel) (by decide +kernel))
def z193 : Cubes := (q87xInput.drop 0)
theorem z193Ok : Solved pMidNine .post 76 10 z193 :=
  (q87xDone.slice (offset:=0) (m:=10) (by decide +kernel)).apply (z176Ok.routeTo (v:=(q87xLeft.drop 0)) (code:=0x005e005c041b0365041904170415041304120410) (by decide +kernel) (by decide +kernel)) (z176Ok.routeTo (v:=(q87xRight.drop 0)) (code:=0x0061005d041c0366041a03620418041404160411) (by decide +kernel) (by decide +kernel))
def z194 : Cubes := z177.append 44 z178
theorem z194Ok : Solved pMidNine .post 76 268 z194 :=
  z177Ok.append z178Ok
def z195 : Cubes := z179.append 224 z180
theorem z195Ok : Solved pMidNine .post 76 448 z195 :=
  z179Ok.append z180Ok
def z196 : Cubes := z181.append 224 z182
theorem z196Ok : Solved pMidNine .post 76 448 z196 :=
  z181Ok.append z182Ok
def z197 : Cubes := z183.append 224 z184
theorem z197Ok : Solved pMidNine .post 76 234 z197 :=
  z183Ok.append z184Ok
def z198 : Cubes := z185.append 117 z186
theorem z198Ok : Solved pMidNine .post 76 211 z198 :=
  z185Ok.append z186Ok
def z199 : Cubes := z187.append 10 z188
theorem z199Ok : Solved pMidNine .post 76 233 z199 :=
  z187Ok.append z188Ok
def z200 : Cubes := z189.append 45 z190
theorem z200Ok : Solved pMidNine .post 76 221 z200 :=
  z189Ok.append z190Ok
def z201 : Cubes := z191.append 209 z192
theorem z201Ok : Solved pMidNine .post 76 305 z201 :=
  z191Ok.append z192Ok
def z202 : Cubes := z194.append 268 z195
theorem z202Ok : Solved pMidNine .post 76 716 z202 :=
  z194Ok.append z195Ok
def z203 : Cubes := z196.append 448 z197
theorem z203Ok : Solved pMidNine .post 76 682 z203 :=
  z196Ok.append z197Ok
def z204 : Cubes := z198.append 211 z199
theorem z204Ok : Solved pMidNine .post 76 444 z204 :=
  z198Ok.append z199Ok
def z205 : Cubes := z200.append 221 z201
theorem z205Ok : Solved pMidNine .post 76 526 z205 :=
  z200Ok.append z201Ok
def z206 : Cubes := z202.append 716 z203
theorem z206Ok : Solved pMidNine .post 76 1398 z206 :=
  z202Ok.append z203Ok
def z207 : Cubes := z204.append 444 z205
theorem z207Ok : Solved pMidNine .post 76 970 z207 :=
  z204Ok.append z205Ok
def z208 : Cubes := z206.append 1398 z207
theorem z208Ok : Solved pMidNine .post 76 2368 z208 :=
  z206Ok.append z207Ok
def z209 : Cubes := z208.append 2368 z193
theorem z209Ok : Solved pMidNine .post 76 2378 z209 :=
  z208Ok.append z193Ok
def z210 : Cubes := (q15xInput.drop 10)
theorem z210Ok : Solved pMidNine .post 77 214 z210 :=
  (q15xDone.slice (a:=10) (m:=214) (by decide +kernel)).of_first
def z211 : Cubes := q16xInput
theorem z211Ok : Solved pMidNine .post 77 224 z211 :=
  q16xDone.of_first
def z212 : Cubes := q17xInput
theorem z212Ok : Solved pMidNine .post 77 224 z212 :=
  q17xDone.of_first
def z213 : Cubes := q18xInput
theorem z213Ok : Solved pMidNine .post 77 224 z213 :=
  q18xDone.of_first
def z214 : Cubes := q19xInput
theorem z214Ok : Solved pMidNine .post 77 224 z214 :=
  q19xDone.of_first
def z215 : Cubes := (q20xInput.drop 0)
theorem z215Ok : Solved pMidNine .post 77 116 z215 :=
  (q20xDone.slice (a:=0) (m:=116) (by decide +kernel)).of_first
def z216 : Cubes := (q46xInput.drop 94)
theorem z216Ok : Solved pMidNine .post 77 69 z216 :=
  (q46xDone.slice (a:=94) (m:=69) (by decide +kernel)).of_first
def z217 : Cubes := (q49xInput.drop 10)
theorem z217Ok : Solved pMidNine .post 77 12 z217 :=
  (q49xDone.slice (a:=10) (m:=12) (by decide +kernel)).of_first
def z218 : Cubes := (q58xInput.drop 45)
theorem z218Ok : Solved pMidNine .post 77 211 z218 :=
  (q58xDone.slice (offset:=45) (m:=211) (by decide +kernel)).apply (z209Ok.routeTo (v:=(q58xLeft.drop 45)) (code:=0x093908930937061e0891088f061a00680935088e09330619088c088a0888005e005d0931093008870886092d092c0614088208810880087d087c087908780054087608750606087306040871086f0600004d086d086c08690868086608650863086200430042085f085e085d085c085708560855085408510850084f084e084b084a084708460923084408410840083e083c091d083a08370836083408320030002f082f082e082908280827082608230822081f081e002a081d081a08180816081508120811080f080d080c08090807080508040801080007fe07fc002507fb001c07f607f507f207f107ee07ed07ec07eb07e607e507e407e307e007df07dc07db090a07d907d607d507d307d1090407cf07cc07cb07c907c708fe07c407c307be07bd07bc07bb07b807b707b407b308f708f307b108ef07ae07ad07aa07a907a707a5000e08ec07a308e807a0079f079c079b0799079708e700070794079308e308e2078e078d078c078b07860785078407830780077f077c077b059d0777077407730771076f0596076b0768059505940593058e00010762058c058b05890587057b057a) (by decide +kernel) (by decide +kernel)) (z209Ok.routeTo (v:=(q58xRight.drop 45)) (code:=0x0071006f0938006e08920890061b006a0069006709340066088d088b08890063006200610060005c005b092f092e005a088508840883087f087e087b087a005600530877060708740605087208700601004f004c086e086b086a05ff0867086405fc004900480041004008610860085b085a0859085805fb05fa08530852084d084c08490848003c084508430842083f083d0038083b08390838083508330035003408310830082d082c082b082a0825082408210820002d0029081c081b08190817081308140810080e0027080b080a080808060802080307ff07fd00260022002107fa07f907f807f707f407f307f007ef07e807e707ea07e907e207e107de07dd001b07da07d707d807d407d2001907d007cd07ce07ca07c8001707c607c507c007bf07c207c107ba07b907b607b5001208f507b208f007b007af07ac07ab07a807a6000f08ee07a408e907a207a1079e079d079a0798000b000a0796079508e508e4079207910790078f078a07890788078707820781077e077d05a0077807760775077207700598076c076a0769076707660590000207630000058d058a0588057f057e) (by decide +kernel) (by decide +kernel))
def z219 : Cubes := q59xInput
theorem z219Ok : Solved pMidNine .post 77 256 z219 :=
  q59xDone.apply (z209Ok.routeTo (v:=q59xLeft) (code:=0x025c025a02580256024f024e024b024a0247024602430242023c023a02380236023402320230022e022c022902280225022402210220021d021c02190218021402120210020e020a02080206020401fd01fc01f901f801f501f401f101f001ee01ec01ea01e801e601e401e201e001de01dc01d901d801d501d401d101d001cd01cc01c901c801c401c201c001bc01ba01b801b101b001ad01ac01a901a801a601a401a201a0019e019c019a01980196019401910190018d018c018901880185018401810180017c017a0178017401720170016901680165016401610160015c015a01580156015401520150014e014b014a0147014601430142013f013e013b013a013601340132012e012c012a01220121011e011d011a0119011601150111010f010d010b010901050103010100ff00fd00fa00f900f600f500f200f100ee00ed00ea00e900e500e3064800e000dc00da0647064600d100d000cd08b7064506440643064200c500c308b60641064000bc00ba08b5063f063e063d00b300b20949094808b408b308b208b1063c08b0063b063a0947094608af06380945094408ae063506330943094200950941094008ab08aa08a908a8062e062d093f093e08a708a608a50629008c093d008808a4008608a208a1062600830082093c093b007b007a08a0089f0077089c089b089a062408980897089508940620061f0070) (by decide +kernel) (by decide +kernel)) (z209Ok.routeTo (v:=q59xRight) (code:=0x025d025b0259025702510250024d024c0249024802450244023d023b02390237023502330231022f022d022b022a0227022602230222021f021e021b021a021502130211020f020b02090207020501ff01fe01fb01fa01f701f601f301f201ef01ed01eb01e901e701e501e301e101df01dd01db01da01d701d601d301d201cf01ce01cb01ca01c501c301c101bd01bb01b901b301b201af01ae01ab01aa01a701a501a301a1019f019d019b01990197019501930192018f018e018b018a0187018601830182017d017b0179017501730171016b016a0167016601630162015e015b01590157015501530151014f014d014c014901480145014401410140013d013c013701350133012f012d012b012401230120011f011c011b0118011701130110010e010c010a010701040102010000fe00fc00fb00f800f700f400f300f000ef00ec00eb00e700e400e200e100de00db00d900d800d500d400cf00ce00cc00cb00ca00c900c700c400c200c100c000be00bb00b900b800b700b600b500b400b100b000af00ae00ad00ac00ab00aa00a900a800a500a400a3063900a0009f063706360634009a009900980097009608ad08ac063206310630062f009300910090062c062b062a008e008b008a0089008708a3062806270085008400810080007f007e007d007c00790078089e089d00760625089906230896062206210072) (by decide +kernel) (by decide +kernel))
def z220 : Cubes := (q60xInput.drop 0)
theorem z220Ok : Solved pMidNine .post 77 230 z220 :=
  (q60xDone.slice (offset:=0) (m:=230) (by decide +kernel)).apply (z209Ok.routeTo (v:=(q60xLeft.drop 0)) (code:=0x0508050404ff04fe04f804f404ef04ee04e804e404df04de04d804d404cf04ce04c804c404bf04be04b804b404af04ae04a804a4049f049e04980494048f048e04880484047f047e04780474046f046e04680464045f045e04580454044f044e0448044604420440043b043a043704360430042e042a042804230422041f041e0418041604120410040b040a04070406040003fe03fa03f803f303f203ef03ee03e803e603e203e003db03da03d703d603d003ce03ca03c803c303c203bf03be03b803b603b203b003ab03aa03a703a603a0039e039a039803930392038f038e0388038603840380037e037c0377037603730372036f036e0368036603620360035b035a035703560350034e034c034803460344033f033e033b033a033703360330032e032c032803260324031f031e031b031a031703160310030e030c03080306030402ff02fe02fb02fa02f702f602f002ee02ec02e802e602e402df02de02db02da02d702d602d002ce02cc02ca02c602c402c202c002bb02ba02b702b602b302b202af02ae02a802a602a402a0029e029c0297029602930292028f028e028b028a028402820280027e027c027a0278027602730272026f026e026b026a02670266026402620260025e) (by decide +kernel) (by decide +kernel)) (z209Ok.routeTo (v:=(q60xRight.drop 0)) (code:=0x050905050501050004f904f504f104f004e904e504e104e004d904d504d104d004c904c504c104c004b904b504b104b004a904a504a104a0049904950491049004890485048104800479047504710470046904650461046004590455045104500449044704430441043d043c043904380431042f042b042904250424042104200419041704130411040d040c04090408040103ff03fb03f903f503f403f103f003e903e703e303e103dd03dc03d903d803d103cf03cb03c903c503c403c103c003b903b703b303b103ad03ac03a903a803a1039f039b039903950394039103900389038703850381037f037d0379037803750374037103700369036703630361035d035c035903580351034f034d03490347034503410340033d033c033903380331032f032d03290327032503210320031d031c031903180311030f030d0309030703050301030002fd02fc02f902f802f102ef02ed02e902e702e502e102e002dd02dc02d902d802d102cf02cd02cb02c702c502c302c102bd02bc02b902b802b502b402b102b002a902a702a502a1029f029d029902980295029402910290028d028c028502830281027f027d027b027902770275027402710270026d026c02690268026502630261025f) (by decide +kernel) (by decide +kernel))
def z221 : Cubes := (q72xInput.drop 209)
theorem z221Ok : Solved pMidNine .post 77 47 z221 :=
  (q72xDone.slice (offset:=209) (m:=47) (by decide +kernel)).apply (z209Ok.routeTo (v:=(q72xLeft.drop 209)) (code:=0x001308fd08fc08f908f80689068805c1068505bf0681001008f208f1067f05b405b108eb08ea067c067a05ab000608e600050676067506720671066c066b08e108e0059b06690667066406620660065d065a0659065606550585064d064c) (by decide +kernel) (by decide +kernel)) (z209Ok.routeTo (v:=(q72xRight.drop 209)) (code:=0x00160015001408fb08fa068b068a0687068606840683001108f608f40680067e05b3000d08ed067d067b0679000c0009000806780677067406730670066f00040003059c066a0668066606630661065f065c065b0658065705860579064e) (by decide +kernel) (by decide +kernel))
def z222 : Cubes := q73xInput
theorem z222Ok : Solved pMidNine .post 77 256 z222 :=
  q73xDone.apply (z209Ok.routeTo (v:=q73xLeft) (code:=0x052c052905280526052405220520051d051c051a05180516051305120510050e050b050a0506050204fb04fa04f604f204eb04ea04e604e204db04da04d604d204cb04ca04c604c204bb04ba04b604b204ab04aa04a604a2049b049a04960492048b048a04860482047b047a04760472046b046a04660462045b045a04560452044b044a0444043e04330432042c0426041b041a0414040e0403040203fc03f603eb03ea03e403de03d303d203cc03c603bb03ba03b403ae03a303a2039c0396038b038a0382037a036b036a0364035e03530352034a034203330332032a032203130312030a030202f302f202ea02e202d302d202c802be02ab02aa02a2029a0287028602540252023f023e0216020c0201020001c601be01b501b4017e0176016d016c015d01380130012601250112010600e600dd00d300d200c600bd00a600a1009c009b0092008d0074093a061c006c0936061706150932005f06110610060d060c0609060800570055092a06020050004e092805fd004500440927092605f805f705f505f205f1003e09240922092005f005ee05ec003a091e091c091a069a05ea05e80919003109180917091409130697069605e705e605e505e4002b0911091005e205e005de090e090d05dd05db05d9001e001d090c090b05d805d705d405d305d005cf09080907090505ce05cc05c90902090108ff068c05c605c3) (by decide +kernel) (by decide +kernel)) (z209Ok.routeTo (v:=q73xRight) (code:=0x052d052b052a0527052505230521051f051e051b05190517051505140511050f050d050c0507050304fd04fc04f704f304ed04ec04e704e304dd04dc04d704d304cd04cc04c704c304bd04bc04b704b304ad04ac04a704a3049d049c04970493048d048c04870483047d047c04770473046d046c04670463045d045c04570453044d044c0445043f04350434042d0427041d041c0415040f0405040403fd03f703ed03ec03e503df03d503d403cd03c703bd03bc03b503af03a503a4039d0397038d038c0383037b036d036c0365035f03550354034b034303350334032b032303150314030b030302f502f402eb02e302d502d402c902bf02ad02ac02a3029b0289028802550253024102400217020d0203020201c701bf01b701b6017f0177016f016e015f01390131012801270114010800e800df00d700d600c800bf00a700a2009e009d0094008f00750073061d006d006b061806160065006406130612060f060e060b060a00590058092b060300520051092905fe004b004a0047004605f9069d05f605f405f3003f003d09250921069c05ef05ed003b0039091f091b069b05eb05e9003700360033003209160915069906980695069406930692002e002c091205e305e105df0028090f069105dc05da002400230020001f0690068f05d605d505d205d1001a09090906068e05cd05cb001809030900068d05c705c5) (by decide +kernel) (by decide +kernel))
def z223 : Cubes := (q74xInput.drop 0)
theorem z223Ok : Solved pMidNine .post 77 38 z223 :=
  (q74xDone.slice (offset:=0) (m:=38) (by decide +kernel)).apply (z209Ok.routeTo (v:=(q74xLeft.drop 0)) (code:=0x057405720570056e056c056905680566056405620652055f055d055b05590557055405530551054f054d0651054a054805460543054205400650053d053b0539053605350533064f0530052e) (by decide +kernel) (by decide +kernel)) (z209Ok.routeTo (v:=(q74xRight.drop 0)) (code:=0x057505730571056f056d056b056a05670565056305610560055e055c055a05580556055505520550054e054c054b05490547054505440541053f053e053c053a05380537053405320531052f) (by decide +kernel) (by decide +kernel))
def z224 : Cubes := (q87xInput.drop 10)
theorem z224Ok : Solved pMidNine .post 77 151 z224 :=
  (q87xDone.slice (offset:=10) (m:=151) (by decide +kernel)).apply (z209Ok.routeTo (v:=(q87xLeft.drop 10)) (code:=0x075b075a075908de07570755075308dc074f074e074d08da074b0749074708d807430742074108d6073f073d073b08d407370736073508d207330731072f08d0072b072a072908ce07270725072308cc071f071e071d08ca071b0719071708c807130712071108c6070f070d070b08c407070706070508c20703070106ff08c006fa06f906f806f708be06f506f306f106ef08bc06ea06e906e806e708ba06e506e306e106df08b806da06d906d806d706d506d306d106cf06ca06c906c806c706c506c306c106bf06bb06ba06b906b706b506b306af06ae06ad06ab06a906a706a506a306a1069f012905c405c2068205bd05bb05b905b705b505ac05aa05a905a805a7066d077905a505a305a1059e065e0765059207640591058f06530760058305820580057c064b064a0649) (by decide +kernel) (by decide +kernel)) (z209Ok.routeTo (v:=(q87xRight.drop 10)) (code:=0x075e075d075c08df07580756075408dd07520751075008db074c074a074808d907460745074408d70740073e073c08d5073a0739073808d307340732073008d1072e072d072c08cf07280726072408cd07220721072008cb071c071a071808c907160715071408c70710070e070c08c5070a0709070808c307040702070008c106fe06fd06fc06fb08bf06f606f406f206f008bd06ee06ed06ec06eb08bb06e606e406e206e008b906de06dd06dc06db06d606d406d206d006ce06cd06cc06cb06c606c406c206c006be06bd06bc06b806b606b406b206b106b006ac06aa06a806a606a406a206a0069e05ca05c805c005be05bc05ba05b805b605b205b005af05ae05ad066e077a05a605a405a2059f0665076e059a076d05990597065407610584075f0581057d057805770576) (by decide +kernel) (by decide +kernel))
def z225 : Cubes := z210.append 214 z211
theorem z225Ok : Solved pMidNine .post 77 438 z225 :=
  z210Ok.append z211Ok
def z226 : Cubes := z212.append 224 z213
theorem z226Ok : Solved pMidNine .post 77 448 z226 :=
  z212Ok.append z213Ok
def z227 : Cubes := z214.append 224 z215
theorem z227Ok : Solved pMidNine .post 77 340 z227 :=
  z214Ok.append z215Ok
def z228 : Cubes := z216.append 69 z217
theorem z228Ok : Solved pMidNine .post 77 81 z228 :=
  z216Ok.append z217Ok
def z229 : Cubes := z218.append 211 z219
theorem z229Ok : Solved pMidNine .post 77 467 z229 :=
  z218Ok.append z219Ok
def z230 : Cubes := z220.append 230 z221
theorem z230Ok : Solved pMidNine .post 77 277 z230 :=
  z220Ok.append z221Ok
def z231 : Cubes := z222.append 256 z223
theorem z231Ok : Solved pMidNine .post 77 294 z231 :=
  z222Ok.append z223Ok
def z232 : Cubes := z225.append 438 z226
theorem z232Ok : Solved pMidNine .post 77 886 z232 :=
  z225Ok.append z226Ok
def z233 : Cubes := z227.append 340 z228
theorem z233Ok : Solved pMidNine .post 77 421 z233 :=
  z227Ok.append z228Ok
def z234 : Cubes := z229.append 467 z230
theorem z234Ok : Solved pMidNine .post 77 744 z234 :=
  z229Ok.append z230Ok
def z235 : Cubes := z231.append 294 z224
theorem z235Ok : Solved pMidNine .post 77 445 z235 :=
  z231Ok.append z224Ok
def z236 : Cubes := z232.append 886 z233
theorem z236Ok : Solved pMidNine .post 77 1307 z236 :=
  z232Ok.append z233Ok
def z237 : Cubes := z234.append 744 z235
theorem z237Ok : Solved pMidNine .post 77 1189 z237 :=
  z234Ok.append z235Ok
def z238 : Cubes := z236.append 1307 z237
theorem z238Ok : Solved pMidNine .post 77 2496 z238 :=
  z236Ok.append z237Ok
def z239 : Cubes := (q20xInput.drop 116)
theorem z239Ok : Solved pMidNine .post 78 108 z239 :=
  (q20xDone.slice (a:=116) (m:=108) (by decide +kernel)).of_first
def z240 : Cubes := q21xInput
theorem z240Ok : Solved pMidNine .post 78 224 z240 :=
  q21xDone.of_first
def z241 : Cubes := q22xInput
theorem z241Ok : Solved pMidNine .post 78 224 z241 :=
  q22xDone.of_first
def z242 : Cubes := q23xInput
theorem z242Ok : Solved pMidNine .post 78 224 z242 :=
  q23xDone.of_first
def z243 : Cubes := (q24xInput.drop 0)
theorem z243Ok : Solved pMidNine .post 78 88 z243 :=
  (q24xDone.slice (a:=0) (m:=88) (by decide +kernel)).of_first
def z244 : Cubes := (q46xInput.drop 163)
theorem z244Ok : Solved pMidNine .post 78 53 z244 :=
  (q46xDone.slice (a:=163) (m:=53) (by decide +kernel)).of_first
def z245 : Cubes := (q49xInput.drop 22)
theorem z245Ok : Solved pMidNine .post 78 9 z245 :=
  (q49xDone.slice (a:=22) (m:=9) (by decide +kernel)).of_first
def z246 : Cubes := (q60xInput.drop 230)
theorem z246Ok : Solved pMidNine .post 78 26 z246 :=
  (q60xDone.slice (offset:=230) (m:=26) (by decide +kernel)).apply (z238Ok.routeTo (v:=(q60xLeft.drop 230)) (code:=0x080e080c08080806001b0802001507ff07fe094304e7001307f707f507f004e5000c07eb07ea093807e3000807e104df0932092c) (by decide +kernel) (by decide +kernel)) (z238Ok.routeTo (v:=(q60xRight.drop 230)) (code:=0x0020080d001e0807001c001a001908010800094504e80014001107f607f1093f000f07ec000b093a000a000907e200070934092e) (by decide +kernel) (by decide +kernel))
def z247 : Cubes := q61xInput
theorem z247Ok : Solved pMidNine .post 78 256 z247 :=
  q61xDone.apply (z238Ok.routeTo (v:=q61xLeft) (code:=0x0394039203900387038503830381037a037803760374036a036803660364035c035a03580356034c034a03480346033e033c033a0338032e032c032a03220320031e03140312031003080306030402fa02f802f002ee02e402e202da02d802ce02c602bc02b40241023f02340233021302100206020501fa01f601f001e801e601e301e101dc01d901d801d201ce01c901c801c201c001bd01bb01b701b601b301b201b001ae01aa01a801a301a2019c019a0198019501930191018e018d018a087f0188018601820180017c017b0178017701730171087c016e016c087b0168016701640163087a0879015f015d015b01590156015501520151014f014d0878014a0148087701420141013e013d0876087501340132012f012d012a012901260125012301210874011c011a0873011401130110010f0872087101050870010100ff00fb00fa00f700f600f400f2086f00ec00ea086e00e3094b00e000df086d086c00d7086b00d2086a00cc00cb00c600c500c100bf086900ba00b8086800b300b000af0867086600a7086500a20864009d00980097009300910863008a08620083086108600077085f006f085e006900640063005d0059085c0054085908560855004d084e084c084a0848004308440843003f003c003b083c083a00370036083508330033082f082e082b082a002d082308210028081c0025081608150021) (by decide +kernel) (by decide +kernel)) (z238Ok.routeTo (v:=q61xRight) (code:=0x0395039303910388038603840382037b037903770375036b036903670365035d035b03590357034d034b03490347033f033d033b0339032f032d032b03230321031f03150313031103090307030502fb02f902f102ef02e502e302db02d902cf02c702bd02b50242024002360235021402110208020701fb01f701f101e901e701e401e201dd01db01da01d301cf01cb01ca01c301c101be01bc01b901b801b501b401b101af01ab01a901a501a4019d019b01990196019401920190018f018c018b0189018701830181017e017d017a0179017401720170016f016d016b016a016901660165016201610160015e015c015a01580157015401530150014e014c014b01490147014401430140013f013c013b013501330130012e012c012b01280127012401220120011d011b01190116011501120111010e010d010601040102010000fd00fc00f900f800f500f300f100ed00eb00e900e500e400e200e100de00dd00d800d600d300d100ce00cd00ca00c900c200c000be00bb00b900b700b400b200b100ae00ad00a800a600a300a1009e009c009b009400920090008b0089008400820081007800750070006d006a00660065005e005b085d0056085a00520051004e004c084d004908490046084608450040003e003d083d083b0039003808360834003400320031082d082c002e002b08220029081d0514081808170022) (by decide +kernel) (by decide +kernel))
def z248 : Cubes := (q62xInput.drop 0)
theorem z248Ok : Solved pMidNine .post 78 117 z248 :=
  (q62xDone.slice (offset:=0) (m:=117) (by decide +kernel)).apply (z238Ok.routeTo (v:=(q62xLeft.drop 0)) (code:=0x09bc09260925092409b809210920091f09b4091b091a091909b009160915091409ac091004a704a509a8090d049e049c09a409090495049309a00906048c048a099c090204830481099808ff047a0478099408fc0471046f099008f904680466098c0460045e045c09880456045404520984044c044a0448098004420440043e097b04390437043509760430042e042c0971042504230421096c041c041a04180410040e040c040a04040402040003fe03f603f403f203f003ea03e803e603e403db03d903d703d503ce03cc03ca03c803bf03bd03bb03b903b203b003ae03ac03a303a1039f039d0396) (by decide +kernel) (by decide +kernel)) (z238Ok.routeTo (v:=(q62xRight.drop 0)) (code:=0x04c604c504c404c304bf04be04bd04bc04b804b704b604b504b104b004af04ae04aa04a904a804a604a104a0049f049d0498049704960494048f048e048d048b0486048504840482047d047c047b04790474047304720470046b046a0469046704620461045f045d0458045704550453044e044d044b0449044404430441043f043b043a0438043604320431042f042d0427042604240422041e041d041b04190411040f040d040b04050403040103ff03f703f503f303f103eb03e903e703e503dc03da03d803d603cf03cd03cb03c903c003be03bc03ba03b303b103af03ad03a403a203a0039e0397) (by decide +kernel) (by decide +kernel))
def z249 : Cubes := (q74xInput.drop 38)
theorem z249Ok : Solved pMidNine .post 78 218 z249 :=
  (q74xDone.slice (offset:=38) (m:=218) (by decide +kernel)).apply (z238Ok.routeTo (v:=(q74xLeft.drop 38)) (code:=0x025e025d0519025a02580256025402510250024d024c024a0248024502440518023d023b023802370231022f022c022b051702280226022402220220021d021c021a02180216051607430740020d020b0209073d073c020101ff01fd051501f801f401f201ed01ec01ea072b072801de0725072401d401d001cc01c501c4070f070c0707070601ac01a6019f019e06f006ec06e706e606e106dd06d806d706cd06c906c406c306bd06b806b206b106a9014506a60138013706a206a1069c069806920691011e068901170686010a010906820681067d06790674067300ef066b00e7066800da00d90664066300d4065d00cf065800c400c30652065100bc064900b5064500aa00a90640063f00a40639009f063400960095062d062c008e06220087061e007e007d061706160074060e006c06080062006105ff05fe005a05ee05eb005505e605e305de05dd05d805d7004a00470042004105aa05a404f704f5059e059d04f304f10592002704ef0024002304ed04eb056c056604ea04e90560001609470944055505530550054b054905460941093e000d053f053e05390538093c09390936093305120930092d0003092a04cc) (by decide +kernel) (by decide +kernel)) (z238Ok.routeTo (v:=(q74xRight.drop 38)) (code:=0x0260025f025c025b02590257025502530252024f024e024b0249024702460243023e023c023a023902320230022e022d022a02290227022502230221021f021e021b0219021702150212020f020e020c020a020402030202020001fe01fc01f901f501f301ef01ee01eb01e501e001df01d701d601d501d101cd01c701c601bf01ba0709070801ad01a701a101a006f106ed06e906e80185017f0176017506ce06ca06c606c506be06b906b406b306aa014606a7013a013906a406a3069d069906940693011f068a01180687010c010b06840683067e067a0676067500f0066c00e8066900dc00db0666066500d5065e00d0065900c800c70654065300bd064a00b6064600ac00ab0642064100a5063a00a00635009a0099062f062e008f06230088061f0080007f061a06190076060f006e06090068006706010600005c005805ed0057005305e50050004f05dc05db004b004800450044003a003504f804f60030002f04f404f2002c002a04f00026057f04ee04ec001f001d094a094900180017094809460012055405520010054a054809420940000e05410540053d053c093d093b0937093505130931092f0004092b0929) (by decide +kernel) (by decide +kernel))
def z250 : Cubes := (q75xInput.drop 0)
theorem z250Ok : Solved pMidNine .post 78 209 z250 :=
  (q75xDone.slice (offset:=0) (m:=209) (by decide +kernel)).apply (z238Ok.routeTo (v:=(q75xLeft.drop 0)) (code:=0x09bf04c709bd09bb04c009b909b704b909b509b304b209b109af04ab09ad09ab04a209a909a7049909a509a3049009a1099f0487099d099b047e09990997047509950993046c0991098f0463098d098b045909890987044f0985098304450981097e043c097c097904330977042a097404280972096f041f096d04160414096a04120968040809660406096403fc03fa096203f8096003ee095e03ec095c03e203e0095a03de03dd03d3095703d103d003c603c4095403c203c103b7095103b503b403aa03a803a703a5039b039a0398038e038c038b0389037f037e037c0372036f036e036c03610360035e035403510350034e0343034203400336033303320330032703260324031c031903180316030d030c030a030202ff02fe02fc02f502f402f202ec02e902e802e602df02de02dc02d602d302d202d002cb02ca02c802c402c102c002be02b902b802b602b202af02ae02ac02a902a802a502a402a2029f029e029c02990298029602930292028f028e028c028902880286028402820280027e027b027a0277027602740272026f026e051a026b02690266026502630261) (by decide +kernel) (by decide +kernel)) (z238Ok.routeTo (v:=(q75xRight.drop 0)) (code:=0x04c904c809be04c204c109ba04bb04ba09b604b404b309b204ad04ac09ae04a404a309aa049b049a09a60492049109a204890488099e0480047f099a047704760996046e046d099204650464098e045b045a098a045104500986044704460982097f043d097d097a04340978042b09750429097309700420096e04170415096b04130969040909670407096503fd03fb096303f9096103ef095f03ed095d03e303e1095b03df095903d4095803d2095603c703c5095503c3095303b8095203b6095003ab094f03a903a6094e039c0399038f094d038d038a094c0380037d037303710370036d03630362035f035503530352034f0345034403410337033503340331032903280325031d031b031a0317030f030e030b03030301030002fd02f702f602f302ed02eb02ea02e702e102e002dd02d702d502d402d102cd02cc02c902c502c302c202bf02bb02ba02b702b302b102b002ad02ab02aa02a702a602a302a102a0029d029b029a02970295029402910290028d028b028a0287028502830281027f027d027c027902780275027302710270026d026c026a0268026702640262) (by decide +kernel) (by decide +kernel))
def z251 : Cubes := (q87xInput.drop 161)
theorem z251Ok : Solved pMidNine .post 78 95 z251 :=
  (q87xDone.slice (offset:=161) (m:=95) (by decide +kernel)).apply (z238Ok.routeTo (v:=(q87xLeft.drop 161)) (code:=0x059508280593082608240588058705860585058405830582081b05810580081a0819057d057b057905770575057305710813056f056d0811080f05650564056308050562056108040803055e055c055a07fc0558055607fa07f805470545054407ef054307ee054207ed04e4053a0536053407e8053207e6053007e4052f04e105280527052607dd052507dc052407db052304de00060520000507d904dd07d704dc04db051b07d4000204d2000104d104d004cf04ce04cd05110510050f) (by decide +kernel) (by decide +kernel)) (z238Ok.routeTo (v:=(q87xRight.drop 161)) (code:=0x0596082905940827082505910590058f058e058d058c058b0820058a0589081f081e057e057c057a057805760574057208140570056e08120810056b056a0569080b05680567080a0809055f055d055b07fd0559055707fb07f90551054f054e07f4054d07f3054c07f204e6053b0537053507e9053307e7053107e504e304e2052e052d052c07e0052b07df052a07de052904e005220521051f07da051e07d8051d07d6051c07d504da04d904d804d704d604d504d404d3000004cb04ca) (by decide +kernel) (by decide +kernel))
def z252 : Cubes := q88xInput
theorem z252Ok : Solved pMidNine .post 78 256 z252 :=
  q88xDone.apply (z238Ok.routeTo (v:=q88xLeft) (code:=0x08bd0799079808bb0796079408b90791079008b7078e078c08b50789078808b30786078408b10781078008af077e077c08ad0779077808ab0776077408a90771077008a7076e076c08a50769076808a30766076408a10760075f075e089f075c075a0758089d07550754089b075207500899074c074b074a08970748074607440895073f073e0893073a07380891073407330732088f0730072e072c088d07270726088b072207200889071b071a07190718088707160714071207100885070b070a088307040702088106fd06fc06fb06fa06f806f606f406f206eb06ea088006e406e2087d06dc06db06da06d906d506d306d106cf06c806c706c106bf06b706b606b506af06ad06ab06a5069f069e069706960695068f068d068b0685067f01070678067700fe0671066f066d066700e60661065f065706560655064f064d064b050d06440643063d063b050b0633063206310630062a06280626062400860085061d061c061b0618007a0614061205080610006b06070606060506040505060306020504005f05fc05fa05f805f605f505f3050105f105ef05e405e205e1085805e005df04fe085705d905d505d3085305d105cf0851084f05c505c405c305c205c105c005bf05be084705bd04fb04fa05bb05b905b705b505b305b105af05ad084105ab0840083e05a305a205a105a00832059f08310830059b05990597) (by decide +kernel) (by decide +kernel)) (z238Ok.routeTo (v:=q88xRight) (code:=0x08be079b079a08bc0797079508ba0793079208b8078f078d08b6078b078a08b40787078508b20783078208b0077f077d08ae077b077a08ac0777077508aa0773077208a8076f076d08a6076b076a08a40767076508a207630762076108a0075d075b0759089e07570756089c07530751089a074f074e074d08980749074707450896074207410894073b0739089207370736073508900731072f072d088e072a0729088c07230721088a071f071e071d071c088807170715071307110886070e070d08840705070308820701070006ff06fe06f906f706f506f306ef06ee019706e506e3087e06e006df06de018406d606d406d206d006cc06cb06c206c006bc06bb06ba06b006ae06ac06a806a00136069b069a01310690068e068c068806800108067c067b010306720670066e066a00ee06620660065c065b065a0650064e064c050e06480647063e063c050c063806370636050a062b062906270625008d008c062106200509007c007b061506130079061100730072060d0071060c0507060b060a0506006005fd05fb05f905f7050305f4050205f205f005ec05ea05e9085b05e805e7050004ff05da05d605d4085405d205d00852085005ce05cd05cc05cb05ca05c905c805c7084b05c604fd04fc05bc05ba05b805b605b405b205b005ae084205ac04f9083f05a905a805a705a6083905a508380837059c059a0598) (by decide +kernel) (by decide +kernel))
def z253 : Cubes := (q89xInput.drop 0)
theorem z253Ok : Solved pMidNine .post 78 71 z253 :=
  (q89xDone.slice (offset:=0) (m:=71) (by decide +kernel)).apply (z238Ok.routeTo (v:=(q89xLeft.drop 0)) (code:=0x09270922091c091709130911090e090a090709050903090008fd08fa08f708f508f308f107d208ef07d008ed07ce08eb07cc08e907ca08e707c808e507c608e307c408e107c208df07c008dd07be08db07bc08d907ba08d707b808d507b608d307b408d107b208cf07b008cd07ae08cb07ac08c907aa08c707a808c507a608c307a408c107a107a008bf079e079c) (by decide +kernel) (by decide +kernel)) (z238Ok.routeTo (v:=(q89xRight.drop 0)) (code:=0x09280923091d0918091e0912090f090b0908090c0904090108fe08fb08f808f608f408f207d308f007d108ee07cf08ec07cd08ea07cb08e807c908e607c708e407c508e207c308e007c108de07bf08dc07bd08da07bb08d807b908d607b708d407b508d207b308d007b108ce07af08cc07ad08ca07ab08c807a908c607a708c407a508c207a307a208c0079f079d) (by decide +kernel) (by decide +kernel))
def z254 : Cubes := z239.append 108 z240
theorem z254Ok : Solved pMidNine .post 78 332 z254 :=
  z239Ok.append z240Ok
def z255 : Cubes := z241.append 224 z242
theorem z255Ok : Solved pMidNine .post 78 448 z255 :=
  z241Ok.append z242Ok
def z256 : Cubes := z243.append 88 z244
theorem z256Ok : Solved pMidNine .post 78 141 z256 :=
  z243Ok.append z244Ok
def z257 : Cubes := z245.append 9 z246
theorem z257Ok : Solved pMidNine .post 78 35 z257 :=
  z245Ok.append z246Ok
def z258 : Cubes := z247.append 256 z248
theorem z258Ok : Solved pMidNine .post 78 373 z258 :=
  z247Ok.append z248Ok
def z259 : Cubes := z249.append 218 z250
theorem z259Ok : Solved pMidNine .post 78 427 z259 :=
  z249Ok.append z250Ok
def z260 : Cubes := z251.append 95 z252
theorem z260Ok : Solved pMidNine .post 78 351 z260 :=
  z251Ok.append z252Ok
def z261 : Cubes := z254.append 332 z255
theorem z261Ok : Solved pMidNine .post 78 780 z261 :=
  z254Ok.append z255Ok
def z262 : Cubes := z256.append 141 z257
theorem z262Ok : Solved pMidNine .post 78 176 z262 :=
  z256Ok.append z257Ok
def z263 : Cubes := z258.append 373 z259
theorem z263Ok : Solved pMidNine .post 78 800 z263 :=
  z258Ok.append z259Ok
def z264 : Cubes := z260.append 351 z253
theorem z264Ok : Solved pMidNine .post 78 422 z264 :=
  z260Ok.append z253Ok
def z265 : Cubes := z261.append 780 z262
theorem z265Ok : Solved pMidNine .post 78 956 z265 :=
  z261Ok.append z262Ok
def z266 : Cubes := z263.append 800 z264
theorem z266Ok : Solved pMidNine .post 78 1222 z266 :=
  z263Ok.append z264Ok
def z267 : Cubes := z265.append 956 z266
theorem z267Ok : Solved pMidNine .post 78 2178 z267 :=
  z265Ok.append z266Ok
def z268 : Cubes := (q24xInput.drop 88)
theorem z268Ok : Solved pMidNine .post 79 136 z268 :=
  (q24xDone.slice (a:=88) (m:=136) (by decide +kernel)).of_first
def z269 : Cubes := (q25xInput.drop 0)
theorem z269Ok : Solved pMidNine .post 79 162 z269 :=
  (q25xDone.slice (a:=0) (m:=162) (by decide +kernel)).of_first
def z270 : Cubes := (q46xInput.drop 216)
theorem z270Ok : Solved pMidNine .post 79 8 z270 :=
  (q46xDone.slice (a:=216) (m:=8) (by decide +kernel)).of_first
def z271 : Cubes := q47xInput
theorem z271Ok : Solved pMidNine .post 79 1 z271 :=
  q47xDone.of_first
def z272 : Cubes := (q48xInput.drop 0)
theorem z272Ok : Solved pMidNine .post 79 70 z272 :=
  (q48xDone.slice (a:=0) (m:=70) (by decide +kernel)).of_first
def z273 : Cubes := (q49xInput.drop 31)
theorem z273Ok : Solved pMidNine .post 79 8 z273 :=
  (q49xDone.slice (a:=31) (m:=8) (by decide +kernel)).of_first
def z274 : Cubes := (q62xInput.drop 117)
theorem z274Ok : Solved pMidNine .post 79 139 z274 :=
  (q62xDone.slice (offset:=117) (m:=139) (by decide +kernel)).apply (z267Ok.routeTo (v:=(q62xLeft.drop 117)) (code:=0x05d901c301c107ec05d601b901b707e905d301b001ae07e605d001a701a507e1019d019b019907dc01920190018e07d901870185018307d6017e017c017a01760174016e016c016a016801620160015e015c015807cb01530151014f07c8014a0148014601420140013a013801360134012e012c012a012801240120011e011c011a011401120110010e010a0108010100ff00fd00fb00f400f200f000ec00e900e400e200e000dc00da00d800d600d200d000c500b800a900a500a2009600880079007700560053003f038e003603870385002e03830381002c037f0028037d055b037b002300220557037900200378001c05500017054c0014054800120540000e0539000b0537053406e006df0531036603650364) (by decide +kernel) (by decide +kernel)) (z267Ok.routeTo (v:=(q62xRight.drop 117)) (code:=0x01c501c401c201bc01bb01ba01b801b301b201b101af01aa01a901a801a6019f019e019c019a019401930191018f01890188018601840180017f017d017b01770175016f016d016b016901630161015f015d01590155015401520150014c014b0149014701430141013b013901370135012f012d012b012901250121011f011d011b011501130111010f010b01090102010000fe00fc00f500f300f100ed00ea00e500e300e100dd00db00d900d700d300d100c600b900aa00a600a300970089007a00780057005400400039003703880386003203840382002d03800029037e055c037c002600250558037a00210554001e05510019054d0016054900130541000f053a000d0538053506e306e1053206dd06dc0399) (by decide +kernel) (by decide +kernel))
def z275 : Cubes := (q63xInput.drop 0)
theorem z275Ok : Solved pMidNine .post 79 209 z275 :=
  (q63xDone.slice (offset:=0) (m:=209) (by decide +kernel)).apply (z267Ok.routeTo (v:=(q63xLeft.drop 0)) (code:=0x088106db06d9088006d806d6087f06d506d3087e06d206d0087c06cf06cd087b06cc06ca087a06c906c7087906c606c4087706c306c1087606c006be087506bd06bb087406ba06b8087306b706b5087206b406b2087106b106af087006ae06ac086e06ab06a9086c06a806a6086a06a406a2086806a1069f0866069c069a0864069806960862069306910860068f068d085e068a0688085c06860684085a0681067f0858067d067b0856067906770854067606740852067206700850066f066d084e066b0669084c06680666084a0664066208480661065f0846065d065b0844065a0658084206560654084006530651083d064f064d083a064c064a08370648064608340645064308310641063f082e063e063c082b063a0638082806370635082506330631062f0822062e062c062a081f062806260624081c06230621061f0819061b061a0618081606150614061208130610060f060d0810060c060b0609080c060506040602080805ff05fe05fc080505fa05f905f7080205f605f505f307fe05ef05ee05ed07fa05ea05e905e807f705e405e305e207f405df05de05dd07f0) (by decide +kernel) (by decide +kernel)) (z267Ok.routeTo (v:=(q63xRight.drop 0)) (code:=0x0361036006da035d035c06d70357035606d40353035206d1034c034b06ce0348034706cb0342034106c8033e033d06c50337033606c20333033206bf032d032c06bc0329032806b90321032006b6031d031c06b30317031606b00313031206ad030a030906aa0305030406a702fe02fd06a302f902f806a002f2069d069b02ee0699069702e80694069202e40690068e02dc068b068902d60687068502d00682068002cc067e067c02c402c3067802bd02bc067502b402b3067102ad02ac066e02a402a3066a029d029c0667029402930663028d028c066002840283065c027d027c0659027402730655026d026c065202650264064e025f025e064b02570256064702510250064402490248064002420241063d023b023a0639023402330636022d022c0632063002270226062d062b0221022006270625021b021a062206200215021402130619020e020d020c0613020702060205060e020001ff01fe060a01fa01f901f8060301f401f301f205fd01ed01ec01eb05f801e601e501e405f401e001df01de01dd01d901d801d701d601d301d201d101d001cd01cc01cb01ca01c6) (by decide +kernel) (by decide +kernel))
def z276 : Cubes := (q75xInput.drop 209)
theorem z276Ok : Solved pMidNine .post 79 47 z276 :=
  (q75xDone.slice (offset:=209) (m:=47) (by decide +kernel)).apply (z267Ok.routeTo (v:=(q75xLeft.drop 209)) (code:=0x0728072507240721071f071e0375001a071c071907170716037207140711070f070e03b1070c0709070807060705036a0703070006ff06fd06fc036906f906f606f506f306f2053606ef06ec06eb06e906e8039c06e506e2039a06de0367) (by decide +kernel) (by decide +kernel)) (z267Ok.routeTo (v:=(q75xRight.drop 209)) (code:=0x072907270726072307220720037603bc071d071b071a07180373071507130712071003b2070d070b070a070703ac036b07040702070106fe03a806fb06fa06f806f706f403a306f106f006ee06ed06ea03a206e706e606e4039b00010000) (by decide +kernel) (by decide +kernel))
def z277 : Cubes := q76xInput
theorem z277Ok : Solved pMidNine .post 79 256 z277 :=
  q76xDone.apply (z267Ok.routeTo (v:=q76xLeft) (code:=0x082c02390236023508290232022f022e0826022902280823022302220820021d021c081d02170216081a0210020f0817020902080814020202010811080f01fb080d080b01f5080901ef01ee080601e801e70803080101e107ff07fd01da07fb01d407f801ce07f507f301c707f107ef01bd07ed01b407ea01ab07e701a207e401a007e2019707df019507dd018c018a07da018107d70178017207d4017007d2016607d0016407ce015a015607cc014d07c90144013e07c6013c07c4013207c2013007c00126012207be011607bc010c010607ba0104010300f907b700f700f600ee00e700e600de07b300d400ce07b100cc00cb00c800c700c307ae00c100c000bd00bc00ba00b600b500b200b100af07aa00ac00ab00a7009f07a8009d009c00990098009207a50090008f008c008b03a1008607a200830082008007a0007d007c03a00075079e007303980070006f006d079b006b079900680067039f006207970060005f005a079500580396039e00510792004f0790004d004c0049078e0047078c00450393078a07880041039103eb003a078507830390038f039d077f077c077b0779038c038b077607730772076f038a0389076c076907670766002f07640761075f075e075c0759075807560753075203d50750074d074c074a0747074607440742073f073e073c073a07370736073407310730072d072b072a001d) (by decide +kernel) (by decide +kernel)) (z267Ok.routeTo (v:=q76xRight) (code:=0x082d048a02380237082a0489023102300827022b022a0824022502240821021f021e081e02190218081b021202110818020b020a081502040203081201fd01fc080e01f701f6080a01f101f0080701ea01e9080401e301e2080001dc01db07fc01d507f901cf07f601c901c807f201bf01be07ee01b507eb01ac07e801a307e501a107e3019807e0019607de018d018b07db018207d80179017307d5017107d3016707d1016507cf015b015707cd014e07ca0145013f07c7013d07c5013307c3013107c10127012307bf011707bd010d010707bb010507b900fa07b800f807b600ef00e807b500df07b400d500cf07b200cd07b000ca00c900c407af00c207ad00bf00be00bb00b707ac00b400b300b007ab00ae00ad00a800a007a9009e07a7009b009a009307a6009107a4008e008d008a008707a300850084008107a1007f007e007b0076079f0074079d00720071006e079c006c079a006a006900660063079800610397005b07960059079400550052079300500791004e0395004a078f0048078d00460394078b078903920787003e003d078607840782078100380780077e077d077a038d077807770775077407710770076e076d076b076a076800330765076307620760075d075b075a075707550754002a0751074f074e074b074907480745074307410740073d073b07390738073507330732072f072e072c03bf) (by decide +kernel) (by decide +kernel))
def z278 : Cubes := (q77xInput.drop 0)
theorem z278Ok : Solved pMidNine .post 79 170 z278 :=
  (q77xDone.slice (offset:=0) (m:=170) (by decide +kernel)).apply (z267Ok.routeTo (v:=(q77xLeft.drop 0)) (code:=0x0362052f035e052b035a03580527035405230350087d034d051f0349051b034503430517033f0513033b08780338050f0334050b0330032e0507032a050303260324032204ff031e04fb031a031804f7031404f30310030e030b086f04ef0306086d04eb030202ff086b04e702fa086904e302f602f4086704df02f0086504db02ec02ea086304d702e6086104d302e202df02de085f04cf02d902d8085d04cb02d402d2085b04c702ce085904c302ca02c702c5085704bf02c002be085504bb02ba02b702b5085304b702b002ae085104b302aa02a702a5084f04af02a0029e084d04ab029a02970295084b04a70290028e084904a3028a028702860847049f0280027f0845049c027a02770276084304990270026f08410496026a02670266083e049302610260083b0491025c025902580838048f025302520835048d024e024b024a0832024702440243082f0240023d023c) (by decide +kernel) (by decide +kernel)) (z267Ok.routeTo (v:=(q77xRight.drop 0)) (code:=0x03630530035f052c035b03590528035505240351034f034e0520034a051c03460344051803400514033c033a033905100335050c0331032f0508032b05040327032503230500031f04fc031b031904f8031504f40311030f030d030c04f00308030704ec03030301030004e802fc02fb04e402f702f502f304e002f102ef04dc02ed02eb02e904d802e702e504d402e302e102e002dd04d002db02da02d704cc02d502d302d104c802cf02cd04c402cb02c902c802c604c002c202c102bf04bc02bb02b902b802b604b802b202b102af04b402ab02a902a802a604b002a202a1029f04ac029b02990298029604a802920291028f04a4028b02890288028504a002820281027e049d027b027902780275049a02720271026e0497026b02690268083f049402630262083c0492025d025b025a08390490025502540836048e024f024d024c0833048c024602450830048b023f023e) (by decide +kernel) (by decide +kernel))
def z279 : Cubes := (q89xInput.drop 71)
theorem z279Ok : Solved pMidNine .post 79 185 z279 :=
  (q89xDone.slice (offset:=71) (m:=185) (by decide +kernel)).apply (z267Ok.routeTo (v:=(q89xLeft.drop 71)) (code:=0x0468046705c6046505c404610460045f05c2045d045b05c00458045705be0455045305bc044f044e044d05ba044b04490447011805b80444044305b60441043f05b4043b043a043905b205b104370435043305af05ad0430042f05ab042d042b05a904270426042505a605a504230421041f05a305a1041c041b00a1059f041904170094059d041304120411059a0599040f040d040b05970595040804070592059104050403058f058d03ff03fe006403fd058a0589005e03fa005c03f80587058503f503f405820581004b03f1057f057d0043004203ed03ec057a0579003b03e90577057503e603e505720571003503e2056f056d0034056903de03dd05680567003003db05650563002b03d7056103d6055f03d3002703cd03cc03cb055d03ca03c903c7055903c5001f03c1055503c0055203bd03740018054e03b903b80015054a03b503b3036e036d036c00110544001003ad0543054203ab03a9053d053b000a0009000803a40005000400030002) (by decide +kernel) (by decide +kernel)) (z267Ok.routeTo (v:=(q89xRight.drop 71)) (code:=0x046a046905c7046605c504640463046205c3045e045c05c1045a045905bf0456045405bd04520451045005bb044c044a0448011905b90446044505b70442044005b5043e043d043c00eb05b304380436043405b005ae0432043105ac042e042c05aa042a0429042805a805a704240422042005a405a2041e041d00a405a0041a04180095059e041604150414059c059b0410040e040c05980596040a040905940593040604040590058e0402040100650400058c058b03fc03fb005d03f90588058603f703f60584058303f303f20580057e03f0004403ef03ee057c057b003c03ea0578057603e803e70574057303e403e30570056e03e1056c03e003df056b056a003103dc0566056403da03d9056203d8056003d403d203d103d003cf055e03ce002403c8055a03c603c403c3055603c2055303be0377001b054f03bb03ba03b7054b03b603b403710370036f03b0054703af03ae05460545053f03aa053e053c000c03a703a603a50007053300060368) (by decide +kernel) (by decide +kernel))
def z280 : Cubes := (q90xInput.drop 0)
theorem z280Ok : Solved pMidNine .post 79 83 z280 :=
  (q90xDone.slice (offset:=0) (m:=83) (by decide +kernel)).apply (z267Ok.routeTo (v:=(q90xLeft.drop 0)) (code:=0x052a052905220521051a051905120511050a05090502050104fa04f904f204f104ea04e904e204e1069e04da04d904d204d1068c04ca04c904c204c1067a04ba04b904b204b1066c04aa04a904a204a1065e049b0495065006420634061e061c06160608060606000487048505f205f005eb048305e5048105e005dc047f05da01c005d7047b047a05d401ad047705d101a4047505ce047305cc0470046f05ca046d046b05c8) (by decide +kernel) (by decide +kernel)) (z267Ok.routeTo (v:=(q90xRight.drop 0)) (code:=0x052e052d05260525051e051d05160515050e050d0506050504fe04fd04f604f504ee04ed04e604e506a504de04dd04d604d5069504ce04cd04c604c5068304be04bd04b604b5067304ae04ad04a604a50665049e049806570649063b0629061d06170611060706010488048605fb05f105ec048405e6048205e105e7048005db047e05d8047d047c05d50479047805d201b6047605cf047405cd0472047105cb046e046c05c9) (by decide +kernel) (by decide +kernel))
def z281 : Cubes := z268.append 136 z269
theorem z281Ok : Solved pMidNine .post 79 298 z281 :=
  z268Ok.append z269Ok
def z282 : Cubes := z270.append 8 z271
theorem z282Ok : Solved pMidNine .post 79 9 z282 :=
  z270Ok.append z271Ok
def z283 : Cubes := z272.append 70 z273
theorem z283Ok : Solved pMidNine .post 79 78 z283 :=
  z272Ok.append z273Ok
def z284 : Cubes := z274.append 139 z275
theorem z284Ok : Solved pMidNine .post 79 348 z284 :=
  z274Ok.append z275Ok
def z285 : Cubes := z276.append 47 z277
theorem z285Ok : Solved pMidNine .post 79 303 z285 :=
  z276Ok.append z277Ok
def z286 : Cubes := z278.append 170 z279
theorem z286Ok : Solved pMidNine .post 79 355 z286 :=
  z278Ok.append z279Ok
def z287 : Cubes := z281.append 298 z282
theorem z287Ok : Solved pMidNine .post 79 307 z287 :=
  z281Ok.append z282Ok
def z288 : Cubes := z283.append 78 z284
theorem z288Ok : Solved pMidNine .post 79 426 z288 :=
  z283Ok.append z284Ok
def z289 : Cubes := z285.append 303 z286
theorem z289Ok : Solved pMidNine .post 79 658 z289 :=
  z285Ok.append z286Ok
def z290 : Cubes := z287.append 307 z288
theorem z290Ok : Solved pMidNine .post 79 733 z290 :=
  z287Ok.append z288Ok
def z291 : Cubes := z289.append 658 z280
theorem z291Ok : Solved pMidNine .post 79 741 z291 :=
  z289Ok.append z280Ok
def z292 : Cubes := z290.append 733 z291
theorem z292Ok : Solved pMidNine .post 79 1474 z292 :=
  z290Ok.append z291Ok
def z293 : Cubes := (q25xInput.drop 162)
theorem z293Ok : Solved pMidNine .post 80 62 z293 :=
  (q25xDone.slice (a:=162) (m:=62) (by decide +kernel)).of_first
def z294 : Cubes := q26xInput
theorem z294Ok : Solved pMidNine .post 80 31 z294 :=
  q26xDone.of_first
def z295 : Cubes := (q48xInput.drop 70)
theorem z295Ok : Solved pMidNine .post 80 86 z295 :=
  (q48xDone.slice (a:=70) (m:=86) (by decide +kernel)).of_first
def z296 : Cubes := (q49xInput.drop 39)
theorem z296Ok : Solved pMidNine .post 80 9 z296 :=
  (q49xDone.slice (a:=39) (m:=9) (by decide +kernel)).of_first
def z297 : Cubes := q50xInput
theorem z297Ok : Solved pMidNine .post 80 1 z297 :=
  q50xDone.of_first
def z298 : Cubes := (q63xInput.drop 209)
theorem z298Ok : Solved pMidNine .post 80 47 z298 :=
  (q63xDone.slice (offset:=209) (m:=47) (by decide +kernel)).apply (z292Ok.routeTo (v:=(q63xLeft.drop 209)) (code:=0x0506034c034a0348034603440340033e04f8033b0339033704f4033503330331032f032d032a032803240322031d031b0319031703150313030f030d030803060302030002fd02fb02f802f602f202f002ec02ea02e602e402e002dd0000) (by decide +kernel) (by decide +kernel)) (z292Ok.routeTo (v:=(q63xRight.drop 209)) (code:=0x0507034d034b0349034703450341033f04f9033c033a033804f50336033403320330032e032b032903250323031e031c031a0318031603140310030e030903070303030102fe02fc02f902f702f302f102ed02eb02e702e502e102de017b) (by decide +kernel) (by decide +kernel))
def z299 : Cubes := (q64xInput.drop 0)
theorem z299Ok : Solved pMidNine .post 80 170 z299 :=
  (q64xDone.slice (offset:=0) (m:=170) (by decide +kernel)).apply (z292Ok.routeTo (v:=(q64xLeft.drop 0)) (code:=0x04aa04a804a504a3049f049d049a049804940492048f048d048804850481047e047a047704730470046b046704630460045d045b04590457045404520450044e044b0449044704450440043c0439043704350433042e042a0427042504230421041c041800df0415041300dc0411040f040b040700ce0405040300cb0402040003fd03fa059203f903f7059103f603f403f103ee058f03ed03eb058e03ea03e803e503e2058a03e103df058903de03dc03da03d8058203d703d5058003d403d203d003ce057703cc03ca057503c803c603c303c1056c03be03bc056a03ba03b803b503b3056003b003ae055d03ac03aa03a703a5055103a203a0054e039e039c039903970541039403920390053e038e038c038a03870385038303810530037e037c037a052c0378037603740371036f036d036b051e036803660364051a03620360035e035b035903570355050a03520350034e) (by decide +kernel) (by decide +kernel)) (z292Ok.routeTo (v:=(q64xRight.drop 0)) (code:=0x01280127012601250123012201210120011d011b01190117048904860482047f047b047804740471046c0468046404610108045c01070458010604530105044f0102044a010004460441043d00f9043800f70434042f042b00ee042600ec0422041d041900e000de041400dd00db0410040c040800cf00cd040400cc00ca040103fe03fb00bc00bb03f800ba00b903f503f203ef00a900a803ec00a500a403e903e603e30094009303e00090008f03dd03db03d90080007f03d6007d007c03d303d103cf006f03cd03cb006d03c903c703c403c2006203bf03bd006003bb03b903b603b4005503b103af005203ad03ab03a803a6004903a303a10047039f039d039a0398003f039503930391003d038f038d038b03880386038403820531037f037d037b052d03790377037503720370036e036c051f036903670365051b03630361035f035c035a03580356050b03530351034f) (by decide +kernel) (by decide +kernel))
def z300 : Cubes := (q77xInput.drop 170)
theorem z300Ok : Solved pMidNine .post 80 86 z300 :=
  (q77xDone.slice (offset:=170) (m:=86) (by decide +kernel)).apply (z292Ok.routeTo (v:=(q77xLeft.drop 170)) (code:=0x003b053c053a053905370535053400350532052e052a05280527052505230522002d0520051c0518051505140512050f050e050c0508002505030501050004fd04fc0021033d04fa04f6001b04f104ef04ee04eb04ea0019001704e8032703260320031f0014018004e104df04de04db04da012d017f04d803120311030b030a012b017e04d104cf04cd04cb04c9017d04c504c304c204bf04be04bc04ba04b804b601850003000101820179) (by decide +kernel) (by decide +kernel)) (z292Ok.routeTo (v:=(q77xRight.drop 170)) (code:=0x003c053d0039053b05380037053600360533052f052b00320529052600300524002e0521051d051905170516051305110510050d0509002605050504050204ff04fe0022002004fb04f7001c04f304f204f004ed04ec001a001804e904e704e604e504e40015001304e304e204e004dd04dc012e001204d904d704d604d504d404d3012a04d204d004ce04cc04ca04c804c704c604c404c104c004bd04bb04b904b70186000400020183017a) (by decide +kernel) (by decide +kernel))
def z301 : Cubes := (q78xInput.drop 0)
theorem z301Ok : Solved pMidNine .post 80 223 z301 :=
  (q78xDone.slice (offset:=0) (m:=223) (by decide +kernel)).apply (z292Ok.routeTo (v:=(q78xLeft.drop 0)) (code:=0x02db02d805c002d502d205be04ab02cf02cc05bc02c902c605ba04a002c302c005b802bd02ba05b6049502b702b405b402b102ae05b2048a02ab02a805b002a502a205ae05ad029f029c05ab0299029605a905a80293029005a6028d028a05a405a30287028405a10281027e059f059e027b0278059c04420275043e0272059a0599026f026c00f604300269042c026600f105960263026000ea00e7041e025d00e4041a025a00e205950257025400d900d6040d025100d30409024e00d10594024b024700c800c503ff024300c203fc023f00c0059300bd023b023700b700b500b203f3023300af03f0022f00ad059000aa022b00a6022700a200a0009e03e70223009c009a03e4021f0098058b0095021b00910217008d008b008905870213008700850585020f008305840081020b007e0207007a00790077057d020300760074057a01ff00720579007001fb006e01f7006b006a0068057201f300670065056f01ef0063056d01e9006101e5005e0568005b056601e0005a0058056301dc0056056101d6055e01d20050055b004d055901cd05570555055401c9004a055201c3054f01bf0045054c054a054901ba05470545054401b700400542053f) (by decide +kernel) (by decide +kernel)) (z292Ok.routeTo (v:=(q78xRight.drop 0)) (code:=0x02dc02d905c102d602d305bf012902d002cd05bd02ca02c705bb012402c402c105b902be02bb05b7011f02b802b505b502b202af05b3011602ac02a905b102a602a305af011102a0029d05ac029a029705aa010c0294029105a7028e028b05a501090288028505a20282027f05a00104027c0279059d00ff027600fd0273059b00fb0270026d059800f5026a00f30267059700f00264026100eb00e900e8025e00e600e5025b00e300e10258025500da00d800d7025200d500d4024f00d200d0024c024800c900c700c6024400c400c3024000c100bf00be023c023800b800b600b400b3023400b100b0023000ae00ac00ab022c00a7022800a300a1009f058d0224009d009b058c0220009900970096021c00920218008e008c008a058802140088008605860210008400820583020c05810208007b057f0078057e0204057c0075057b020000730071057801fc057601f8006c05740069057301f405710066057001f00064056e01ea056b01e6005f0569005c056701e105650059056401dd0057056201d7055f01d30051055c004e055a01ce0558004c055601ca004b055301c4055001c00046054d0044054b01bb05480042054601b8004105430540) (by decide +kernel) (by decide +kernel))
def z302 : Cubes := (q90xInput.drop 83)
theorem z302Ok : Solved pMidNine .post 80 161 z302 :=
  (q90xDone.slice (offset:=83) (m:=161) (by decide +kernel)).apply (z292Ok.routeTo (v:=(q90xLeft.drop 83)) (code:=0x02d704b202d104ad04ac02cb04a702c504a204a102bf049c02b90497049602b3049102ad048c048b02a7048402a1047d047c029b04760295046f046e028f04660289045f045e02830456027d044d044c027704440271043b043a026b0432026504290428025f04200259041704160253040e024d040602460245023e023d02360235022e022d02260225021e021d02160215020e020d0206020501fe01fd01f601f501ee01ed03c001eb01e401e3005d01db01da03b201d8005301d101d0004f01c801c703a401c5004801be01bc01b601b5039601b3003e003a01b0038001ae00340033002f036a01aa002b01a9035400290027034201a60023001f01a4001d01a201a101a00016019d019c012f0198019701960011019301920305000f0191000e018e02fa000d000c018a02ef02ee000b00090007018702e302e200050181017c) (by decide +kernel) (by decide +kernel)) (z292Ok.routeTo (v:=(q90xRight.drop 83)) (code:=0x02da04b402d404af04b102ce04a902c804a404a602c2049e02bc0499049b02b6049302b0048e049002aa048702a404800483029e04790298047204750292046a028c046204650286045a028004510455027a04480274043f0443026e04360268042d043102620424025c041b041f025604120250040a024a024902420241023a023902320231022a022902220221021a021902120211020a02090202020101fa01f901f201f103c501ec01e801e701e201df01de03b701d9005401d501d401cf01cc01cb03a901c601c101c201bd01b90043039b01b401b201b10038038901af01ad01ac0031037301ab002c002a035d01a80028034301a7002401a50132001e032c01a30131019f0321019e01300199019b019a0195030c0194012c00100304018f019002ff018d018b018c02f502f40189000a0008018802e902e80006018402df) (by decide +kernel) (by decide +kernel))
def z303 : Cubes := (q93xInput.drop 0)
theorem z303Ok : Solved pMidNine .post 80 46 z303 :=
  (q93xDone.slice (offset:=0) (m:=46) (by decide +kernel)).apply (z292Ok.routeTo (v:=(q93xLeft.drop 0)) (code:=0x017704b5017404b3017104b0016e04ae016b01690167016501630161015f015d011e011c011a011801150114011301120110010f010e010d014f046d014c04690149010b0146010a01430141013f013d0103010100fa00f800ef00ed) (by decide +kernel) (by decide +kernel)) (z292Ok.routeTo (v:=(q93xRight.drop 0)) (code:=0x017801760175017301720170016f016d016c016a01680166016401620160015e015c015b015a0159015801570156015501540153015201510150014e014d014b014a014801470145014401420140013e013c013b0138013701340133) (by decide +kernel) (by decide +kernel))
def z304 : Cubes := (q94xInput.drop 0)
theorem z304Ok : Solved pMidNine .post 80 4 z304 :=
  (q94xDone.slice (offset:=0) (m:=4) (by decide +kernel)).apply (z292Ok.routeTo (v:=(q94xLeft.drop 0)) (code:=0x00fe00fc00f400f2) (by decide +kernel) (by decide +kernel)) (z292Ok.routeTo (v:=(q94xRight.drop 0)) (code:=0x013a013901360135) (by decide +kernel) (by decide +kernel))
def z305 : Cubes := z293.append 62 z294
theorem z305Ok : Solved pMidNine .post 80 93 z305 :=
  z293Ok.append z294Ok
def z306 : Cubes := z295.append 86 z296
theorem z306Ok : Solved pMidNine .post 80 95 z306 :=
  z295Ok.append z296Ok
def z307 : Cubes := z297.append 1 z298
theorem z307Ok : Solved pMidNine .post 80 48 z307 :=
  z297Ok.append z298Ok
def z308 : Cubes := z299.append 170 z300
theorem z308Ok : Solved pMidNine .post 80 256 z308 :=
  z299Ok.append z300Ok
def z309 : Cubes := z301.append 223 z302
theorem z309Ok : Solved pMidNine .post 80 384 z309 :=
  z301Ok.append z302Ok
def z310 : Cubes := z303.append 46 z304
theorem z310Ok : Solved pMidNine .post 80 50 z310 :=
  z303Ok.append z304Ok
def z311 : Cubes := z305.append 93 z306
theorem z311Ok : Solved pMidNine .post 80 188 z311 :=
  z305Ok.append z306Ok
def z312 : Cubes := z307.append 48 z308
theorem z312Ok : Solved pMidNine .post 80 304 z312 :=
  z307Ok.append z308Ok
def z313 : Cubes := z309.append 384 z310
theorem z313Ok : Solved pMidNine .post 80 434 z313 :=
  z309Ok.append z310Ok
def z314 : Cubes := z311.append 188 z312
theorem z314Ok : Solved pMidNine .post 80 492 z314 :=
  z311Ok.append z312Ok
def z315 : Cubes := z314.append 492 z313
theorem z315Ok : Solved pMidNine .post 80 926 z315 :=
  z314Ok.append z313Ok
def z316 : Cubes := (q48xInput.drop 156)
theorem z316Ok : Solved pMidNine .post 81 1 z316 :=
  (q48xDone.slice (a:=156) (m:=1) (by decide +kernel)).of_first
def z317 : Cubes := (q49xInput.drop 48)
theorem z317Ok : Solved pMidNine .post 81 6 z317 :=
  (q49xDone.slice (a:=48) (m:=6) (by decide +kernel)).of_first
def z318 : Cubes := (q64xInput.drop 170)
theorem z318Ok : Solved pMidNine .post 81 86 z318 :=
  (q64xDone.slice (offset:=170) (m:=86) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q64xLeft.drop 170)) (code:=0x023802340232022f022d022b0229022502230220021e021c021a0217021502120210020e020c0209020702040202020001fe01fb01f901f601f401f201f001ed01ec01ea01e801e701e501e301e201e101df01de01dc01da01d901d801d601d501d301d201d101cf01cd02f101cb01c801c701c501c302eb01c101be01bc02e701ba01b701b502e401b301b001ae02e001ac02dc01a802db01a601a301a102d7019f02d3019d02cd019b0198) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q64xRight.drop 170)) (code:=0x0239003500340033022e0032022a0030002f002e021f002d021b0317002b03140211002a020d0310030f030c0203002801ff03080307030501f5002501f10301030002ff01e9002101e602fc02fb02fa01e0001b01dd02f7001802f601d7001401d402f30010000d01ce000c01cc02ee000b000901c4000801c202e801bd000701bb000601b6000501b402e101af000401ad02dd01a900bc01a702d801a200bb01a00003019e0000019c0199) (by decide +kernel) (by decide +kernel))
def z319 : Cubes := (q65xInput.drop 0)
theorem z319Ok : Solved pMidNine .post 81 33 z319 :=
  (q65xDone.slice (offset:=0) (m:=33) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q65xLeft.drop 0)) (code:=0x005b027c0059027900570055005302710051026e004e004c004a026600480263025f0044025b02590041025602520250024d024b0249024702430241023e023c023a) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q65xRight.drop 0)) (code:=0x005c027d005a027a00580056005402720052026f004f004d004b026700490264004600450043025a00420257003f003e003d024c003c0248003a00390038023d0037) (by decide +kernel) (by decide +kernel))
def z320 : Cubes := (q78xInput.drop 223)
theorem z320Ok : Solved pMidNine .post 81 33 z320 :=
  (q78xDone.slice (offset:=223) (m:=33) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q78xLeft.drop 223)) (code:=0x0022002002fd01060102001d001a02f800fa00f60016001302f400ee00ea000f02ef00e200de02ec02e902e502e202de02d902d500ba02d102cf00b902cb00b700b3) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q78xRight.drop 223)) (code:=0x002302fe001f01070103001e02f9001900fb00f7001702f5001100ef00eb02f202f000e300df02ed02ea02e602e302df02da02d602d402d202d002ce02cc00b800b4) (by decide +kernel) (by decide +kernel))
def z321 : Cubes := (q79xInput.drop 0)
theorem z321Ok : Solved pMidNine .post 81 85 z321 :=
  (q79xDone.slice (offset:=0) (m:=85) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q79xLeft.drop 0)) (code:=0x036a036802c40365036302bd0360035e02b6035b035902af0356035402a80351034f02a1034c034a029a03470345029303420340028a033d033b02810338033602760162015f03330331026b015a0157032f032d02600152014f032b03290253014a01470327032502440142013f032303210235013a0137031f031d02260132012f031b03190318012a01270315031203110122011f030d030a0309011a01170026030303020112010e) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q79xRight.drop 0)) (code:=0x036b036903670366036403620361035f035d035c035a035803570355035303520350034e034d034b034903480346034403430341033f033e033c033a03390337033501630160033403320050015b01580330032e004701530150032c032a0040014b014803280326003b01430140032403220036013b01380320031e003101330130031c031a002c012b012803160313002901230120030e030b0027011b01180306030400240113010f) (by decide +kernel) (by decide +kernel))
def z322 : Cubes := (q90xInput.drop 244)
theorem z322Ok : Solved pMidNine .post 81 12 z322 :=
  (q90xDone.slice (offset:=244) (m:=12) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q90xLeft.drop 244)) (code:=0x00c801a501a400c500c4000100c100c000be019700b600b5) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q90xRight.drop 244)) (code:=0x00ca01ab01aa00c700c6000200c300c200bf019a00bd0196) (by decide +kernel) (by decide +kernel))
def z323 : Cubes := (q91xInput.drop 0)
theorem z323Ok : Solved pMidNine .post 81 139 z323 :=
  (q91xDone.slice (offset:=0) (m:=139) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q91xLeft.drop 0)) (code:=0x02c902c602c5019402c2019202bf02be019002bb018e02b802b7018c02b4018a02b102b0018802ad018602aa02a9018402a6018202a302a20180029f017e029c029b017a0298017602950294017202910170028c028b016c0288016a028302820166027f016402780277015e0274015c026d026c01560269015402620261014e025d014c025502540146024f014402460245013e0240013c0237023601360231013402280227012e0222012c02190218012602140124020b020a011e0206011c01fd01fc011601f8011401ef01ee010d010c0109010801e40101010000fd00fc01db00f500f400f100f0001200e900e800e500e401ca01c900dd00dc00d900d801c001bf00d500d400d100d001b201b100cd00cc00c9) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q91xRight.drop 0)) (code:=0x02ca02c702c8019502c3019302c002c1019102bc018f02b902ba018d02b5018b02b202b3018902ae018702ab02ac018502a7018302a402a5018102a0017f029d029e017c0299017802960297017402920171028e0290016e0289016b02850287016802800165027b027e01610275015d027002730159026a0155026502680151025e014d0258025c014902510145024a024e01410242013d023b023f013902330135022c023001310224012d021d0221012902160125020f021301210208011d02010205011901fa011501f301f701110110010b010a01eb0105010400ff00fe001c00f900f800f300f2001500ed00ec00e700e6000e01d000e100e000db00da000a01c600d700d600d300d201b901b800cf00ce00cb) (by decide +kernel) (by decide +kernel))
def z324 : Cubes := (q93xInput.drop 46)
theorem z324Ok : Solved pMidNine .post 81 35 z324 :=
  (q93xDone.slice (offset:=46) (m:=35) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q93xLeft.drop 46)) (code:=0x00a900a300a0009d009a009700940091008e008b008800850082007f007d007b00790077007500730071006f006d006b028f0069028d006700650063028600610284005f005d) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q93xRight.drop 46)) (code:=0x00aa00a400a1009e009b009800950092008f008c0089008600830080007e007c007a00780076007400720070006e006c039d006a039c006800660064039b0062039a0060005e) (by decide +kernel) (by decide +kernel))
def z325 : Cubes := (q94xInput.drop 4)
theorem z325Ok : Solved pMidNine .post 81 38 z325 :=
  (q94xDone.slice (offset:=4) (m:=38) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q94xLeft.drop 4)) (code:=0x039903970395039303910390038f038e038d038c038b038a0389038803870386038503840383038203810380037f037e037c037a03780376017d017b0179017701750173016f016d01690167) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q94xRight.drop 4)) (code:=0x00b200b100b000af00ae00ad00ac00ab00a800a700a600a500a2009f009c0099009600930090008d008a008700840081037d037b03790377037503740373037203710370036f036e036d036c) (by decide +kernel) (by decide +kernel))
def z326 : Cubes := (q95xInput.drop 0)
theorem z326Ok : Solved pMidNine .post 81 2 z326 :=
  (q95xDone.slice (offset:=0) (m:=2) (by decide +kernel)).apply (z315Ok.routeTo (v:=(q95xLeft.drop 0)) (code:=0x03960392) (by decide +kernel) (by decide +kernel)) (z315Ok.routeTo (v:=(q95xRight.drop 0)) (code:=0x03980394) (by decide +kernel) (by decide +kernel))
def z327 : Cubes := z316.append 1 z317
theorem z327Ok : Solved pMidNine .post 81 7 z327 :=
  z316Ok.append z317Ok
def z328 : Cubes := z318.append 86 z319
theorem z328Ok : Solved pMidNine .post 81 119 z328 :=
  z318Ok.append z319Ok
def z329 : Cubes := z320.append 33 z321
theorem z329Ok : Solved pMidNine .post 81 118 z329 :=
  z320Ok.append z321Ok
def z330 : Cubes := z322.append 12 z323
theorem z330Ok : Solved pMidNine .post 81 151 z330 :=
  z322Ok.append z323Ok
def z331 : Cubes := z324.append 35 z325
theorem z331Ok : Solved pMidNine .post 81 73 z331 :=
  z324Ok.append z325Ok
def z332 : Cubes := z327.append 7 z328
theorem z332Ok : Solved pMidNine .post 81 126 z332 :=
  z327Ok.append z328Ok
def z333 : Cubes := z329.append 118 z330
theorem z333Ok : Solved pMidNine .post 81 269 z333 :=
  z329Ok.append z330Ok
def z334 : Cubes := z331.append 73 z326
theorem z334Ok : Solved pMidNine .post 81 75 z334 :=
  z331Ok.append z326Ok
def z335 : Cubes := z332.append 126 z333
theorem z335Ok : Solved pMidNine .post 81 395 z335 :=
  z332Ok.append z333Ok
def z336 : Cubes := z335.append 395 z334
theorem z336Ok : Solved pMidNine .post 81 470 z336 :=
  z335Ok.append z334Ok
def z337 : Cubes := (q48xInput.drop 157)
theorem z337Ok : Solved pMidNine .post 82 5 z337 :=
  (q48xDone.slice (a:=157) (m:=5) (by decide +kernel)).of_first
def z338 : Cubes := (q49xInput.drop 54)
theorem z338Ok : Solved pMidNine .post 82 2 z338 :=
  (q49xDone.slice (a:=54) (m:=2) (by decide +kernel)).of_first
def z339 : Cubes := (q65xInput.drop 33)
theorem z339Ok : Solved pMidNine .post 82 2 z339 :=
  (q65xDone.slice (offset:=33) (m:=2) (by decide +kernel)).apply (z336Ok.routeTo (v:=(q65xLeft.drop 33)) (code:=0x00830004) (by decide +kernel) (by decide +kernel)) (z336Ok.routeTo (v:=(q65xRight.drop 33)) (code:=0x00fa0005) (by decide +kernel) (by decide +kernel))
def z340 : Cubes := (q79xInput.drop 85)
theorem z340Ok : Solved pMidNine .post 82 88 z340 :=
  (q79xDone.slice (offset:=85) (m:=88) (by decide +kernel)).apply (z336Ok.routeTo (v:=(q79xLeft.drop 85)) (code:=0x00f10186018400ee0181017f00eb017c017a00e80177017500e50172017000e2016d016b00df0168016600dc0163016100d9015e015c00d60159015700d30154015200ce014f014d00c9014a014800c40145014300bf0140013e00ba013b013900b50136013400b00131012f00ab012c012a00a60127012500a101220120009c011d011b009701180116009201130111010f010d010b0109010701050103010100ff00fd00fb000a00f800f600f40001) (by decide +kernel) (by decide +kernel)) (z336Ok.routeTo (v:=(q79xRight.drop 85)) (code:=0x018801870185018301820180017e017d017b017901780176017401730171016f016e016c016a016901670165016401620160015f015d015b015a015801560155015301510150014e014c014b014901470146014401420141013f013d013c013a013801370135013301320130012e012d012b012901280126012401230121011f011e011c011a011901170115011401120110010e010c010a0108010601040102010000fe00fc000b00f900f700f50002) (by decide +kernel) (by decide +kernel))
def z341 : Cubes := (q91xInput.drop 139)
theorem z341Ok : Solved pMidNine .post 82 106 z341 :=
  (q91xDone.slice (offset:=139) (m:=106) (by decide +kernel)).apply (z336Ok.routeTo (v:=(q91xLeft.drop 139)) (code:=0x00f200ef00ec00e900e600e300e000dd00da00d7007b007a00d4007800d10075007400cf007200cc006f006e00ca006c00c70069006800c5006600c20063006200c0006000bd005d005c00bb005a00b80057005600b6005400b30051005000b1004e00ae004b004a00ac004800a90045004400a7004200a4003f003e00a2003c009f00390038009d0036009a00330032009800300095002d002c0093002a009000270026008e0024008c00210020008a001d001c00190018008800150014001100100086000d000c0082008100060007007e0003) (by decide +kernel) (by decide +kernel)) (z336Ok.routeTo (v:=(q91xRight.drop 139)) (code:=0x00f300f000ed00ea00e700e400e100de00db00d8007d007c00d5007900d20077007600d0007300cd0071007000cb006d00c8006b006a00c6006700c30065006400c1006100be005f005e00bc005b00b90059005800b7005500b40053005200b2004f00af004d004c00ad004900aa0047004600a8004300a50041004000a3003d00a0003b003a009e0037009b00350034009900310096002f002e0094002b009100290028008f0025008d00230022008b001f001e001b001a008900170016001300120087000f000e00850084000900080080007f) (by decide +kernel) (by decide +kernel))
def z342 : Cubes := (q94xInput.drop 42)
theorem z342Ok : Solved pMidNine .post 82 2 z342 :=
  (q94xDone.slice (offset:=42) (m:=2) (by decide +kernel)).apply (z336Ok.routeTo (v:=(q94xLeft.drop 42)) (code:=0x018a0189) (by decide +kernel) (by decide +kernel)) (z336Ok.routeTo (v:=(q94xRight.drop 42)) (code:=0x01d501d4) (by decide +kernel) (by decide +kernel))
def z343 : Cubes := (q95xInput.drop 2)
theorem z343Ok : Solved pMidNine .post 82 37 z343 :=
  (q95xDone.slice (offset:=2) (m:=37) (by decide +kernel)).apply (z336Ok.routeTo (v:=(q95xLeft.drop 2)) (code:=0x01d201d001ce01cc000001ca01c801ab01c601a901c401a701c201a501c001a301be01a101bc019f01ba019d01b8019b01b6019901b4019701b201940193019101b0018e018d018b01ae) (by decide +kernel) (by decide +kernel)) (z336Ok.routeTo (v:=(q95xRight.drop 2)) (code:=0x01d301d101cf01cd01ad01cb01c901ac01c701aa01c501a801c301a601c101a401bf01a201bd01a001bb019e01b9019c01b7019a01b5019801b301960195019201b10190018f018c01af) (by decide +kernel) (by decide +kernel))
def z344 : Cubes := z337.append 5 z338
theorem z344Ok : Solved pMidNine .post 82 7 z344 :=
  z337Ok.append z338Ok
def z345 : Cubes := z339.append 2 z340
theorem z345Ok : Solved pMidNine .post 82 90 z345 :=
  z339Ok.append z340Ok
def z346 : Cubes := z341.append 106 z342
theorem z346Ok : Solved pMidNine .post 82 108 z346 :=
  z341Ok.append z342Ok
def z347 : Cubes := z344.append 7 z345
theorem z347Ok : Solved pMidNine .post 82 97 z347 :=
  z344Ok.append z345Ok
def z348 : Cubes := z346.append 108 z343
theorem z348Ok : Solved pMidNine .post 82 145 z348 :=
  z346Ok.append z343Ok
def z349 : Cubes := z347.append 97 z348
theorem z349Ok : Solved pMidNine .post 82 242 z349 :=
  z347Ok.append z348Ok
def z350 : Cubes := (q49xInput.drop 56)
theorem z350Ok : Solved pMidNine .post 83 1 z350 :=
  (q49xDone.slice (a:=56) (m:=1) (by decide +kernel)).of_first
def z351 : Cubes := (q79xInput.drop 173)
theorem z351Ok : Solved pMidNine .post 83 67 z351 :=
  (q79xDone.slice (offset:=173) (m:=67) (by decide +kernel)).apply (z349Ok.routeTo (v:=(q79xLeft.drop 173)) (code:=0x0060005d005a005700540051004e004b0048004500bf004200bc00ba003f00b700b5003c00b200b0003900ad00ab003600a800a6003300a300a10030009e009c002d00990097002a009400920027008f008d0024008a0088002100850083001e0080007e001b007b007900180076007400150071006f0012006c006a000f0067006500630061) (by decide +kernel) (by decide +kernel)) (z349Ok.routeTo (v:=(q79xRight.drop 173)) (code:=0x00ca00c900c800c700c600c500c400c300c200c100c000be00bd00bb00b900b800b600b400b300b100af00ae00ac00aa00a900a700a500a400a200a0009f009d009b009a009800960095009300910090008e008c008b008900870086008400820081007f007d007c007a007800770075007300720070006e006d006b00690068006600640062) (by decide +kernel) (by decide +kernel))
def z352 : Cubes := (q91xInput.drop 245)
theorem z352Ok : Solved pMidNine .post 83 11 z352 :=
  (q91xDone.slice (offset:=245) (m:=11) (by decide +kernel)).apply (z349Ok.routeTo (v:=(q91xLeft.drop 245)) (code:=0x001f001c00190016001300100008000c0006000a0005) (by decide +kernel) (by decide +kernel)) (z349Ok.routeTo (v:=(q91xRight.drop 245)) (code:=0x0020001d001a001700140011000d000e0007000b0009) (by decide +kernel) (by decide +kernel))
def z353 : Cubes := (q92xInput.drop 0)
theorem z353Ok : Solved pMidNine .post 83 21 z353 :=
  (q92xDone.slice (offset:=0) (m:=21) (by decide +kernel)).apply (z349Ok.routeTo (v:=(q92xLeft.drop 0)) (code:=0x005e005b005800550052004f004c0049004600430040003d003a003700340031002e002b002800250022) (by decide +kernel) (by decide +kernel)) (z349Ok.routeTo (v:=(q92xRight.drop 0)) (code:=0x005f005c0059005600530050004d004a004700440041003e003b003800350032002f002c002900260023) (by decide +kernel) (by decide +kernel))
def z354 : Cubes := (q94xInput.drop 44)
theorem z354Ok : Solved pMidNine .post 83 21 z354 :=
  (q94xDone.slice (offset:=44) (m:=21) (by decide +kernel)).apply (z349Ok.routeTo (v:=(q94xLeft.drop 44)) (code:=0x00f100f000ef00ee00ec00eb00e900e700e500e300e100df00dd00db00d900d700d500d300d100cf00cd) (by decide +kernel) (by decide +kernel)) (z349Ok.routeTo (v:=(q94xRight.drop 44)) (code:=0x000400030002000100ed000000ea00e800e600e400e200e000de00dc00da00d800d600d400d200d000ce) (by decide +kernel) (by decide +kernel))
def z355 : Cubes := (q95xInput.drop 39)
theorem z355Ok : Solved pMidNine .post 83 1 z355 :=
  (q95xDone.slice (offset:=39) (m:=1) (by decide +kernel)).apply (z349Ok.routeTo (v:=(q95xLeft.drop 39)) (code:=0x00cb) (by decide +kernel) (by decide +kernel)) (z349Ok.routeTo (v:=(q95xRight.drop 39)) (code:=0x00cc) (by decide +kernel) (by decide +kernel))
def z356 : Cubes := z350.append 1 z351
theorem z356Ok : Solved pMidNine .post 83 68 z356 :=
  z350Ok.append z351Ok
def z357 : Cubes := z352.append 11 z353
theorem z357Ok : Solved pMidNine .post 83 32 z357 :=
  z352Ok.append z353Ok
def z358 : Cubes := z354.append 21 z355
theorem z358Ok : Solved pMidNine .post 83 22 z358 :=
  z354Ok.append z355Ok
def z359 : Cubes := z356.append 68 z357
theorem z359Ok : Solved pMidNine .post 83 100 z359 :=
  z356Ok.append z357Ok
def z360 : Cubes := z359.append 100 z358
theorem z360Ok : Solved pMidNine .post 83 122 z360 :=
  z359Ok.append z358Ok
def z361 : Cubes := (q49xInput.drop 57)
theorem z361Ok : Solved pMidNine .post 84 3 z361 :=
  (q49xDone.slice (a:=57) (m:=3) (by decide +kernel)).of_first
def z362 : Cubes := (q79xInput.drop 240)
theorem z362Ok : Solved pMidNine .post 84 16 z362 :=
  (q79xDone.slice (offset:=240) (m:=16) (by decide +kernel)).apply (z360Ok.routeTo (v:=(q79xLeft.drop 240)) (code:=0x0029002600230020001d001a001700140011000e000b00080005000300010044) (by decide +kernel) (by decide +kernel)) (z360Ok.routeTo (v:=(q79xRight.drop 240)) (code:=0x005500540053005200510050004f004e004d004c004b004a0049004700450000) (by decide +kernel) (by decide +kernel))
def z363 : Cubes := (q80xInput.drop 0)
theorem z363Ok : Solved pMidNine .post 84 14 z363 :=
  (q80xDone.slice (offset:=0) (m:=14) (by decide +kernel)).apply (z360Ok.routeTo (v:=(q80xLeft.drop 0)) (code:=0x004200410040003f003e003d003c003b003a003800350032002f002c) (by decide +kernel) (by decide +kernel)) (z360Ok.routeTo (v:=(q80xRight.drop 0)) (code:=0x0063006200610060005f005e005d005c005b005a0059005800570056) (by decide +kernel) (by decide +kernel))
def z364 : Cubes := (q92xInput.drop 21)
theorem z364Ok : Solved pMidNine .post 84 19 z364 :=
  (q92xDone.slice (offset:=21) (m:=19) (by decide +kernel)).apply (z360Ok.routeTo (v:=(q92xLeft.drop 21)) (code:=0x003600330030002d002a002700240021001e001b001800150012000f000c0009000600480046) (by decide +kernel) (by decide +kernel)) (z360Ok.routeTo (v:=(q92xRight.drop 21)) (code:=0x003700340031002e002b002800250022001f001c0019001600130010000d000a000700040002) (by decide +kernel) (by decide +kernel))
def z365 : Cubes := (q94xInput.drop 65)
theorem z365Ok : Solved pMidNine .post 84 1 z365 :=
  (q94xDone.slice (offset:=65) (m:=1) (by decide +kernel)).apply (z360Ok.routeTo (v:=(q94xLeft.drop 65)) (code:=0x0043) (by decide +kernel) (by decide +kernel)) (z360Ok.routeTo (v:=(q94xRight.drop 65)) (code:=0x0079) (by decide +kernel) (by decide +kernel))
def z366 : Cubes := (q95xInput.drop 40)
theorem z366Ok : Solved pMidNine .post 84 11 z366 :=
  (q95xDone.slice (offset:=40) (m:=11) (by decide +kernel)).apply (z360Ok.routeTo (v:=(q95xLeft.drop 40)) (code:=0x0077007500730071006f006d006b0069006700650039) (by decide +kernel) (by decide +kernel)) (z360Ok.routeTo (v:=(q95xRight.drop 40)) (code:=0x00780076007400720070006e006c006a006800660064) (by decide +kernel) (by decide +kernel))
def z367 : Cubes := z361.append 3 z362
theorem z367Ok : Solved pMidNine .post 84 19 z367 :=
  z361Ok.append z362Ok
def z368 : Cubes := z363.append 14 z364
theorem z368Ok : Solved pMidNine .post 84 33 z368 :=
  z363Ok.append z364Ok
def z369 : Cubes := z365.append 1 z366
theorem z369Ok : Solved pMidNine .post 84 12 z369 :=
  z365Ok.append z366Ok
def z370 : Cubes := z367.append 19 z368
theorem z370Ok : Solved pMidNine .post 84 52 z370 :=
  z367Ok.append z368Ok
def z371 : Cubes := z370.append 52 z369
theorem z371Ok : Solved pMidNine .post 84 64 z371 :=
  z370Ok.append z369Ok
def z372 : Cubes := (q80xInput.drop 14)
theorem z372Ok : Solved pMidNine .post 85 21 z372 :=
  (q80xDone.slice (offset:=14) (m:=21) (by decide +kernel)).apply (z371Ok.routeTo (v:=(q80xLeft.drop 14)) (code:=0x0016001500140013001200110010000f000e000d000c000b000a00090008000700060005000400030000) (by decide +kernel) (by decide +kernel)) (z371Ok.routeTo (v:=(q80xRight.drop 14)) (code:=0x0033003200310030002f002e002d002c002b002a00290028002700260025002400230022002100020001) (by decide +kernel) (by decide +kernel))
def z373 : Cubes := (q94xInput.drop 66)
theorem z373Ok : Solved pMidNine .post 85 11 z373 :=
  (q94xDone.slice (offset:=66) (m:=11) (by decide +kernel)).apply (z371Ok.routeTo (v:=(q94xLeft.drop 66)) (code:=0x00340020001f001e001d001c001b001a001900180017) (by decide +kernel) (by decide +kernel)) (z371Ok.routeTo (v:=(q94xRight.drop 66)) (code:=0x003f003e003d003c003b003a00390038003700360035) (by decide +kernel) (by decide +kernel))
def z374 : Cubes := z372.append 21 z373
theorem z374Ok : Solved pMidNine .post 85 32 z374 :=
  z372Ok.append z373Ok
def z375 : Cubes := (q92xInput.drop 40)
theorem z375Ok : Solved pMidNine .post 86 10 z375 :=
  (q92xDone.slice (offset:=40) (m:=10) (by decide +kernel)).apply (z374Ok.routeTo (v:=(q92xLeft.drop 40)) (code:=0x00120010000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z374Ok.routeTo (v:=(q92xRight.drop 40)) (code:=0x00130011000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z376 : Cubes := (q95xInput.drop 51)
theorem z376Ok : Solved pMidNine .post 86 6 z376 :=
  (q95xDone.slice (offset:=51) (m:=6) (by decide +kernel)).apply (z374Ok.routeTo (v:=(q95xLeft.drop 51)) (code:=0x001e001c001a001800160014) (by decide +kernel) (by decide +kernel)) (z374Ok.routeTo (v:=(q95xRight.drop 51)) (code:=0x001f001d001b001900170015) (by decide +kernel) (by decide +kernel))
def z377 : Cubes := z375.append 10 z376
theorem z377Ok : Solved pMidNine .post 86 16 z377 :=
  z375Ok.append z376Ok
def z378 : Cubes := (q92xInput.drop 50)
theorem z378Ok : Solved pMidNine .post 87 5 z378 :=
  (q92xDone.slice (offset:=50) (m:=5) (by decide +kernel)).apply (z377Ok.routeTo (v:=(q92xLeft.drop 50)) (code:=0x00080006000400020000) (by decide +kernel) (by decide +kernel)) (z377Ok.routeTo (v:=(q92xRight.drop 50)) (code:=0x00090007000500030001) (by decide +kernel) (by decide +kernel))
def z379 : Cubes := (q95xInput.drop 57)
theorem z379Ok : Solved pMidNine .post 87 3 z379 :=
  (q95xDone.slice (offset:=57) (m:=3) (by decide +kernel)).apply (z377Ok.routeTo (v:=(q95xLeft.drop 57)) (code:=0x000e000c000a) (by decide +kernel) (by decide +kernel)) (z377Ok.routeTo (v:=(q95xRight.drop 57)) (code:=0x000f000d000b) (by decide +kernel) (by decide +kernel))
def z380 : Cubes := z378.append 5 z379
theorem z380Ok : Solved pMidNine .post 87 8 z380 :=
  z378Ok.append z379Ok
def z381 : Cubes := (q92xInput.drop 55)
theorem z381Ok : Solved pMidNine .post 88 2 z381 :=
  (q92xDone.slice (offset:=55) (m:=2) (by decide +kernel)).apply (z380Ok.routeTo (v:=(q92xLeft.drop 55)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z380Ok.routeTo (v:=(q92xRight.drop 55)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z382 : Cubes := (q95xInput.drop 60)
theorem z382Ok : Solved pMidNine .post 88 2 z382 :=
  (q95xDone.slice (offset:=60) (m:=2) (by decide +kernel)).apply (z380Ok.routeTo (v:=(q95xLeft.drop 60)) (code:=0x00060004) (by decide +kernel) (by decide +kernel)) (z380Ok.routeTo (v:=(q95xRight.drop 60)) (code:=0x00070005) (by decide +kernel) (by decide +kernel))
def z383 : Cubes := z381.append 2 z382
theorem z383Ok : Solved pMidNine .post 88 4 z383 :=
  z381Ok.append z382Ok
def z384 : Cubes := (q92xInput.drop 57)
theorem z384Ok : Solved pMidNine .post 89 1 z384 :=
  (q92xDone.slice (offset:=57) (m:=1) (by decide +kernel)).apply (z383Ok.routeTo (v:=(q92xLeft.drop 57)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z383Ok.routeTo (v:=(q92xRight.drop 57)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z385 : Cubes := (q95xInput.drop 62)
theorem z385Ok : Solved pMidNine .post 89 1 z385 :=
  (q95xDone.slice (offset:=62) (m:=1) (by decide +kernel)).apply (z383Ok.routeTo (v:=(q95xLeft.drop 62)) (code:=0x0002) (by decide +kernel) (by decide +kernel)) (z383Ok.routeTo (v:=(q95xRight.drop 62)) (code:=0x0003) (by decide +kernel) (by decide +kernel))
def z386 : Cubes := z384.append 1 z385
theorem z386Ok : Solved pMidNine .post 89 2 z386 :=
  z384Ok.append z385Ok
def z387 : Cubes := (q95xInput.drop 63)
theorem z387Ok : Solved pMidNine .post 90 1 z387 :=
  (q95xDone.slice (offset:=63) (m:=1) (by decide +kernel)).apply (z386Ok.routeTo (v:=(q95xLeft.drop 63)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z386Ok.routeTo (v:=(q95xRight.drop 63)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
theorem complete : search make pMidNine .post (start pMidNine .post) 90 = none :=
  z387Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenMidNinePost
