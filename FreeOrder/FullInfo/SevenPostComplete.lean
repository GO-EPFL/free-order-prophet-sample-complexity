import FreeOrder.FullInfo.SevenPost.B0001
import FreeOrder.FullInfo.SevenPost.B0002
import FreeOrder.FullInfo.SevenPost.B0003
import FreeOrder.FullInfo.SevenPost.B0004
import FreeOrder.FullInfo.SevenPost.B0005
import FreeOrder.FullInfo.SevenPost.B0006
import FreeOrder.FullInfo.SevenPost.B0007
import FreeOrder.FullInfo.SevenPost.B0008
import FreeOrder.FullInfo.SevenPost.B0009
import FreeOrder.FullInfo.SevenPost.B0010
import FreeOrder.FullInfo.SevenPost.B0011
import FreeOrder.FullInfo.SevenPost.B0012
import FreeOrder.FullInfo.SevenPost.B0013
import FreeOrder.FullInfo.SevenPost.B0014
import FreeOrder.FullInfo.SevenPost.B0015
import FreeOrder.FullInfo.SevenPost.B0016
import FreeOrder.FullInfo.SevenPost.B0017
import FreeOrder.FullInfo.SevenPost.B0018
import FreeOrder.FullInfo.SevenPost.B0019
import FreeOrder.FullInfo.SevenPost.B0020
import FreeOrder.FullInfo.SevenPost.B0021
import FreeOrder.FullInfo.SevenPost.B0022
import FreeOrder.FullInfo.SevenPost.B0023
import FreeOrder.FullInfo.SevenPost.B0024
import FreeOrder.FullInfo.SevenPost.B0025
import FreeOrder.FullInfo.SevenPost.B0026
import FreeOrder.FullInfo.SevenPost.B0027
import FreeOrder.FullInfo.SevenPost.B0028
import FreeOrder.FullInfo.SevenPost.B0029
import FreeOrder.FullInfo.SevenPost.B0030
import FreeOrder.FullInfo.SevenPost.B0031
import FreeOrder.FullInfo.SevenPost.B0032
import FreeOrder.FullInfo.SevenPost.B0033
import FreeOrder.FullInfo.SevenPost.B0034
import FreeOrder.FullInfo.SevenPost.B0035
import FreeOrder.FullInfo.SevenPost.B0036
import FreeOrder.FullInfo.SevenPost.B0037
import FreeOrder.FullInfo.SevenPost.B0038
import FreeOrder.FullInfo.SevenPost.B0039
import FreeOrder.FullInfo.SevenPost.B0040
import FreeOrder.FullInfo.SevenPost.B0041
import FreeOrder.FullInfo.SevenPost.B0042
import FreeOrder.FullInfo.SevenPost.B0043
import FreeOrder.FullInfo.SevenPost.B0044
import FreeOrder.FullInfo.SevenPost.B0045
import FreeOrder.FullInfo.SevenPost.B0046
import FreeOrder.FullInfo.SevenPost.B0047
import FreeOrder.FullInfo.SevenPost.B0048
import FreeOrder.FullInfo.SevenPost.B0049
import FreeOrder.FullInfo.SevenPost.B0050
import FreeOrder.FullInfo.SevenPost.B0051
import FreeOrder.FullInfo.SevenPost.B0052
import FreeOrder.FullInfo.SevenPost.B0053
import FreeOrder.FullInfo.SevenPost.B0054
import FreeOrder.FullInfo.SevenPost.B0055
import FreeOrder.FullInfo.SevenPost.B0056
import FreeOrder.FullInfo.SevenPost.B0057
import FreeOrder.FullInfo.SevenPost.B0058
import FreeOrder.FullInfo.SevenPost.B0059
import FreeOrder.FullInfo.SevenPost.B0060
import FreeOrder.FullInfo.SevenPost.B0061
import FreeOrder.FullInfo.SevenPost.B0062
import FreeOrder.FullInfo.SevenPost.B0063
import FreeOrder.FullInfo.SevenPost.B0064
import FreeOrder.FullInfo.SevenPost.B0065
import FreeOrder.FullInfo.SevenPost.B0066
import FreeOrder.FullInfo.SevenPost.B0067
import FreeOrder.FullInfo.SevenPost.B0068
import FreeOrder.FullInfo.SevenPost.B0069
import FreeOrder.FullInfo.SevenPost.B0070
import FreeOrder.FullInfo.SevenPost.B0071
import FreeOrder.FullInfo.SevenPost.B0072
import FreeOrder.FullInfo.SevenPost.B0073
import FreeOrder.FullInfo.SevenPost.B0074
import FreeOrder.FullInfo.SevenPost.B0075
import FreeOrder.FullInfo.SevenPost.B0076
import FreeOrder.FullInfo.SevenPost.B0077
import FreeOrder.FullInfo.SevenPost.B0078
import FreeOrder.FullInfo.SevenPost.B0079
import FreeOrder.FullInfo.SevenPost.B0080
import FreeOrder.FullInfo.SevenPost.B0081
import FreeOrder.FullInfo.SevenPost.B0082
import FreeOrder.FullInfo.SevenPost.B0083
import FreeOrder.FullInfo.SevenPost.B0084
import FreeOrder.FullInfo.SevenPost.B0085
import FreeOrder.FullInfo.SevenPost.B0086
import FreeOrder.FullInfo.SevenPost.B0087
import FreeOrder.FullInfo.SevenPost.B0088
import FreeOrder.FullInfo.SevenPost.B0089
import FreeOrder.FullInfo.SevenPost.B0090
import FreeOrder.FullInfo.SevenPost.B0091
import FreeOrder.FullInfo.SevenPost.B0092
import FreeOrder.FullInfo.SevenPost.B0093
import FreeOrder.FullInfo.SevenPost.B0094
import FreeOrder.FullInfo.SevenPost.B0095
import FreeOrder.FullInfo.SevenPost.B0096
import FreeOrder.FullInfo.SevenPost.B0097
import FreeOrder.FullInfo.SevenPost.B0098
import FreeOrder.FullInfo.SevenPost.B0099
import FreeOrder.FullInfo.SevenPost.B0100
import FreeOrder.FullInfo.SevenPost.B0101
import FreeOrder.FullInfo.SevenPost.Raw000
import FreeOrder.FullInfo.SevenPost.Raw001
import FreeOrder.FullInfo.SevenPost.Raw002
import FreeOrder.FullInfo.SevenPost.Raw003
import FreeOrder.FullInfo.MidSevenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSevenPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q70xInput.drop 0)
theorem z1Ok : Cover pMidSeven .post 2 z1 :=
  (q70xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z2 : Cubes := (q1xInput.drop 0)
theorem z2Ok : Cover pMidSeven .post 14 z2 :=
  (q1xDone.slice (a:=0) (m:=14) (by decide +kernel)).cover
def z3 : Cubes := (q70xInput.drop 2)
theorem z3Ok : Cover pMidSeven .post 13 z3 :=
  (q70xDone.slice (a:=2) (m:=13) (by decide +kernel)).cover
def z4 : Cubes := (q122xInput.drop 0)
theorem z4Ok : Cover pMidSeven .post 1 z4 :=
  (q122xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z1Ok.routeTo (v:=(q122xLeft.drop 0)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z1Ok.routeTo (v:=(q122xRight.drop 0)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z5 : Cubes := z2.append 14 z3
theorem z5Ok : Cover pMidSeven .post 27 z5 :=
  z2Ok.append z3Ok
def z6 : Cubes := z5.append 27 z4
theorem z6Ok : Cover pMidSeven .post 28 z6 :=
  z5Ok.append z4Ok
def z7 : Cubes := (q1xInput.drop 14)
theorem z7Ok : Cover pMidSeven .post 36 z7 :=
  (q1xDone.slice (a:=14) (m:=36) (by decide +kernel)).cover
def z8 : Cubes := (q70xInput.drop 15)
theorem z8Ok : Cover pMidSeven .post 32 z8 :=
  (q70xDone.slice (a:=15) (m:=32) (by decide +kernel)).cover
def z9 : Cubes := (q102xInput.drop 0)
theorem z9Ok : Cover pMidSeven .post 5 z9 :=
  (q102xDone.slice (offset:=0) (m:=5) (by decide +kernel)).apply (z6Ok.routeTo (v:=(q102xLeft.drop 0)) (code:=0x00180017000f000e001b) (by decide +kernel) (by decide +kernel)) (z6Ok.routeTo (v:=(q102xRight.drop 0)) (code:=0x000c000b000300020001) (by decide +kernel) (by decide +kernel))
def z10 : Cubes := (q122xInput.drop 1)
theorem z10Ok : Cover pMidSeven .post 6 z10 :=
  (q122xDone.slice (offset:=1) (m:=6) (by decide +kernel)).apply (z6Ok.routeTo (v:=(q122xLeft.drop 1)) (code:=0x000a00080007000600040000) (by decide +kernel) (by decide +kernel)) (z6Ok.routeTo (v:=(q122xRight.drop 1)) (code:=0x001a00160014001300120010) (by decide +kernel) (by decide +kernel))
def z11 : Cubes := (q137xInput.drop 0)
theorem z11Ok : Cover pMidSeven .post 3 z11 :=
  (q137xDone.slice (offset:=0) (m:=3) (by decide +kernel)).apply (z6Ok.routeTo (v:=(q137xLeft.drop 0)) (code:=0x000d00090005) (by decide +kernel) (by decide +kernel)) (z6Ok.routeTo (v:=(q137xRight.drop 0)) (code:=0x001900150011) (by decide +kernel) (by decide +kernel))
def z12 : Cubes := z7.append 36 z8
theorem z12Ok : Cover pMidSeven .post 68 z12 :=
  z7Ok.append z8Ok
def z13 : Cubes := z9.append 5 z10
theorem z13Ok : Cover pMidSeven .post 11 z13 :=
  z9Ok.append z10Ok
def z14 : Cubes := z12.append 68 z13
theorem z14Ok : Cover pMidSeven .post 79 z14 :=
  z12Ok.append z13Ok
def z15 : Cubes := z14.append 79 z11
theorem z15Ok : Cover pMidSeven .post 82 z15 :=
  z14Ok.append z11Ok
def z16 : Cubes := (q1xInput.drop 50)
theorem z16Ok : Cover pMidSeven .post 93 z16 :=
  (q1xDone.slice (a:=50) (m:=93) (by decide +kernel)).cover
def z17 : Cubes := (q70xInput.drop 47)
theorem z17Ok : Cover pMidSeven .post 64 z17 :=
  (q70xDone.slice (a:=47) (m:=64) (by decide +kernel)).cover
def z18 : Cubes := (q102xInput.drop 5)
theorem z18Ok : Cover pMidSeven .post 13 z18 :=
  (q102xDone.slice (offset:=5) (m:=13) (by decide +kernel)).apply (z15Ok.routeTo (v:=(q102xLeft.drop 5)) (code:=0x0043003f003d003c0047003a0018004d001300460044002b0029) (by decide +kernel) (by decide +kernel)) (z15Ok.routeTo (v:=(q102xRight.drop 5)) (code:=0x0023004000210020001d001a001900170014000a0008002c0006) (by decide +kernel) (by decide +kernel))
def z19 : Cubes := (q122xInput.drop 7)
theorem z19Ok : Cover pMidSeven .post 14 z19 :=
  (q122xDone.slice (offset:=7) (m:=14) (by decide +kernel)).apply (z15Ok.routeTo (v:=(q122xLeft.drop 7)) (code:=0x0051001f0016001500120011000f000d000c000b0007000500030002) (by decide +kernel) (by decide +kernel)) (z15Ok.routeTo (v:=(q122xRight.drop 7)) (code:=0x004200410050003900380034003300320037002f004f002e00270026) (by decide +kernel) (by decide +kernel))
def z20 : Cubes := (q137xInput.drop 3)
theorem z20Ok : Cover pMidSeven .post 14 z20 :=
  (q137xDone.slice (offset:=3) (m:=14) (by decide +kernel)).apply (z15Ok.routeTo (v:=(q137xLeft.drop 3)) (code:=0x0022001e001c001b004c004b0010000e004a00090049000400010000) (by decide +kernel) (by decide +kernel)) (z15Ok.routeTo (v:=(q137xRight.drop 3)) (code:=0x003e0048004e003b0036003500310030002d0045002a002800250024) (by decide +kernel) (by decide +kernel))
def z21 : Cubes := z16.append 93 z17
theorem z21Ok : Cover pMidSeven .post 157 z21 :=
  z16Ok.append z17Ok
def z22 : Cubes := z18.append 13 z19
theorem z22Ok : Cover pMidSeven .post 27 z22 :=
  z18Ok.append z19Ok
def z23 : Cubes := z21.append 157 z22
theorem z23Ok : Cover pMidSeven .post 184 z23 :=
  z21Ok.append z22Ok
def z24 : Cubes := z23.append 184 z20
theorem z24Ok : Cover pMidSeven .post 198 z24 :=
  z23Ok.append z20Ok
def z25 : Cubes := (q1xInput.drop 143)
theorem z25Ok : Cover pMidSeven .post 113 z25 :=
  (q1xDone.slice (a:=143) (m:=113) (by decide +kernel)).cover
def z26 : Cubes := (q2xInput.drop 0)
theorem z26Ok : Cover pMidSeven .post 13 z26 :=
  (q2xDone.slice (a:=0) (m:=13) (by decide +kernel)).cover
def z27 : Cubes := (q70xInput.drop 111)
theorem z27Ok : Cover pMidSeven .post 91 z27 :=
  (q70xDone.slice (a:=111) (m:=91) (by decide +kernel)).cover
def z28 : Cubes := (q102xInput.drop 18)
theorem z28Ok : Cover pMidSeven .post 54 z28 :=
  (q102xDone.slice (offset:=18) (m:=54) (by decide +kernel)).apply (z24Ok.routeTo (v:=(q102xLeft.drop 18)) (code:=0x009c009b005900570096009500940092009100c400c300c2004500420087008600390037008400830031008000b5007f007e007d00bf007c00be007b00750027007400bc00ad00200070006f00ba001600ab0069006800b90065006400630062006100600004005e005d0000) (by decide +kernel) (by decide +kernel)) (z24Ok.routeTo (v:=(q102xRight.drop 18)) (code:=0x005c005b005a005800530052004f00c500b7004a0049004800460043003d003c003a00380034003300320081003000c100c000b2002d00b1002c00b00076002800bd00240023002100bb00ac001c0017001300aa000d000a006600b80008000700060005001a000c00020001) (by decide +kernel) (by decide +kernel))
def z29 : Cubes := (q122xInput.drop 21)
theorem z29Ok : Cover pMidSeven .post 16 z29 :=
  (q122xDone.slice (offset:=21) (m:=16) (by decide +kernel)).apply (z24Ok.routeTo (v:=(q122xLeft.drop 21)) (code:=0x005600550054005100500044004100360035002f002a0010000f000e00090003) (by decide +kernel) (by decide +kernel)) (z24Ok.routeTo (v:=(q122xRight.drop 21)) (code:=0x009a00990098009700a9008e008d0089008800a30079006d006c001e0067005f) (by decide +kernel) (by decide +kernel))
def z30 : Cubes := (q137xInput.drop 17)
theorem z30Ok : Cover pMidSeven .post 29 z30 :=
  (q137xDone.slice (offset:=17) (m:=29) (by decide +kernel)).apply (z24Ok.routeTo (v:=(q137xLeft.drop 17)) (code:=0x004e004d004c004b00b600a500470040003f003e003b00a200a1002e00290026002500a0009f0022001f001d001b00190018001500140011000b) (by decide +kernel) (by decide +kernel)) (z24Ok.routeTo (v:=(q137xRight.drop 17)) (code:=0x009300a800a700a60090008f008c008b008a00a40085008200b400b3007800af00ae007300720071009e009d006e002b007a006b006a00120077) (by decide +kernel) (by decide +kernel))
def z31 : Cubes := z25.append 113 z26
theorem z31Ok : Cover pMidSeven .post 126 z31 :=
  z25Ok.append z26Ok
def z32 : Cubes := z27.append 91 z28
theorem z32Ok : Cover pMidSeven .post 145 z32 :=
  z27Ok.append z28Ok
def z33 : Cubes := z29.append 16 z30
theorem z33Ok : Cover pMidSeven .post 45 z33 :=
  z29Ok.append z30Ok
def z34 : Cubes := z31.append 126 z32
theorem z34Ok : Cover pMidSeven .post 271 z34 :=
  z31Ok.append z32Ok
def z35 : Cubes := z34.append 271 z33
theorem z35Ok : Cover pMidSeven .post 316 z35 :=
  z34Ok.append z33Ok
def z36 : Cubes := (q2xInput.drop 13)
theorem z36Ok : Cover pMidSeven .post 159 z36 :=
  (q2xDone.slice (a:=13) (m:=159) (by decide +kernel)).cover
def z37 : Cubes := (q70xInput.drop 202)
theorem z37Ok : Cover pMidSeven .post 54 z37 :=
  (q70xDone.slice (a:=202) (m:=54) (by decide +kernel)).cover
def z38 : Cubes := (q71xInput.drop 0)
theorem z38Ok : Cover pMidSeven .post 37 z38 :=
  (q71xDone.slice (a:=0) (m:=37) (by decide +kernel)).cover
def z39 : Cubes := (q102xInput.drop 72)
theorem z39Ok : Cover pMidSeven .post 29 z39 :=
  (q102xDone.slice (offset:=72) (m:=29) (by decide +kernel)).apply (z35Ok.routeTo (v:=(q102xLeft.drop 72)) (code:=0x00d600c000bf005a005600b900b200fc00b100aa00a900a8012f012e0036012b012500920111009100e200e10011000e00870086010f0005007e) (by decide +kernel) (by decide +kernel)) (z35Ok.routeTo (v:=(q102xRight.drop 72)) (code:=0x007d00c10064005b0057013300b30048004100ab003b003a00f801150037002c00e80093001f011f00e3001b0012000f000a000900dc0006007f) (by decide +kernel) (by decide +kernel))
def z40 : Cubes := (q122xInput.drop 37)
theorem z40Ok : Cover pMidSeven .post 128 z40 :=
  (q122xDone.slice (offset:=37) (m:=128) (by decide +kernel)).apply (z35Ok.routeTo (v:=(q122xLeft.drop 37)) (code:=0x007c007b007a00790078007700760075007400730070010a006f006e0109006d006c011b006b006a011a00690068006700660065006100600103005f0135005e0102005d0119005c01010118005900580134005500540053005201320051004f004e004d004c004b004a00490047004600fb0045004400fa004300420040003f003e003d003c00f5003900f400f300f200f10038003500340033003200f00030002f002e002d0124002a0123002900e701220028002701210026002500e600e500240023012000220113002100200112001e001d00e400de00dd001a00190018001700160015001400130010000d000c000b00db000700040003000200010000) (by decide +kernel) (by decide +kernel)) (z35Ok.routeTo (v:=(q122xRight.drop 37)) (code:=0x00d800d700d500d400d300d2010e00d1010d00d000cf00ce010c00cd00cc010b011e00cb0072011d00ca00c700c600c500c400c30071011c00c9006300c8013b00be006200bd013a010700bc0139010600bb013801370105013600ba0104010800c2010000b800ff00b7013100fe00b600b500fd011700b40050011600b000af00ae00ad00ac00a7013000f900a600f700a500a3011400a2012d00a100a0009f009e0031009d00f600ef00a4012c00ee009b012a002b009a00ed01290099009800ec0128009700eb0096012700ea0095012600e900940090008f001c0110008e008d00e0008c00df008b008a009c008900880084008300da008200d900810080) (by decide +kernel) (by decide +kernel))
def z41 : Cubes := (q137xInput.drop 46)
theorem z41Ok : Cover pMidSeven .post 1 z41 :=
  (q137xDone.slice (offset:=46) (m:=1) (by decide +kernel)).apply (z35Ok.routeTo (v:=(q137xLeft.drop 46)) (code:=0x0008) (by decide +kernel) (by decide +kernel)) (z35Ok.routeTo (v:=(q137xRight.drop 46)) (code:=0x0085) (by decide +kernel) (by decide +kernel))
def z42 : Cubes := z36.append 159 z37
theorem z42Ok : Cover pMidSeven .post 213 z42 :=
  z36Ok.append z37Ok
def z43 : Cubes := z38.append 37 z39
theorem z43Ok : Cover pMidSeven .post 66 z43 :=
  z38Ok.append z39Ok
def z44 : Cubes := z40.append 128 z41
theorem z44Ok : Cover pMidSeven .post 129 z44 :=
  z40Ok.append z41Ok
def z45 : Cubes := z42.append 213 z43
theorem z45Ok : Cover pMidSeven .post 279 z45 :=
  z42Ok.append z43Ok
def z46 : Cubes := z45.append 279 z44
theorem z46Ok : Cover pMidSeven .post 408 z46 :=
  z45Ok.append z44Ok
def z47 : Cubes := (q2xInput.drop 172)
theorem z47Ok : Cover pMidSeven .post 84 z47 :=
  (q2xDone.slice (a:=172) (m:=84) (by decide +kernel)).cover
def z48 : Cubes := (q3xInput.drop 0)
theorem z48Ok : Cover pMidSeven .post 189 z48 :=
  (q3xDone.slice (a:=0) (m:=189) (by decide +kernel)).cover
def z49 : Cubes := (q71xInput.drop 37)
theorem z49Ok : Cover pMidSeven .post 135 z49 :=
  (q71xDone.slice (a:=37) (m:=135) (by decide +kernel)).cover
def z50 : Cubes := (q102xInput.drop 101)
theorem z50Ok : Cover pMidSeven .post 60 z50 :=
  (q102xDone.slice (offset:=101) (m:=60) (by decide +kernel)).apply (z46Ok.routeTo (v:=(q102xLeft.drop 101)) (code:=0x00f6019600f400e9018d00e500840188018200e2018100e00180007700d4017600d1016a016701630160015e015d015b015a015801570155005800c601530150014e014b00c200c100ba004a013e013600b7013000b5012300fe0029019700260119001c00fa00140012000f000b00080006000500040002) (by decide +kernel) (by decide +kernel)) (z46Ok.routeTo (v:=(q102xRight.drop 101)) (code:=0x009b009900f50092008e00e600850189018300e3008000e1007f007801780177016e016b006800660064015f0063015c0062005e005d005b0059005501690151014f014c00c30148004d004b013f004701320131012c0038002d002a002800270020001d0016001500130010000c0009000e000a00070003) (by decide +kernel) (by decide +kernel))
def z51 : Cubes := (q122xInput.drop 165)
theorem z51Ok : Cover pMidSeven .post 46 z51 :=
  (q122xDone.slice (offset:=165) (m:=46) (by decide +kernel)).apply (z46Ok.routeTo (v:=(q122xLeft.drop 165)) (code:=0x009e009d0090008f008d008a0089008800870086007d007c007b007900760075007400730111010f0060005f0057005600520051004f004c004900480042003e003d003c003b003a0030002f002e002400220021001b001a00180017) (by decide +kernel) (by decide +kernel)) (z46Ok.routeTo (v:=(q122xRight.drop 165)) (code:=0x00f900f800eb00ea00e700f200f1008c00e4008b00dd00dc00db007a00d900d800d700d600d500d00115010e00ca00c9005300c4010a00bb0109010701060103014101400102010100ae00ad00ac002500a800fc00a700a600a0009f) (by decide +kernel) (by decide +kernel))
def z52 : Cubes := (q137xInput.drop 47)
theorem z52Ok : Cover pMidSeven .post 98 z52 :=
  (q137xDone.slice (offset:=47) (m:=98) (by decide +kernel)).apply (z46Ok.routeTo (v:=(q137xLeft.drop 47)) (code:=0x009c009a00980097009601940193009500940190018f009300910083018a008200810184007e017e017d011400720071017900700174006f01130170016f006e006d006c006a0069006701650164006501610061005c0156010d005a010c010b005400500108014701460142013c013a01390138013700460133012f00450044004300410040003f012b0129012801270039012501240037010001210036003500ff0120003300320031011e002b0023011d00fb011b011a001f001e01170019000d0000) (by decide +kernel) (by decide +kernel)) (z46Ok.routeTo (v:=(q137xRight.drop 47)) (code:=0x00f7011600f3019500f000ef00ee0192019100ed00ec018e00e8018c018b018701860185017f00df00de00da017c017b017a017500d301730172017100d20112016d016c006b0168016600cf00ce01620110015900cd00cc00cb015400c800c700c50152014d00bf00be0143013d013b010500b900b80135013400b60104012e012d004e014a014900c0012a00b400b3012600b200b1012200b000af0145014400bd00bc0034011f00ab00aa00fd002c00a9011c00a500a4011800a300a200a100110001) (by decide +kernel) (by decide +kernel))
def z53 : Cubes := z47.append 84 z48
theorem z53Ok : Cover pMidSeven .post 273 z53 :=
  z47Ok.append z48Ok
def z54 : Cubes := z49.append 135 z50
theorem z54Ok : Cover pMidSeven .post 195 z54 :=
  z49Ok.append z50Ok
def z55 : Cubes := z51.append 46 z52
theorem z55Ok : Cover pMidSeven .post 144 z55 :=
  z51Ok.append z52Ok
def z56 : Cubes := z53.append 273 z54
theorem z56Ok : Cover pMidSeven .post 468 z56 :=
  z53Ok.append z54Ok
def z57 : Cubes := z56.append 468 z55
theorem z57Ok : Cover pMidSeven .post 612 z57 :=
  z56Ok.append z55Ok
def z58 : Cubes := (q3xInput.drop 189)
theorem z58Ok : Cover pMidSeven .post 67 z58 :=
  (q3xDone.slice (a:=189) (m:=67) (by decide +kernel)).cover
def z59 : Cubes := q4xInput
theorem z59Ok : Cover pMidSeven .post 256 z59 :=
  q4xDone.cover
def z60 : Cubes := q5xInput
theorem z60Ok : Cover pMidSeven .post 256 z60 :=
  q5xDone.cover
def z61 : Cubes := (q6xInput.drop 0)
theorem z61Ok : Cover pMidSeven .post 196 z61 :=
  (q6xDone.slice (a:=0) (m:=196) (by decide +kernel)).cover
def z62 : Cubes := (q71xInput.drop 172)
theorem z62Ok : Cover pMidSeven .post 84 z62 :=
  (q71xDone.slice (a:=172) (m:=84) (by decide +kernel)).cover
def z63 : Cubes := (q72xInput.drop 0)
theorem z63Ok : Cover pMidSeven .post 89 z63 :=
  (q72xDone.slice (a:=0) (m:=89) (by decide +kernel)).cover
def z64 : Cubes := (q102xInput.drop 161)
theorem z64Ok : Cover pMidSeven .post 175 z64 :=
  (q102xDone.slice (offset:=161) (m:=175) (by decide +kernel)).apply (z57Ok.routeTo (v:=(q102xLeft.drop 161)) (code:=0x010f010d010b0109010701050103010100ff00fd00fb00f900f700f500f300f100ef00ed00eb00e900e700e500e301960195019400dd00db018f018e0201018d0263026201890186018400d100ce017d017c017b0260025e017a025c025a01790258017800c100be017500bb01fc017401fa017301f8016e016d016c025502540252016702500166016500af01f401f3016001f1015f015d015b024d024b024a024702450244024202410158009f009c01530099015201b701500093014f0090014e01e9014d008600800147014601450144023202310230013f013e00790077013a01ae0072006f022a022702250223022201340133013201310215021301300211020f012f005f020d01a5005901250052012301220120011f01a401da020c011e0047011b0206011a01a20119020401a00039003501120111002f002c002a00280026020300230020001d001b0019000d000b000a0008000600040002) (by decide +kernel) (by decide +kernel)) (z57Ok.routeTo (v:=(q102xRight.drop 161)) (code:=0x0110010e010c010a0108010601040102010000fe00fc00fa00f800f600f400f200f000ee00ec00ea00e800e600e4019700e200e100de00dc019000da00d8020000d700d6018a0261018500d200cf017e00ca00c900c8025f025d00c7025b025900c6025700c200bf01ce00bc00b901fb00b801f900b7016f00b400b3025600b2025301c80251024f024e00b000ad00ac01f200ab01f000aa015c00a8024c00a70248024600a6024300a5023d00a0009d0154009a0237009601510094023500910234008b01e8008700810148007e007d007c0240023a0236022f02330084007f007b007500730070022b0228006d0224006c021f021c0219021600650214021200640210020e0060005d005c005a0126005301240051004e004d004c004b004a020b0048020802070205004501d60043003d003a0036003400320030002d002b00290027002500240021001e001c001a0202000c00180009000700050003) (by decide +kernel) (by decide +kernel))
def z65 : Cubes := (q122xInput.drop 211)
theorem z65Ok : Cover pMidSeven .post 37 z65 :=
  (q122xDone.slice (offset:=211) (m:=37) (by decide +kernel)).apply (z57Ok.routeTo (v:=(q122xLeft.drop 211)) (code:=0x00df00d900d500cc00b600a9023f023e01c000a3023c023b01be01bd01bb00a1008e008d0076006b021e021d00690068021b021a01a80066021802170050004f0040003f003100220012) (by decide +kernel) (by decide +kernel)) (z57Ok.routeTo (v:=(q122xRight.drop 211)) (code:=0x01910193018801800171015e01ca016901c501c40249015a015901c301ef01c202390238013b022e01380137022d022c0229013601ab01aa0226013500560121020a02090033019e019b) (by decide +kernel) (by decide +kernel))
def z66 : Cubes := (q137xInput.drop 145)
theorem z66Ok : Cover pMidSeven .post 94 z66 :=
  (q137xDone.slice (offset:=145) (m:=94) (by decide +kernel)).apply (z57Ok.routeTo (v:=(q137xLeft.drop 145)) (code:=0x00e001d301d200d400d300d000cd00cb00c500c401fe00c300c000bd00ba01cd00b501cc01cb01c900b100ae01f601c600a401ee00a201bc009e01ed009b01ba0098009700950092008f008c0089008800850083008201b501e701b301b2007a01e60078007401ad0071006e01e30221022001e201e0006a00670062006101dc005e01a701a6005b00580057005500540049004600440042004101d5003e01a1003c003b019f00380037019d001f0016019a00130010000f000e0000) (by decide +kernel) (by decide +kernel)) (z57Ok.routeTo (v:=(q137xRight.drop 145)) (code:=0x0192018c018b018701d101830182017f01d001ff017701cf0181017601fd01720170016b016a016801c701f70164016201c1015701bf015601f5016301ec015501b901b8016101eb01ea01b6008a014c014b014a0149014301b40142014101af013d013c01e5013901e401ac01a901b1014001b001e101df01de006301dd012e01db012d012c012b012a01290128012701d801a301d7011801d9011d01d4011701160115011c01140113002e019c0017001500140011019901980001) (by decide +kernel) (by decide +kernel))
def z67 : Cubes := z58.append 67 z59
theorem z67Ok : Cover pMidSeven .post 323 z67 :=
  z58Ok.append z59Ok
def z68 : Cubes := z60.append 256 z61
theorem z68Ok : Cover pMidSeven .post 452 z68 :=
  z60Ok.append z61Ok
def z69 : Cubes := z62.append 84 z63
theorem z69Ok : Cover pMidSeven .post 173 z69 :=
  z62Ok.append z63Ok
def z70 : Cubes := z64.append 175 z65
theorem z70Ok : Cover pMidSeven .post 212 z70 :=
  z64Ok.append z65Ok
def z71 : Cubes := z67.append 323 z68
theorem z71Ok : Cover pMidSeven .post 775 z71 :=
  z67Ok.append z68Ok
def z72 : Cubes := z69.append 173 z70
theorem z72Ok : Cover pMidSeven .post 385 z72 :=
  z69Ok.append z70Ok
def z73 : Cubes := z71.append 775 z72
theorem z73Ok : Cover pMidSeven .post 1160 z73 :=
  z71Ok.append z72Ok
def z74 : Cubes := z73.append 1160 z66
theorem z74Ok : Cover pMidSeven .post 1254 z74 :=
  z73Ok.append z66Ok
def z75 : Cubes := (q6xInput.drop 196)
theorem z75Ok : Cover pMidSeven .post 60 z75 :=
  (q6xDone.slice (a:=196) (m:=60) (by decide +kernel)).cover
def z76 : Cubes := q7xInput
theorem z76Ok : Cover pMidSeven .post 256 z76 :=
  q7xDone.cover
def z77 : Cubes := q8xInput
theorem z77Ok : Cover pMidSeven .post 256 z77 :=
  q8xDone.cover
def z78 : Cubes := q9xInput
theorem z78Ok : Cover pMidSeven .post 256 z78 :=
  q9xDone.cover
def z79 : Cubes := q10xInput
theorem z79Ok : Cover pMidSeven .post 256 z79 :=
  q10xDone.cover
def z80 : Cubes := q11xInput
theorem z80Ok : Cover pMidSeven .post 256 z80 :=
  q11xDone.cover
def z81 : Cubes := (q12xInput.drop 0)
theorem z81Ok : Cover pMidSeven .post 45 z81 :=
  (q12xDone.slice (a:=0) (m:=45) (by decide +kernel)).cover
def z82 : Cubes := (q72xInput.drop 89)
theorem z82Ok : Cover pMidSeven .post 166 z82 :=
  (q72xDone.slice (a:=89) (m:=166) (by decide +kernel)).cover
def z83 : Cubes := (q102xInput.drop 336)
theorem z83Ok : Cover pMidSeven .post 176 z83 :=
  (q102xDone.slice (offset:=336) (m:=176) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q102xLeft.drop 336)) (code:=0x021103b2020c020a0208020602040202020001fe01f501f201ef01ed01eb01e901e701e501e301e101df01dd01db01d901d701d501d301d101cf01cd01cb01c601c201c001bb01b901b701b501b301b101af01ad01ab01a901a701a501a301a103ab03a903a203a1039f01930191039d039b018b0486039103900442038803820171037b043804320163015e0152014e014a0146036a013a036403620361034c04150410012704800122047c04c404760343010c0108010400fe00fb033c0336032e04ad04ab04720470046e00e500e1049e046900ca00c6031f00c200b9031c046600b20311030f00a9030d00a5030c030b030a009f046500980095009200900307008b00890087008500830081007f007d00790076007400720069006700650061005f005d00520050004d004b00490047004600440040003e00330031002d00250023001c001a0018001400120010000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q102xRight.drop 336)) (code:=0x0212020e020d020b0209020702050203020101ff01f601f301f001ee01ec01ea01e801e601e401e201e001de01dc01da01d801d601d401d201d001ce01cc01c701c301c101bc01ba01b801b601b401b201b001ae01ac01aa01a801a601a401a2019b03aa020f0196019501940192039e039c018c0182017e017d017c038903830172037c016601650164015f0153014f014b01470142013b036503630134012b012a0129012804810123047d011e047704bb010d0109010500ff00fc00f7034900f804ae047404730471046f00f400e200d900d500cb00c700c500c300ba031d046700b30312031000aa030e00a603c700a300a100a0009b0099009600930091008f008c008a00880086008400820080007e007a007700750073006a0068006600620060005e00530051004e004c004a0071006b00450041003f00340032002e002600240048001b0019048800130011000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z84 : Cubes := (q103xInput.drop 0)
theorem z84Ok : Cover pMidSeven .post 87 z84 :=
  (q103xDone.slice (offset:=0) (m:=87) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q103xLeft.drop 0)) (code:=0x03050303030102ff02fd02fb02f902f702f502f302f002ec02e202e002de02db02d902d302d102cf02cd02cb02c902c702c302c102bf02bd02bb02ab02a902a702a502a202a0029d029b02990297029402920290028e028c028a02880286028402820280027e027c027a02780276027402720270026e026c026a02680266026402620260025e025c024602420240023e023c023a023802350232022f022d022a02240221021f021b021902170214) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q103xRight.drop 0)) (code:=0x030603040302030002fe02fc02fa02f802f602f402f102ed02e302e102df02dc02da02d402d202d002ce02cc02ca02c802c402c202c002be02bc02ac02aa02a802a602a302a1029e029c029a0298029502930291028f028d028b02890287028502830281027f027d027b02790277027502730271026f026d026b02690267026502630261025f025d024702430241023f023d023b0239023602330230022e022b022502220220021c021a02180215) (by decide +kernel) (by decide +kernel))
def z85 : Cubes := (q122xInput.drop 248)
theorem z85Ok : Cover pMidSeven .post 264 z85 :=
  (q122xDone.slice (offset:=248) (m:=264) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q122xLeft.drop 248)) (code:=0x01bd01a0019f019e019d019c019a0199019801970190018f0487018e018d018a01890446018801870445018601850184018301810180017f0485017b017a04e2017904e1043f017804840177017604de0175017401730170016f016c016b016a0169016801670162016104dd0431016004dc015d04db015c04da015b015a042c042b01590158042a015704290156042804d601550154015101500426014d014c042501490148014301410140013f013e013d013c0139013801370136013504d20421013304d10420041c04ce04170132013104820130012f012e012d012c01260125040d01240121012004ca011f011d011c04c3011b011a04c2011804c101170116040204c00115011404bc011301120111011003fe03fd010f010e010b010a01070106010301020101010000fd00fa00f900f600f503f803f500f004b604b503f3047500ef00ee00ed00ec04ac03e900eb00ea04aa00e900e800e700e603e700e400e303de00e004a300df03dd00de04a200dd03dc00dc04a100db00da04a000d800d700d6046800d400d303d700d203d600d100d000cf00cd00cc00c900c800c100c000bf00be00bd00bc00bb00b80499049800b700b6049700b5049600b403ca00b1049500b000af049400ae03c800ad00ac00ab00a800a700a400a2009e009d009c009a00970094006c005c005b005a0059005800570054003c003a003900380037003600350029002100200017) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q122xRight.drop 248)) (code:=0x01f703b103b003af03ae044b03a803a703a403a3044a03ad03ac04e50399044903a603a5044803980397044703960395039403a003930392038e04440443038d04e4038c038b043e0387043d04e003860381043b0380043a037f037a0379016e037803770376044104e30440038a043704360435037404340433043c04df03850384043004d90373042f037204d8042e0371042d04d70439037e037d04830370036f04d50427016d0145036e036d0144036c036b037503690368036703660360035f042404d4035e041e035b0356041b041a0355035303520350034f034e04230422035c041404130412034a040f041d04d00359040c04c9034804c7040a040904c5034604080419041803540401040004bf04be0345034403ff04bd0416035103fc034203fb034103fa0340034d033f033e033d040e04ba033503f703f603340333033203f2032f03f903f10338033704b303f004b204b103ef04b003ed032c03e503e403e303e2032a03e103e004a8032904a704a603df032804a504a4032703f404b403310330049f0326032503db032403da03d9032300ce03220321032003ec03eb00c403d5046b046a03d303d803d2031e049d03d103d0049c031a03cf03ce03cd0319049b03cc03180493031603c904920315049103140313031b03cb049a031703c60309030803c503c0049003bf046403be048f03bd048e048d048c0463048b048a048903ba03b803b703b6) (by decide +kernel) (by decide +kernel))
def z86 : Cubes := (q123xInput.drop 0)
theorem z86Ok : Cover pMidSeven .post 47 z86 :=
  (q123xDone.slice (offset:=0) (m:=47) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q123xLeft.drop 0)) (code:=0x02dd02d602d5046202a40461029f0460045f045e02960245045a04590458045702440237045602340455023104540453022c0452045102290450022802270223044e021e021d044d02160213021001f4044c01f101c801c501c401bf01be) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q123xRight.drop 0)) (code:=0x02f202ef02ee02ba02b902b802b702b602b402b202b002b502b302b102af02ae02ad025b045d025a025902580257045c0256025502540253025202510250024e024d024c024b024a0249024803b301fd01fc01fb01fa01f901ca01f801c9) (by decide +kernel) (by decide +kernel))
def z87 : Cubes := (q137xInput.drop 239)
theorem z87Ok : Cover pMidSeven .post 53 z87 :=
  (q137xDone.slice (offset:=239) (m:=53) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q137xLeft.drop 239)) (code:=0x02ea02e802e602e402d702c5024f0226038f04d304cf041104cd047e04cb047a0478040b04c6040704060119040300f200f104b904b803ee04af03ea04a9046c03d4008d007b03c4006f006d03c203bc00630055004f0042003b002f03b9002a0027001e001d00160015) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q137xRight.drop 239)) (code:=0x02eb02e902e702e502d802c6045b044f039a035d035a034b041f047f04cc047b047904c80347035803570405040400f3033b033a0339032d032b04b703e8046d03e6008e007c00780070006e03c303c10064005603bb0043003d0030002c002b0028001f03b5002203b4) (by decide +kernel) (by decide +kernel))
def z88 : Cubes := z75.append 60 z76
theorem z88Ok : Cover pMidSeven .post 316 z88 :=
  z75Ok.append z76Ok
def z89 : Cubes := z77.append 256 z78
theorem z89Ok : Cover pMidSeven .post 512 z89 :=
  z77Ok.append z78Ok
def z90 : Cubes := z79.append 256 z80
theorem z90Ok : Cover pMidSeven .post 512 z90 :=
  z79Ok.append z80Ok
def z91 : Cubes := z81.append 45 z82
theorem z91Ok : Cover pMidSeven .post 211 z91 :=
  z81Ok.append z82Ok
def z92 : Cubes := z83.append 176 z84
theorem z92Ok : Cover pMidSeven .post 263 z92 :=
  z83Ok.append z84Ok
def z93 : Cubes := z85.append 264 z86
theorem z93Ok : Cover pMidSeven .post 311 z93 :=
  z85Ok.append z86Ok
def z94 : Cubes := z88.append 316 z89
theorem z94Ok : Cover pMidSeven .post 828 z94 :=
  z88Ok.append z89Ok
def z95 : Cubes := z90.append 512 z91
theorem z95Ok : Cover pMidSeven .post 723 z95 :=
  z90Ok.append z91Ok
def z96 : Cubes := z92.append 263 z93
theorem z96Ok : Cover pMidSeven .post 574 z96 :=
  z92Ok.append z93Ok
def z97 : Cubes := z94.append 828 z95
theorem z97Ok : Cover pMidSeven .post 1551 z97 :=
  z94Ok.append z95Ok
def z98 : Cubes := z96.append 574 z87
theorem z98Ok : Cover pMidSeven .post 627 z98 :=
  z96Ok.append z87Ok
def z99 : Cubes := z97.append 1551 z98
theorem z99Ok : Cover pMidSeven .post 2178 z99 :=
  z97Ok.append z98Ok
def z100 : Cubes := (q12xInput.drop 45)
theorem z100Ok : Cover pMidSeven .post 211 z100 :=
  (q12xDone.slice (a:=45) (m:=211) (by decide +kernel)).cover
def z101 : Cubes := q13xInput
theorem z101Ok : Cover pMidSeven .post 256 z101 :=
  q13xDone.cover
def z102 : Cubes := q14xInput
theorem z102Ok : Cover pMidSeven .post 256 z102 :=
  q14xDone.cover
def z103 : Cubes := q15xInput
theorem z103Ok : Cover pMidSeven .post 256 z103 :=
  q15xDone.cover
def z104 : Cubes := q16xInput
theorem z104Ok : Cover pMidSeven .post 256 z104 :=
  q16xDone.cover
def z105 : Cubes := q17xInput
theorem z105Ok : Cover pMidSeven .post 256 z105 :=
  q17xDone.cover
def z106 : Cubes := q18xInput
theorem z106Ok : Cover pMidSeven .post 256 z106 :=
  q18xDone.cover
def z107 : Cubes := q19xInput
theorem z107Ok : Cover pMidSeven .post 256 z107 :=
  q19xDone.cover
def z108 : Cubes := q20xInput
theorem z108Ok : Cover pMidSeven .post 256 z108 :=
  q20xDone.cover
def z109 : Cubes := (q21xInput.drop 0)
theorem z109Ok : Cover pMidSeven .post 39 z109 :=
  (q21xDone.slice (a:=0) (m:=39) (by decide +kernel)).cover
def z110 : Cubes := (q72xInput.drop 255)
theorem z110Ok : Cover pMidSeven .post 1 z110 :=
  (q72xDone.slice (a:=255) (m:=1) (by decide +kernel)).cover
def z111 : Cubes := (q73xInput.drop 0)
theorem z111Ok : Cover pMidSeven .post 224 z111 :=
  (q73xDone.slice (a:=0) (m:=224) (by decide +kernel)).cover
def z112 : Cubes := (q103xInput.drop 87)
theorem z112Ok : Cover pMidSeven .post 425 z112 :=
  (q103xDone.slice (offset:=87) (m:=425) (by decide +kernel)).apply (z99Ok.routeTo (v:=(q103xLeft.drop 87)) (code:=0x047a047604740470046e045e045a045804530451044f044d043b043704320430042d042b04290427042504230421041f041d041b04190417041504130411040b040904070402040003fc03e503e103db03d903ca03c303c103bc03b503b303ad03a703a1060a060906080604039b039505f905f60826038c05f403820380037e037c037a03780376037403720370036e036c03620360035e035c035a035603540352034b034803460344033e033c033a032a032803220320031a03150310030e03090307030202fc02f902f602f402f202f002ee02ec02ea02e802e502e302e002de02dc02d802d602d402d202d002ce02cc02ca02c802c602c402c202c002be02bb02b902b702b502a602a402a0029e0298029302910279027702630243022a022502230220021e021c021a021602140212020c020a02070205020301fd01fb01f901f501f301f001e901e701e301e101dd01db05ef081c081801d3068a05e005dd05db05d708130811081001bf01bb0683068205d305d201ab01a901a801a601a401a301a201a0019f019d019b019901970196019401930191018f018d018b018a01880186018401820180017d017b017901770176017401720170016e016d016b016901670165016401620160015e015c015901580156015401520150014e014b014a01480146014401420141013f013e013c013a05cb07f505c907f105c507ec05c105be05bd05ba05b9012a07dd05b507ce07ca07c907c707c607c307c1067005ae07bd05ab07b805a907b507b207b0066f07ac07a50105079b059d0796079006650663078a00f5066000ea00e4086a0869077c058f0778065a0771058605850584075707520582057e0653057900c3074c07480650064f05770574064c0734064b057200af00ac064500a8056f00a6072d009d0099009505690091008c008a00840082007f007d007b00790077007500730070006e0860063d063b063906380637085f00690632085c00670065006300610631005d085a0859062d062c00560054005200480046062b08570628062700420040003e003c003b06240623003900380036003408550620061f00320852085100310030002e00250023084f061b061a084e0619061706150613061100210020001e001c00180016001400120010000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z99Ok.routeTo (v:=(q103xRight.drop 87)) (code:=0x047b047704750471046f045f045b04590454087c0450044e043c043804330431042e042c042a04280426042404220420041e041c041a0418041604140412040c040a04080403040103fd03e603e203dc03da03cb03c403c203bd03b603b403ae03a803a2060b03a0039f0605039c039605fa05f70390038d05f503830381037f037d037b03790377037503730371036f036d03630361035f035d035b035703550353034c034903470345033f033d033b032b032903230321031b03160311030f030a0308030302fd02fa02f702f502f302f102ef02ed02eb02e902e602e402e102df02dd02d902d702d502d302d102cf02cd02cb02c902c702c502c302c102bf02bc02ba02b802b602a702a502a1029f029902940292027a027802640244022b022602240221021f021d021b021702150213020d020b02080206020401fe01fc01fa01f601f401f101ea01e801e401e201de01dc05f001d801d601d401cb01c801c405dc05d801c2081201c101c001bc01b201b101af087902e701aa02e201a701a502bd02b401a102b3019e019c019a019802900195028d01920190018e0260025f018901870185024001810227017c017a01780222017501730171016f0219016c016a01680166021801630161015f015d015a02090157015501530151014f014c01f2014901470145014301da014001d9013d013b07f9080505ca07f207ed01b005c201ad013201ac012f012b07de07d007cf011f011e07c8011d011b01190115011307be05ac07b907b707b607b3010e010d066b07a60106066707980797079100f900f7078b00f600ed00eb00e500e000de077d059800dc077200da076907650761075807530583057f00ca00c500c4074d074900bd075e07440738073607350733073000b000ad00ab00a9057000a7072e009e009a0096063f0092008d008b008500830080007e007c007a0078007600740071006f006d006c063c063a006b006a063606340633085d0068006600640062005f005e0630062f062e005c005700550053004900470045062a0629004400430041003f003d062606250856003a062200600035072006210854003308530719061e061d002f002600240850061c00220716084d06180616061406120610060f001f001d00190017001500130011000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z113 : Cubes := (q104xInput.drop 0)
theorem z113Ok : Cover pMidSeven .post 72 z113 :=
  (q104xDone.slice (offset:=0) (m:=72) (by decide +kernel)).apply (z99Ok.routeTo (v:=(q104xLeft.drop 0)) (code:=0x056505630561055f055d055b055705550551054c054a054805460544053e053c053a0538053605340532052f052d05290526052405120510050a0508050304fc04fa04f504f304ef04ed04e904e704e404de04d404ce04c804c604c304c104bc04b9060d04b704b504b304b104ad04a904a704a504a304a1049f049d049b04990490048e048c048a0488048604820480) (by decide +kernel) (by decide +kernel)) (z99Ok.routeTo (v:=(q104xRight.drop 0)) (code:=0x0566056405620560055e055c055805560552055a054b054905470545053f053d053b05390537053505330530052e052a0527052505130511050b0509054f04fd04fb04f604f404f004ee04ea04e804e504df04d504cf04c904c704c404c204bd04ba060e04b804b604b404b204ae04aa04a804a604a404a204a0049e049c049a0491048f048d048b0489048704830481) (by decide +kernel) (by decide +kernel))
def z114 : Cubes := (q123xInput.drop 47)
theorem z114Ok : Cover pMidSeven .post 245 z114 :=
  (q123xDone.slice (offset:=47) (m:=245) (by decide +kernel)).apply (z99Ok.routeTo (v:=(q123xLeft.drop 47)) (code:=0x0554055305500531052c052b05280519051805020715071404f904f804f7071307120711071004e604dd04d304cd08810880087f087e087d04c004bb04ac04ab047f047e047d047c0463046204600455045206f806f706f6043e043d04360435040603ff03fe03f903f803f303f203e703e003d803d303ce03cd03c9087a03c003bb03ba03ac03ab03a603a5039e039d0399039803970394039303920391038f038a038903860359035803510350034f034e034d034a0331033003250324031c03140313030b030402fe02f802a302a2029d029c029b029a029702960295028f028e027d02720271026c026b0268026702660265026202610250024f024e024502420241023202310229022802110210020f020e02020201020001ff01f801f701ef01ee01ed01e501e001df068e01d501d201ce068b01c601c501c301ae015b014d013907f601310130012e012d07e00127012607da07d90674011701160114011201110875010c0873010b010a0109086e086b0102066600f400f300e900e800e700e600e200e100df0781078000dd0864065d08630768076700d707660760075f00d300cf00ce00c700c6086100bf00ba00b700b600b100ae00aa00970072005b005a0059005800510050004f004e004d004c004b004a002d002c002b002a002900280027001b001a) (by decide +kernel) (by decide +kernel)) (z99Ok.routeTo (v:=(q123xRight.drop 47)) (code:=0x0568056705590543054205410540054e054d0523052205210520051f051e051d051c051b051a04ec04eb04d804d7070f070e070d070c070b04d604c504b004af0498049704960494046d046c046b046a0469044804470446044504440443044204950410040f04930492040e040d046803e903e80467044103d003cf087b03c503bf03be03b203b103b003af060c060705ff05fe039a05fd05fc05fb05f806060601038e05f2036b036a03690368036703660365036403430342034103400385031f031e031d03840306030502b202b102b002af02ae02ad02ac02ab02aa02a902a8028c028b028a02890288028702860285028202810280025e025d025c025702560255023f023e0239023802840283027f027e025b025a0259025802540253023d023c023b023a0237023605f105ec068d01d105e805e105df05de05d4018c0183068105cf05c005bc067c067b068007fc07ea05cd07e705c705bf05b005bb05af012c0878066e0876066d07bb07ae0877086f0668059e0793079205a405a3059505940871078300f20593065f058a086808670866077605890773065b076e05870656075a0759057c057b08650862057a07410740064706460571056a00810635085e0728085b072707260725072407230722085807210037071f071e071d071c071b071a07180717) (by decide +kernel) (by decide +kernel))
def z115 : Cubes := (q137xInput.drop 292)
theorem z115Ok : Cover pMidSeven .post 220 z115 :=
  (q137xDone.slice (offset:=292) (m:=220) (by decide +kernel)).apply (z99Ok.routeTo (v:=(q137xLeft.drop 292)) (code:=0x06b002da027b02750273026f026d0269025206ad06ab06a906a706a506a4024c024b024a024902480246069f082002350234081e069c069a06980696069506930691068f022f01ec01eb01e601d7081a081901d001cf081501cd01cc01ca01c90688068701c705d9068501be01bd080e080d080c01ba01b9080801b701b601b501b401b308030802017e080007ff07fe07fa01370136067e067d0135013407ee013307eb067a07e907e8067907e407e207e10129012807df0125012407d707d607d5012301220677012107cd01200675011c0673011a07c20671011807bf0110010f07b407b1066c07ad066a07aa07a9087207a8087007a401080107086c07a0079f01040103079c010000ff00fe00fc00fb00fa00f80664078d078c0789078800f10662078700f000ef00ee078500ec00e3077f077e0779077700db0774065900d900d80657076a00d6076200d500d4065500d2075400d100d00751075000cd00cc00cb074e00c900c8065200c2065100c100c000be00bc00bb074500b90742073e073d073b00b800b500b400b3064800b200a500a400a30644072c00a100a0009f009c009b00980641072900940093008f008e00870086) (by decide +kernel) (by decide +kernel)) (z99Ok.routeTo (v:=(q137xRight.drop 292)) (code:=0x02fb02db027c027602740270026e026a06af06ae06ac06aa06a806a60251024d06a306a206a106a0024708220821069e069d081f081d069b0699069702330694069206900230022e022d022c081b05ee05ed068c05e705e6081405e5068905e405e305e2068605da080f0817081605eb05ea05e9080b080a080901b8080708060684080405d605d5017f080105d105d005cc013807f407f305c807f007ef05c605c405c307fd07fb05ce07e607e507e305b807f807f7067f07dc07db07d805b705b6067807d207d1067605b407cc07cb07c507c4067205b305b207c005b107d407d305a805a707bc07ba07ab0874066905a205a105ad05aa07a307a2086d07a105a0079e079d059f0101079a079900fd07950794078f078e059c059b059a059907af05a605a50661078605970596078407a705910590078205920775065c05880658076d076c076b07640763075d075c075b07560755077b077a058e058d0654074f05810580065e058c058b0770076f074b074a07470746057d05780743064e073f057605750737064a073207310649072f064d073c073a0739057300a20643072b0642056e072a056d056c0640056b0090063e00890088) (by decide +kernel) (by decide +kernel))
def z116 : Cubes := (q138xInput.drop 0)
theorem z116Ok : Cover pMidSeven .post 127 z116 :=
  (q138xDone.slice (offset:=0) (m:=127) (by decide +kernel)).apply (z99Ok.routeTo (v:=(q138xLeft.drop 0)) (code:=0x05160514050e050c05060504050004fe04f104e204e004db04d904d104d004cb04ca07070706084a04bf04be0484046504640701070006ff06fe0456084908470846043f06f106ef06ee06ed0405040403fb03fa03f603f403f003ee03ec03ea03e403e306e906e803de03dd06e606e506e306e103d606e003d506de06dc03d406da06d903d106d606d406d206d108410840083f083e083d083c06d006cf06ce03cc06cb06ca083903c703c60837083506c706c608320830082e082d06c3082b082903b803b703aa03a906bf06be03a30602038b038803870338033603340332032e032c032606bc031706ba06b806b606b5030c06b402ff0824082306b1) (by decide +kernel) (by decide +kernel)) (z99Ok.routeTo (v:=(q138xRight.drop 0)) (code:=0x05170515050f050d05070505050104ff04f204e304e104dc04da04d2070a04cc07090708084c084b0705070404850466070307020461045d045c045706f506f406f3044006f206f0043a0439047904780473047203f703f503f103ef03ed03eb044c06fd06fc06fb03df06e706fa06f906e406e203d7044b044a06df06dd044906db03d206d806d706d506d30848084508440843084206ec06eb06ea0434042f06cd06cc083b083a03c806c90838083606c8083408330831082f06c506c4082c082a03b906c206c106c00828082703a40603060006bd05f30339033703350333032f032d03270319031806bb06b906b70312030d03010300082506b306b2) (by decide +kernel) (by decide +kernel))
def z117 : Cubes := z100.append 211 z101
theorem z117Ok : Cover pMidSeven .post 467 z117 :=
  z100Ok.append z101Ok
def z118 : Cubes := z102.append 256 z103
theorem z118Ok : Cover pMidSeven .post 512 z118 :=
  z102Ok.append z103Ok
def z119 : Cubes := z104.append 256 z105
theorem z119Ok : Cover pMidSeven .post 512 z119 :=
  z104Ok.append z105Ok
def z120 : Cubes := z106.append 256 z107
theorem z120Ok : Cover pMidSeven .post 512 z120 :=
  z106Ok.append z107Ok
def z121 : Cubes := z108.append 256 z109
theorem z121Ok : Cover pMidSeven .post 295 z121 :=
  z108Ok.append z109Ok
def z122 : Cubes := z110.append 1 z111
theorem z122Ok : Cover pMidSeven .post 225 z122 :=
  z110Ok.append z111Ok
def z123 : Cubes := z112.append 425 z113
theorem z123Ok : Cover pMidSeven .post 497 z123 :=
  z112Ok.append z113Ok
def z124 : Cubes := z114.append 245 z115
theorem z124Ok : Cover pMidSeven .post 465 z124 :=
  z114Ok.append z115Ok
def z125 : Cubes := z117.append 467 z118
theorem z125Ok : Cover pMidSeven .post 979 z125 :=
  z117Ok.append z118Ok
def z126 : Cubes := z119.append 512 z120
theorem z126Ok : Cover pMidSeven .post 1024 z126 :=
  z119Ok.append z120Ok
def z127 : Cubes := z121.append 295 z122
theorem z127Ok : Cover pMidSeven .post 520 z127 :=
  z121Ok.append z122Ok
def z128 : Cubes := z123.append 497 z124
theorem z128Ok : Cover pMidSeven .post 962 z128 :=
  z123Ok.append z124Ok
def z129 : Cubes := z125.append 979 z126
theorem z129Ok : Cover pMidSeven .post 2003 z129 :=
  z125Ok.append z126Ok
def z130 : Cubes := z127.append 520 z128
theorem z130Ok : Cover pMidSeven .post 1482 z130 :=
  z127Ok.append z128Ok
def z131 : Cubes := z129.append 2003 z130
theorem z131Ok : Cover pMidSeven .post 3485 z131 :=
  z129Ok.append z130Ok
def z132 : Cubes := z131.append 3485 z116
theorem z132Ok : Cover pMidSeven .post 3612 z132 :=
  z131Ok.append z116Ok
def z133 : Cubes := (q21xInput.drop 39)
theorem z133Ok : Cover pMidSeven .post 217 z133 :=
  (q21xDone.slice (a:=39) (m:=217) (by decide +kernel)).cover
def z134 : Cubes := q22xInput
theorem z134Ok : Cover pMidSeven .post 256 z134 :=
  q22xDone.cover
def z135 : Cubes := q23xInput
theorem z135Ok : Cover pMidSeven .post 256 z135 :=
  q23xDone.cover
def z136 : Cubes := q24xInput
theorem z136Ok : Cover pMidSeven .post 256 z136 :=
  q24xDone.cover
def z137 : Cubes := q25xInput
theorem z137Ok : Cover pMidSeven .post 256 z137 :=
  q25xDone.cover
def z138 : Cubes := q26xInput
theorem z138Ok : Cover pMidSeven .post 256 z138 :=
  q26xDone.cover
def z139 : Cubes := q27xInput
theorem z139Ok : Cover pMidSeven .post 256 z139 :=
  q27xDone.cover
def z140 : Cubes := q28xInput
theorem z140Ok : Cover pMidSeven .post 256 z140 :=
  q28xDone.cover
def z141 : Cubes := q29xInput
theorem z141Ok : Cover pMidSeven .post 256 z141 :=
  q29xDone.cover
def z142 : Cubes := (q30xInput.drop 0)
theorem z142Ok : Cover pMidSeven .post 245 z142 :=
  (q30xDone.slice (a:=0) (m:=245) (by decide +kernel)).cover
def z143 : Cubes := (q73xInput.drop 224)
theorem z143Ok : Cover pMidSeven .post 32 z143 :=
  (q73xDone.slice (a:=224) (m:=32) (by decide +kernel)).cover
def z144 : Cubes := q74xInput
theorem z144Ok : Cover pMidSeven .post 256 z144 :=
  q74xDone.cover
def z145 : Cubes := (q75xInput.drop 0)
theorem z145Ok : Cover pMidSeven .post 174 z145 :=
  (q75xDone.slice (a:=0) (m:=174) (by decide +kernel)).cover
def z146 : Cubes := (q104xInput.drop 72)
theorem z146Ok : Cover pMidSeven .post 440 z146 :=
  (q104xDone.slice (offset:=72) (m:=440) (by decide +kernel)).apply (z132Ok.routeTo (v:=(q104xLeft.drop 72)) (code:=0x02c402c202c002be02bc02b902b702b502b302b102af02ad02ab02a902a70d550d530d51095f095e0d4f095c0d4b095b09580955095409530d48029f0d440a7d0d420d3f0d3c0d3b0d390d380d3502970294094f0d2e0291028b094d0288094c094a09490948094709450c0f0d2c027b0279027802760274027302720270026f026d026c026b026902680267026502640263026202610260025e025c025a025802560255025402520250024e024c024a024802460245024302420240023e023c023a023902380236023402320230022e022d022c022a02280226022402220221021f021e021c021a021802160215021402120210020e020d020b020a02090207020502030202020001ff01fd01fb01fa01f901f701f601f501f401f301f101ef01ed01eb01e901e701e501e301e101df01dd01db01d901d801d601d401d201d001ce01cc01ca01c801c701c501c301c101bf01be01bc01ba01b801b601b401b301b201b001ae01ac01aa01a801a601a401a201a0019e019c019b019a01980196019401920190018e018c018a018901870186018401820180017e017c017b017a01780176017501730171016f016d016b016901670166016501630161015f015d015c015a015901570155015301520151014f014d014c014a014901470146014401420140013e013c013a01380136013401320130012e012c012a012809420941093d093a09380c0e01240c0c0d230d210d1f0a670d1a09340d180d160d150d130d0f09310d0d0c030d0b09300d090d07092f0d050c02092d0c00092c0a5c0113092a0929010c0a5b0bfc0a5a09220bf80d000cfd0cfb0bf40bf20cf70bf00cf500ff0cee091c0cec0cea091b0ce8091a00fb091900f800f500f20914091300ee00eb0ce40a4900e500df0cdf0cde0cdb0cd90cd70cd40a4009090a3d0907090500d809040a3b0cd200d309030cce0ccc0cca00cd0a3800c900c70901090008fe00c200bf00bd0a370cc500ba0a350cc300b700b400b200b000ad0cc100ab00a900a700a500a300a1009e009c009a0098009600940091008f008d0be1008a00870086008300810a1d0a1c0a1b0a1a006f006d006b0bdf0bdd006800660a120a110bdb0bd90bd70bd50a0a005b005900570a090050004c004a0048004600450040003f003c003800360bd20bd00bce0032002b002a002800260bcc001a0019001800170010000e00080006000400020000) (by decide +kernel) (by decide +kernel)) (z132Ok.routeTo (v:=(q104xRight.drop 72)) (code:=0x02c502c302c102bf02bd02ba02b802b602b402b202b002ae02ac02aa02a80d56053b0d520d500d590539096d0d4c0a820c1c052d052b09670d4902a00d4505280d430d400d3d029c0d3a029b0d36029802950d300d2f0292028c0c1102890c1002840283028202810946027d0d2d027c027a04e70277027504e004db027104ca026e04ad04ac026a0497049602660481046e04560420041f025f025d025b02590257041e041d02530251024f024d024b024902470412024404110241023f023d023b040204010237023502330231022f03f003ef022b022902270225022303e0022003db021d021b0219021703c603c502130211020f03a6020c03a503a402080206020403920201039101fe01fc0381038001f8037903740361035c01f201f001ee01ec01ea01e801e601e401e201e001de01dc01da032f01d701d501d301d101cf01cd01cb01c9032c01c601c401c201c0032b01bd01bb01b901b701b50324032301b101af01ad01ab01a901a701a501a301a1019f019d031e031d01990197019501930191018f018d018b031401880313018501830181017f017d03060305017901770304017401720170016e016c016a016802fb02fa016401620160015e02f1015b02ec01580156015402db02da0150014e02c7014b02c6014802bb014501430141013f013d013b01390137013501330131012f012d012b01290a700d2b0d2a012609390d2801250d250d240c080d2001210d1b0d1901200d17011f0d140d1009320d0e0c040d0c0d0a011b0d080d06011901180c0101170bff0116011401120111010d010a010701050bf90d010bf70bf60cfc0bf50bf30cf80bf10cf601000cef0a4f0ced0ceb0a4e0ce90ce700fc0beb00f900f600f3091500f000ef00ec00ea0be900e600e00bea0ce30cdc0ce20cd80ce100dc090a00db09080be800d900d600d50cd300d40ccf00d20ccd0ccb00ce00cc00ca00c800c60cc70be200c300c000be00bc0cc600bb00b90cc400b800b500b300b100ae0cc200ac00aa00a800a600a400a2009f009d009b00990097009500920090008e008c008b00880a290a2800820080007d007c007b0070006e006c0be00bde00690067006200610bdc0bda0bd80bd6005d005c005a005800530051004d004b004900470a0100410a00003d0bd400370bd30bd10bcf09f6002c09f5002909e80bcd09e709e609e509e40011000f09db0007000500030001) (by decide +kernel) (by decide +kernel))
def z147 : Cubes := q105xInput
theorem z147Ok : Cover pMidSeven .post 512 z147 :=
  q105xDone.apply (z132Ok.routeTo (v:=q105xLeft) (code:=0x0b270da7060d0c5f0da50da3060b0b24060906070c5e0b2206050603060105ff0da00d9e0b200d9c05fe0b1e05fc05fb05f905f705f505f305f105ef05ed05eb05e905e705e505e305e105df05dd05db05d905d705d505d305d105cf05cd05cb05c905c705c505c305bf0b1b0b190b1705bb05b905b70b150b1405b405b20b1105b00b0d0b0a0b060b020b000afe0c5905ad0afc0c570c550c540c520af90c500d9a0af70d980c4d0d960c4b0c4a0c480af60c450d930d910d8f0c440c420d8c0d8a0d880af50c3f0d860d840d820d800d7e0d7c0c3d0d7a05ac0c3b05aa05a805a605a405a205a0059e059c059a05980596059405920590058e058c058a0af205880586058405820aee0580057e057c057a0aed05770aeb05750c390c370ae90571056f0ae8056c056a0c350c330ae5056705650c3105630c3005610c2e055d0d780ade0c2d0adc055b0c2b0ada055505530551054f098909850d7209840c270d6f09800d6e0d6c097f0d6a097b097a09790977097609730972097105400acd0d660d640d5f0d5d0d5c0d5a0536096c0533096b0530096a096909680526052405220520051e051c051a05180516051405120510050e050c050a0508050605040502050004fe04fc04fa04f804f604f404f204f004ee04ec04ea04e804e504e304e104de04dc04d904d704d504d304d104cf04cd04cb04c804c604c404c204c004be04bc04ba04b804b604b404b204b004ae04aa04a804a604a404a204a0049e049c049a0498049404920490048e048c048a0488048604840482047f047d047b04790477047504730471046f0ac6046a0468046604640ac404630461045f045d045b0459045704550ac00453045104500abb044e044c044a044804460ab90ab7044404420ab50440043e043c043a04390ab204370ab0043504330431042f042d0aae042c042a04280427042504230421041b0419041704150413040f040d040b040904070405040303ff03fd03fb03f903f703f503f303f103ed03eb03e903e703e503e303e103de03dc03d903d703d503d303d103cf03cd03cb03c903c703c303c103bf03bd03bb03b903b703b503b303b103af03ad03ab03a903a70aac03a10aaa039f039d039b03990397039503930aa8038f0aa6038d038c038a03880386038403820aa30aa1037f0a9e0a9c037e037c037a037703750a9a0a980a960a9403720370036e036c036a0368036603640362035f035d0a93035a035903570a8e035503530351034f034d034b034903470a8c0a8a034303420340033e033c033a03380336033403320330032d0329032703250321031f031b0319031703150311030f030d030b030903070302030002fe02fc02f802f602f402f202ef02ed02ea02e802e602e402e202e002de02dc02d802d602d402d202d002ce02cc02ca02c8) (by decide +kernel) (by decide +kernel)) (z132Ok.routeTo (v:=q105xRight) (code:=0x0c610da80b260c600da60da4060c0b25060a06080da20b2306060604060206000da10d9f0c5c0d9d0b1f0c5b05fd0b1d05fa05f805f605f405f205f005ee05ec05ea05e805e605e405e205e005de05dc05da05d805d605d405d205d005ce05cc05ca05c805c605c405c00b1c0b1a0b1805bc05ba05b80b1605b605b505b30d9b05b10b0e05af0b070b030b010aff0c5a05ae0afd0c580c560afb0c530afa0c510c4f0af80d990c4e0d970c4c0d950c490c470c460d940d920d900d8e0c430d8d0d8b0d890c410c400d870d850d830d810d7f0d7d0c3e0d7b0af40c3c05ab05a905a705a505a305a1059f059d059b05990597059505930591058f058d058b0af305890587058505830aef0581057f057d057b057905780aec05760c3a0c380aea05720570056e056d056b0c360c340569056805660c3205640ae005620c2f055e0d790adf0d770add055c0c2c0adb05560554055205500d7409860d730d71054d0d700981054c0d6d0d6b054b097c0c240c2309780d690547054605450541053e0d670d65053c0d5e053a0d5b05370c2205340ac80531052e052c052a0527052505230521051f051d051b05190517051505130511050f050d050b0509050705050503050104ff04fd04fb04f904f704f504f304f104ef04ed04eb04e904e604e404e204df04dd04da04d804d604d404d204d004ce04cc04c904c704c504c304c104bf04bd04bb04b904b704b504b304b104af04ab04a904a704a504a304a1049f049d049b0499049504930491048f048d048b04890487048504830480047e047c047a047804760474047204700ac7046b0469046704650ac50ac304620460045e045c045a04580ac20ac1045404520abd0abc044f044d044b044904470aba0ab8044504430ab60441043f043d043b0ab40ab304380ab10436043404320430042e0aaf0d58042b04290aad042604240422041c041a0418041604140410040e040c040a040804060404040003fe03fc03fa03f803f603f403f203ee03ec03ea03e803e603e403e203df03dd03da03d803d603d403d203d003ce03cc03ca03c803c403c203c003be03bc03ba03b803b603b403b203b003ae03ac03aa03a803a303a20aab03a0039e039c039a0398039603940aa903900aa7038e0aa5038b03890387038503830aa40aa20aa00a9f0a9d0a9b037d037b037803760c210a990a970a9503730371036f036d036b03690367036503630360035e0c20035b0a9003580a8f0356035403520350034e034c034a03480a8d0a8b03440a890341033f033d033b03390337033503330331032e032a0328032603220320031c031a0318031603120310030e030c030a03080303030102ff02fd02f902f702f502f302f002ee02eb02e902e702e502e302e102df02dd02d902d702d502d302d102cf02cd02cb02c9) (by decide +kernel) (by decide +kernel))
def z148 : Cubes := q106xInput
theorem z148Ok : Cover pMidSeven .post 512 z148 :=
  q106xDone.apply (z132Ok.routeTo (v:=q106xLeft) (code:=0x08f108ef08ed08eb08e908e708e508e208e008de08dc08da08d808d608d408d208d008ce08cc08ca08c808c408c208c008be08bc08ba08b808b608b408b208b008ae0bca08ac08aa0bc608a808a608a408a208a0089e089a0cbf0cbe0898089609d509d309d109cf09cd088d088b08890887088508830881087f087d087a08780876087408720870086e086c086a08680866086408610bc1085f085e085c085a0858085608540851084f084d084b0849084508430841083f083d083b08390bbf08370bbd08320bbb0bba0bb80cbd0bb50cbb08300bb30cb80e1a0bb00e180bae0e160e140cb50bab0cb30cb00cae0829082708250821081f0ba8081c081a0817081508130ba608100cad0ba40e110cac080b0cab0e0d08090caa0ca80ca60e0b0e09080608020ba007ff07fb07f90b9d0e0707f70b9c07f409ca09c509c407ee09c209c007ec09bd09bb09b909b809b709b609b509b409b309b209b109b009af09ae07dd07da0b9b09ac07d707d407d307d107cf07cd07cb07ca07c707c307bf07bd07bc07ba07b907b707b507b307b107af07aa07a907a707a507a307a207a0079e0ca20b94079c079a0b920796079407920790078e078c078a07880786078407820780077e077d077b07790777077507730771076f076d076b0769076807670b910b8f0b8d075a0e05075707550b850b7f0e040e030c9b0e010b7e0dff0b7c0c990b7a0b780c970c950dfd0dfb0c940df80df60751074f074d074b07490747074507430741073f073d073b07390b730736073407320730072f072d072b07270b710b700b6e0b6c0b6a0b68072407220b670b650720071f071d071b0c900df407190c8e0b5f0df20df00c8a0dee0dec0c890b5e0dea0c88071707150de80de60de40de20b5b0de10ddf0ddd0c860dda0dd80dd60dd50dd30dd10dcf0dcd0c850c8407140dca0c830dc80dc60dc40dc20dc00c820dbd0dbb07120710070e070c070a0708070607040702070006fe0b5906fb0c8106f906f706f50b570c7f0db906f206f00b5506ef06ed0b5406ea0c7d06e80db70c7c0db50db406e606e406e206e00b5206dd09a806d709a40c7809a30c760c7509a10c7409a0099d0c72099c099809960995099409930992099106c506c306c00b480c7009900c6f0db10db00c6e098d098c098b06b206b006ae06ac06aa06a806a606a406a206a0069c069a06980696069406920690068c068a06880686068406820680067c067a06780676067406720670066e066c066a06680666066406620660065e065c065a06580656065406520650064e064c064a06480646064406420640063e063c063a06300b45062e062b062906270b400626062406220b390b370c6c0b34061d061c0c6a0c680b320b31061a06180b2f06170dae0dac0daa061506130c6306110b29060f060e) (by decide +kernel) (by decide +kernel)) (z132Ok.routeTo (v:=q106xRight) (code:=0x08f208f008ee08ec08ea08e808e608e308e108df08dd08db08d908d708d508d308d108cf08cd08cb08c908c508c308c108bf08bd08bb08b908b708b508b308b108af0bcb08ad08ab0bc708a908a708a508a308a1089f089b0cc00bc30899089709d609d409d209d009ce088e088c088a08880886088408820880087e087b08790877087508730871086f086d086b08690867086508620bc208600bc0085d085b08590857085508520850084e084c084a0846084408420840083e083c083a08380bbe083408330bbc08310bb90bb70bb60cbc0bb40cba0cb90e1b0bb10e190baf0e170e150cb60bac0cb40cb10caf082a0828082608220820081e081d081b081808160814081208110ba5080f0e120ba3080c0ba20e0e080a0ba10ca90ca70e0c0e0a080708030801080007fc07fa0b9e0ca407f807f607f509cb09c6089507ef09c3089407ed089309bc089207e9089107e707e6089007e507e4088f07e307e207e107de07db07d80b9a087c07d5085307d207d007ce07cc084807c807c407c007be083607bb083507b807b607b407b207b007ab0b9607a807a607a4082c07a1079f0e130ca1079d079b0b930797079507930791078f078d078b07890787078507830781077f082b077c077a07780776077407720770076e076c076a0824082307600b900b8e075b0b860758075608190b800e100e0f0c9c0e020c9a0e000b7d0dfe0c980b790ca50c960e080dfc0dfa0df90df70b760750074e074c074a07480746074407420740073e073c073a073807370735073307310808072e072c07280b7207260b6f0b6d0b6b0b690725072307210b6608050804071e071c0b620df5071a0c8f07180df30df10c8b0def0ded0b9f07fe0deb0b5d07fd07160de90de70de50de30b5c0c870de00dde0ddc0ddb0dd90dd70e060dd40dd20dd00dce0dcc0ca307f30dcb0b5a0dc90dc70dc50dc30dc10dbf0dbe0dbc07130711070f070d070b0709070707050703070106ff06fd06fc0b5806fa06f806f606f40c800dba06f306f10b5607f206ee06ec06eb0c7e06e90db80b530db60c7b06e706e506e306e106df06de0db306d809a506d60c7706d506d40b4b06d30c73099e06d10b4a099906ce06cc06cb06ca06c906c806c606c406c106bf0db20b4706be06bd06bb06b906b606b506b406b306b106af06ad06ab06a906a706a506a306a1069d069b06990697069506930691068d068b06890687068506830681067d067b06790677067506730671066f066d066b06690667066506630661065f065d065b06590657065506530651064f064d064b06490647064506430641063f063d063b06310b46062f0b42062a06280b410b3b062506230b3a0b380c6d0b35061e0b330c6b0c690c670c66061b06190b300b2c0daf0dad0dab061606140da906120c6206100b28) (by decide +kernel) (by decide +kernel))
def z149 : Cubes := (q107xInput.drop 0)
theorem z149Ok : Cover pMidSeven .post 4 z149 :=
  (q107xDone.slice (offset:=0) (m:=4) (by decide +kernel)).apply (z132Ok.routeTo (v:=(q107xLeft.drop 0)) (code:=0x09d808f708f508f3) (by decide +kernel) (by decide +kernel)) (z132Ok.routeTo (v:=(q107xRight.drop 0)) (code:=0x09d908f808f608f4) (by decide +kernel) (by decide +kernel))
def z150 : Cubes := (q123xInput.drop 292)
theorem z150Ok : Cover pMidSeven .post 194 z150 :=
  (q123xDone.slice (offset:=292) (m:=194) (by decide +kernel)).apply (z132Ok.routeTo (v:=(q123xLeft.drop 292)) (code:=0x0bc90bc80ba90ba707f107f007eb07ea07e807dc0b950b8b0b8a0b890b880b870b840ca00c9f0c9e0c9d0b830b820b810c920c910b750b740b640b630b610b600c8d0c8c06db06da06d006cf06cd06ba06b70b440b430b3f0b3e0b3d0b3c0b2e0b2d0c650c640b2b0b2a0c5d0b210b130b120b100b0f0b0c0b0b0b090b080b050b04057405730560055f055a0559055805570c290ad605480acc053d0d600abf0abe034603450d540d4e0d4d0d41029d0d3e0a79029a0a7602990d340d33028f028e0a6f0a6801220d1e0c070d1c0a62011e0a61011d0a600a5f010b010901060d030a540103010201010a5200fd00f100e900e800e700e300e20ce00a440a4300dd0cd60cd50be300d700d100d00a3900cf00c500c4008900850084007f007e007a007900780077007600750074007300720071006a006500640a1300630060005f005e005600550054004400430042003e003a003900350034003300310030002f002e002d002500240023002200210020001f001e001d001c001b0012000b000a0009) (by decide +kernel) (by decide +kernel)) (z132Ok.routeTo (v:=(q123xRight.drop 292)) (code:=0x08c708c60863084709cc09c809bf09be09ba09c707d607c907c607c507c207c10766076507620761075f075e075d075c0b7b07540753075207640763072a07290b8c07590b5109ab099b099a099706bc098e069f069e0639063806350634068f068e0b3606210620061f067f067e063706360633063205c205c105be05bd062d062c0af10af00ae70ae60ae40ae30ae20ae1098a0ad909750c2a0ad00970046d046c0a920a9109660961096009650d4a09520a860a850a7b0a7a0d3709510d320d3109440a710d290d22093709360a6e0a6d0a650a6409330c050d040a630108092809270cff0cfe0a5609210cf409160ce60ce50a4a0cf30cf2091d09120a460cdd0cda090f091009060cd10cd00a450a3a0cc90cc80a300a2f0a2d0a2e0a2c0a270a260a250a240a230a210a2a0a200a1f0a1e0a220a190a180a170a160a150a140a0e0a0d0a0c0a0b0a070a060a050a030a040a0209ff09fe09fd09fc09fb09fa09f909f809f409f309f209f109f009ef09ee09ed09ec09eb09ea09e309e209e109e0) (by decide +kernel) (by decide +kernel))
def z151 : Cubes := (q138xInput.drop 127)
theorem z151Ok : Cover pMidSeven .post 144 z151 :=
  (q138xDone.slice (offset:=127) (m:=144) (by decide +kernel)).apply (z132Ok.routeTo (v:=(q138xLeft.drop 127)) (code:=0x08f908e4089d089c0bb20cb20baa080e080d07e007df07d90b990b980b970c930b7706dc0b4f06d90b4d0b4c06d206c70b4906c20c7106b8054e0c280c260ad50ad40c25054a05490544054305420acf053f0d620d6105380aca05350532052f05290a880a870a8402a602a50a8002a402a302a202a1029e0c190c170a7c0c150a780a770296029302900c13028d0a73028a0287028602850280027f027e0a6c01270a6901230c090d1d0c060d120d11011c011a0a5e0a5d01150110010f010e0bfd0bfa0a5901040cfa0cf90a530a5100fe0a500cf10cf00bed00fa0a4b00f700f400ed00e400e100de0a470a420be60a410be50a3f0a3e00da00cb00c10a3600b60a3400af0a320a310a2b0a0f0052004e09f709e9001609dd00140013000c) (by decide +kernel) (by decide +kernel)) (z132Ok.routeTo (v:=(q138xRight.drop 127)) (code:=0x09da09d70bc50bc4082f082e082d0bad0cb709ad09c909c107ae07ad07ac079907980b5009aa0b4e09a609a2099f0c7a09a90c7909a7098f0ad8098709830982097e097d0ad30ad20d760d750ad709880ace0d63096f0acb096e0ac90ad109740d6809640962095d0a830a81095a0a7f09570d570c1f0c1b0c1e0c1809630c160c1409500a750a740c1d09590c12094e0a7e0a720956094b0d470d460c1a0940093b09430c0d0c0a09350a66093f093e0a6b0a6a093c092e092b0d270d260c0b0bfe0bfb09250a570d0209260920091f0bef091e0a5809240bee0bec0923091809170a550a480a4d0a4c0911090e0be7090d090c0be4090b0a3c090208fd08ff08fc08fb0a3308fa00a000930a100a08004f003b002709df09de001509dc000d) (by decide +kernel) (by decide +kernel))
def z152 : Cubes := z133.append 217 z134
theorem z152Ok : Cover pMidSeven .post 473 z152 :=
  z133Ok.append z134Ok
def z153 : Cubes := z135.append 256 z136
theorem z153Ok : Cover pMidSeven .post 512 z153 :=
  z135Ok.append z136Ok
def z154 : Cubes := z137.append 256 z138
theorem z154Ok : Cover pMidSeven .post 512 z154 :=
  z137Ok.append z138Ok
def z155 : Cubes := z139.append 256 z140
theorem z155Ok : Cover pMidSeven .post 512 z155 :=
  z139Ok.append z140Ok
def z156 : Cubes := z141.append 256 z142
theorem z156Ok : Cover pMidSeven .post 501 z156 :=
  z141Ok.append z142Ok
def z157 : Cubes := z143.append 32 z144
theorem z157Ok : Cover pMidSeven .post 288 z157 :=
  z143Ok.append z144Ok
def z158 : Cubes := z145.append 174 z146
theorem z158Ok : Cover pMidSeven .post 614 z158 :=
  z145Ok.append z146Ok
def z159 : Cubes := z147.append 512 z148
theorem z159Ok : Cover pMidSeven .post 1024 z159 :=
  z147Ok.append z148Ok
def z160 : Cubes := z149.append 4 z150
theorem z160Ok : Cover pMidSeven .post 198 z160 :=
  z149Ok.append z150Ok
def z161 : Cubes := z152.append 473 z153
theorem z161Ok : Cover pMidSeven .post 985 z161 :=
  z152Ok.append z153Ok
def z162 : Cubes := z154.append 512 z155
theorem z162Ok : Cover pMidSeven .post 1024 z162 :=
  z154Ok.append z155Ok
def z163 : Cubes := z156.append 501 z157
theorem z163Ok : Cover pMidSeven .post 789 z163 :=
  z156Ok.append z157Ok
def z164 : Cubes := z158.append 614 z159
theorem z164Ok : Cover pMidSeven .post 1638 z164 :=
  z158Ok.append z159Ok
def z165 : Cubes := z160.append 198 z151
theorem z165Ok : Cover pMidSeven .post 342 z165 :=
  z160Ok.append z151Ok
def z166 : Cubes := z161.append 985 z162
theorem z166Ok : Cover pMidSeven .post 2009 z166 :=
  z161Ok.append z162Ok
def z167 : Cubes := z163.append 789 z164
theorem z167Ok : Cover pMidSeven .post 2427 z167 :=
  z163Ok.append z164Ok
def z168 : Cubes := z166.append 2009 z167
theorem z168Ok : Cover pMidSeven .post 4436 z168 :=
  z166Ok.append z167Ok
def z169 : Cubes := z168.append 4436 z165
theorem z169Ok : Cover pMidSeven .post 4778 z169 :=
  z168Ok.append z165Ok
def z170 : Cubes := (q30xInput.drop 245)
theorem z170Ok : Cover pMidSeven .post 11 z170 :=
  (q30xDone.slice (a:=245) (m:=11) (by decide +kernel)).cover
def z171 : Cubes := q31xInput
theorem z171Ok : Cover pMidSeven .post 256 z171 :=
  q31xDone.cover
def z172 : Cubes := q32xInput
theorem z172Ok : Cover pMidSeven .post 256 z172 :=
  q32xDone.cover
def z173 : Cubes := q33xInput
theorem z173Ok : Cover pMidSeven .post 256 z173 :=
  q33xDone.cover
def z174 : Cubes := q34xInput
theorem z174Ok : Cover pMidSeven .post 256 z174 :=
  q34xDone.cover
def z175 : Cubes := q35xInput
theorem z175Ok : Cover pMidSeven .post 256 z175 :=
  q35xDone.cover
def z176 : Cubes := q36xInput
theorem z176Ok : Cover pMidSeven .post 256 z176 :=
  q36xDone.cover
def z177 : Cubes := q37xInput
theorem z177Ok : Cover pMidSeven .post 256 z177 :=
  q37xDone.cover
def z178 : Cubes := q38xInput
theorem z178Ok : Cover pMidSeven .post 256 z178 :=
  q38xDone.cover
def z179 : Cubes := q39xInput
theorem z179Ok : Cover pMidSeven .post 256 z179 :=
  q39xDone.cover
def z180 : Cubes := q40xInput
theorem z180Ok : Cover pMidSeven .post 256 z180 :=
  q40xDone.cover
def z181 : Cubes := (q41xInput.drop 0)
theorem z181Ok : Cover pMidSeven .post 50 z181 :=
  (q41xDone.slice (a:=0) (m:=50) (by decide +kernel)).cover
def z182 : Cubes := (q75xInput.drop 174)
theorem z182Ok : Cover pMidSeven .post 82 z182 :=
  (q75xDone.slice (a:=174) (m:=82) (by decide +kernel)).cover
def z183 : Cubes := q76xInput
theorem z183Ok : Cover pMidSeven .post 256 z183 :=
  q76xDone.cover
def z184 : Cubes := (q77xInput.drop 0)
theorem z184Ok : Cover pMidSeven .post 72 z184 :=
  (q77xDone.slice (a:=0) (m:=72) (by decide +kernel)).cover
def z185 : Cubes := (q107xInput.drop 4)
theorem z185Ok : Cover pMidSeven .post 508 z185 :=
  (q107xDone.slice (offset:=4) (m:=508) (by decide +kernel)).apply (z169Ok.routeTo (v:=(q107xLeft.drop 4)) (code:=0x052c052a0528051e051b051905170515050f050d050b05090507050104ff04fd04fb04f604f404f204ec04ea04e804e604e204e004de04dc04da04d804d604d404d204cc04ca04c804c604c404c204c004be04bc04ba04b804b504b304ac04a811c904a404a2049d049b0496049404920490048e048c04890487048404820480047e047c047a04780472047011c7046a046704630461045f045d0459045704550452044f044d04490446043e043b0420041d041b0418041504130410040c040a04070404040003fd03fb03f803f403f203ef03eb03e903e503e303e111c611c40a400a39127011c3126c0a3403d811bb11b90a310a2e0a2c03c303bf0a2403b70a220a20125c03af03ab03a403a303a203a1039f039e039c039a0398039603940390038e038d038b03890387038503830380037e037c037a037603740372036f036d036a03670365036403620360035e035c035a035903570355034f034c034b034903470345034403420340033e033d033b03390338033603340331032f032c032a0328032603230321031f031b0319031703140311030e030c030a0309030703050303030102ff02fa02f702f502f302f102ed02eb02e802e302e102df02dd02d902d702d502d302cc02ca02c802c602c102bf02bc02ba02b702b502b102af02ad02ab02a802a602a302a0029e029b029902970291028f028d028b02840283027d027b027802750272026f026d026b02630261025d025b02590257025502530251024f024d024b02480246024402420240023e023c023a02370236023502330231022f022d022b02290227022502230221021f021d021b02190217021502130211020f020d020b020902070206020402020a131256125511b312520a090a0401f10a0109ff01eb09fd124b01e901e5124901e201de11aa01d601d301d001ce01cc01ca01c801c601c401c201c001be01bc01ba01b801b601b401b201b001ae01ac01aa01a801a601a401a201a0019e019c019a019801930191018f018c018a0188018601840180017e017c017a01780176017401720170016e016c016a01680166016401620160015e015c015a01580156015401520150014e014c014a01480146014401420140013e013c013a01380136013401320130012e012c012a11a9124411a6123e123d012509ee0120011a11a00113010f119d010b0106010309ea12321197119600fc09df00f5119300f109dc00e900e409d900e000de118f00db09d400d500d000cc00c900c600bb00b600b400b200b000ad00ab00a900a700a500a300a1009f009d009b00990097009500930091008f008d008b00890087008500830081007c007a0bcb006600590053004a0048004600440042003f003c003900360033000f000d000b0009000700060005000400010000) (by decide +kernel) (by decide +kernel)) (z169Ok.routeTo (v:=(q107xRight.drop 4)) (code:=0x052d052b0529051f051c051a051805160510050e050c050a05080502050004fe04fc04f704f504f304ed04eb04e904e704e304e104df04dd04db04d904d704d504d304cd04cb04c904c704c504c304c104bf04bd04bb04b904b604b404ad04a911ca04a504a3049e049c0497049504930491048f048d048a0488048504830481047f047d047b04790473047111c8046b0468046404620460045e045a0458045604530450044e044a0447043f043c0421041e041c0419041604140411040d040b04080405040103fe03fc03f903f503f303f003ec03ea03e603e403e211cb11c50a410a531279126d11c20a3503d911bc11ba0a320a2f0a2d03c403c00a2503b803b50a21125d03b003ac03a50536050604d103a004d0039d039b03990397039504b7038f04b2038c038a03880386038404ab037f037d037b03770375037304a7036e04a00368049a048b03630361035f035d035b0486035803560350034d0cfa034a034803460cec03430341033f0ce0033c033a0cde0337033503320330032d032b03290327032403220320031c031a031803150469030f0466030b046503080306030403020300045c02f802f602f402f202ee02ec02e902e402e202e002de02da02d802d602d402cd02cb02c902c702c202c002bd02bb02b802b602b202b002ae02ac042202a702a402a1029f041f029a029802920290028e028c02850417027e040f0279027602730270026e026c03ff0262025e025c025a02580256025402520250024e024c03f10247024502430241023f023d023b023803e003df023402320230022e022c022a02280226022402220220021e021c021a02180216021402120210020e020c020a020803de020502030a1411b611b511b412530a0a0a0501f20a020a0001ec09fe124c01ea01e611ac01e301df01d901d701d401d101cf01cd01cb01c901c701c501c301c101bf01bd01bb01b901b701b501b301b101af01ad01ab01a901a701a501a301a1019f019d019b0199019401920190018d018b0189018701850181017f017d017b01790177017501730171016f016d016b01690167016501630161015f015d015b01590157015501530151014f014d014b01490147014501430141013f013d013b01390137013501330131012f012d012b1248124511a7123f11a3012609ef0121011b11a101140110119e010c01070104010211991198119c010800f80101119400f209dd00ea00e509da00e100df119000dc00da00d600d100cd00ca00c700bc00b700b500b300b100af00ac00aa00a800a600a400a200a0009e009c009a00980096009400920090008e008c008a0088008600840082007d007b006a0067005a0054004b00490047004500430040003d003a003700340010000e000c000a003100280027001800170008) (by decide +kernel) (by decide +kernel))
def z186 : Cubes := (q108xInput.drop 0)
theorem z186Ok : Cover pMidSeven .post 426 z186 :=
  (q108xDone.slice (offset:=0) (m:=426) (by decide +kernel)).apply (z169Ok.routeTo (v:=(q108xLeft.drop 0)) (code:=0x0b9b0b9a0b970b950b930b8e0b8d0b8b12a90b890b870b820b810b7f0b7c0b7a0b780b760b710b6f0b6709b409b10b630b600b5f0b5d0b5609a60b5409a2099f0b50099c099a0998099609930990098e098c098a098709850b4f0b4d0b490b480b46097c0b410b3d09780b3b0b39096d096b096909670965096409620960095e095b095909560954094e094c094a094809420940093e09380936092f092a0b330b310b2a0b250b2409250b2009230920091b0b1912a809110903090108ff08fd08f908f508f308e908e708e508e308e108df08dd08db08d508cd08cb08c908c708c408bc08ba121808b308b108af12a608a708a1089e0b0d0afd0af70af5088b0ae80ae30ae10adc087d087a086e086b0867086508630861085f085d085b0850084e084c084a0848084608440841083f083d083808360828081e081c081a08180816081408120810080c080a080112a307ff07fd07fb07f707f507f312a107ef07ea07e707e407de07dc07d907d507d207d00ac60ac007c60ab412a00aae07b207af07aa07a707a0079c079a0796079407900aa4078b078707840782077f077d077c077607720770076f076e076b076a07680766076407620760075e075c075a0758074807450742073f073d073b0739072d072b129d129b120f07230721071e071c071a0718070f070d070b07080706120e120c120a12081206120412021299120011fe070006fe06fc06f906f706f506f206ef06ee06ec11fc11fa11f806e706e506e306df06dd06db06d906d706d406d006cd06c506c206bf06bb06b806b506b20a940a8c0a8a0a7f069e0a7b0695069211f2068b06850682067a0a7906730671066d066b0667066506630660065e065c065a065406520650064e064c064a0648063e063c063a06320630062d062606240622061c061a0617061506130611060f060d060b06090607060005fe05fb05f805f611ef11ed11eb11e911e711e511e305f005ee05ec05ea05e805e605e405df05dd05db05d905d711e111df11dd11db11d905d105cf05cd05cb05c905c705c505c205bf05bc05ba05b411d705ae11d511d311d105a805a605a405a1059e059b0599059605930590058c058a058605840a730a670a6505781284127f0572056e0a57055b0554054d0a5105490a4f05450540053d053b05390537053405320530052e) (by decide +kernel) (by decide +kernel)) (z169Ok.routeTo (v:=(q108xRight.drop 0)) (code:=0x09cd09cc0b980b960b940b8f0b9109c709c609c40b880b8309c20b800b7d0b7b0b790b770b720b700b6809b509b20b640b6109af09ad0b5709a709a509a309a00b51099d099b0999099709940991098f098d098b09880986098309820b4a09800b52097d0b420b3e097909750b3a096e096c099509680966099209630961095f095c095a09890955094f094d094b094909430941093f098409370930092b0b340b320b2b0b26092709260b2109240921091c0b1a0915091209040902090008fe08fa08f608f408ea08e808e608e408e208e008de08dc08d608ce08cc08ca08c808c508bd08bb121908b408b208b012a708a808a2089f0b220afe0af80af6088c0ae90ae40ae20add087e087b086f086c08680866086408620860085e085c0851084f084d084b08490847084508420840083e083908370829081f081d081b08190817081508130811080d080b080212a4080007fe07fc07f807f607f412a207f007eb07e807e507df07dd07da07d607d308780ac70ac107c70ab507ba0aaf07b3086a07ab07a807a1079d079b0797079507910aa5078c0843082c07830780077e082707770773077108240823076c082207690767076507630761075f075d075b0759080e074607430740073e073c073a072e072c12a5129c121707240722071f071d071b07190710070e070c070907071216120d120b1209120712051203129a120111ff070106ff06fd06fa06f806f606f307ee07ed06ed11fd11fb11f906e806e606e406e006de06dc06da06d806d507d706ce06c606c306c006bc06b906b606b30a950fc20a8b06a1069f0a7c06960693068f068c06860683067b067606740672066e066c0668066606640661065f065d065b065506530651064f064d064b0649063f063d063b06330631062e062706250623061d061b06180616061406120610060e060c060a0608060105ff05fc05f905f711f011ee11ec11ea11e811e611e405f105ef05ed05eb05e905e705e505e005de05dc05da05d811e211e011de11dc11da05d205d005ce05cc05ca05c805c605c305c005bd05bb05b511d805af11d611d411d205a905a705a505a2059f059c059a059705940591058d058b05870585128f0a680a660579128512800573056f0a58055c0555054e0a52054a0a5005460541053e053c053a0538053505330531052f) (by decide +kernel) (by decide +kernel))
def z187 : Cubes := (q123xInput.drop 486)
theorem z187Ok : Cover pMidSeven .post 26 z187 :=
  (q123xDone.slice (offset:=486) (m:=26) (by decide +kernel)).apply (z169Ok.routeTo (v:=(q123xLeft.drop 486)) (code:=0x0041003e003b00350030002f002e002d002c002b002a00290026002500240023002200210020001f001e001d001c001b001a0016) (by decide +kernel) (by decide +kernel)) (z169Ok.routeTo (v:=(q123xRight.drop 486)) (code:=0x0bb90bb80bb6122011721170116e0baf116d116c121f0ba80bae0bad116a11690ba71166116511631162121e121d121c121b1164) (by decide +kernel) (by decide +kernel))
def z188 : Cubes := q124xInput
theorem z188Ok : Cover pMidSeven .post 512 z188 :=
  q124xDone.apply (z169Ok.routeTo (v:=q124xLeft) (code:=0x0e5d0e5c0e5b0e5a0e590e4a0e490e480e470e460e450e440e430e420e410e360e350e330e320e310e300e2f0e2e0e200e1f0e1d0e1c0e1b0e1a0e190e180e170e0c0e0b0e0a0e090e000dff0dfc0df6046f0df50df40df30df20df10df00de70de60de5046d0de30de20de10de00ddf0dd40dd30dd20dd10dd00dcf0dce0dcd0dcc0dcb0dca0dc90dc80dc70dc60dbb0dba0db90db80db70db60db50db40db30db20da70da60da50da40da30da20da10da00d9f0d9e0d9d0d9c0d9b0d9a0d990d8b0d8a0d890d880d870d860d850d840d810d800d7f04540d7d04510d7c0d7b0d7804450d770d7604440440043d0d6d04390d6c0d6b0d6304350d620d610d600d5f0d5e0d5d0d5304300d520d51042f042e0d500d4f042d042c0d490d480d470427042604250d460d45042404230412040904060403040203fa03f703f603ee03ed03e803e712780d401276127412710d390d3103da126803d703d603d503d4126403d3126303d203d103d0125f03cf03ce03cd125e03cc03cb03c903c803c70d2103c603c50d2003c203c103ba03b903b603b403b303ae03ad03aa03a903a803a60d1a0d190d180d140d130d0f0d0e0d0d03690d020d010d000cff0cfe0cfd0cfc0cfb0cf20cf10cf00cef0cee0ced0ce40ce30ce20ce10cdf0cd70cd60cd50cd40cd30ccc0ccb0cc60316031002fe0cc30cc20cb702f90cb60cb50cb40cb30cb20cb10cb00ca40ca30ca20ca10ca00c9f0c9e0c9d0c9c02f00c9b0c9a0c990c9802ef0c8d0c8c0c8b0c8a0c890c880c870c8602ea0c790c780c770c760c750c7402e602e50c6d0c6c0c6b0c6a02dc02db0c6502d002cf02ce02c302be02b40c6302a502a20c5e029d029c029602950294029302870c580c570c560286028202810280027f027c027a02770274027102670266026502640260025f024a024902390c55125a12590c510c4c0c4b020102000c490c48125401ff01fe0c430c420c41124f01fc01fb0c3a124e01f901f801f7124d01f601f50c3401f401f301f001ef01ee01ed01e701e401e101e001dd01dc01db01da01d801d501d20195018e01820c29012912430c260c220c2101280c200c1f123b01270c190124123a0123123901220c15011f011e011d011c0119011801170116011501120111010e010d010a0109010512340c0b123301000c0a12310c0700fe0c06122d00fd0c0200fb00fa00f900f700f600f400f300f00bfb00ef00ee00ed00ec00eb0bf700e800e700e600e300e20bf40bf3122b00dd00d900d800d70beb00d400d3122900d200cf00ce00cb00c80be90be800c500c400c300c200c100c000bf00be00bd00ae007800770076007500740073007200710070006f006e006d006c006b006500640063006200610060005f005e005d005c005b005800560055005200510050004f1221) (by decide +kernel) (by decide +kernel)) (z169Ok.routeTo (v:=q124xRight) (code:=0x0e6505210e6405200e630e580e570e550e540e530e510e4f04aa0e4e0e4c0e7a0e790e400e3e0e3c05030e3a0e380e730e2d04f80e2c0e2b0e2a0e290e250e240e6e0e150e6d0e130e690e05049904b0047504af0dfb0e620dfa0e610df90e560e520e500def0ded0e4d0e4b0deb0de90e3f0dde0ddd0e3d0e3b0ddc0ddb0dda0dd90e390e370dd80dd70dd60dd50e280dc50e270dc30e260dc20e220dbf0e210dbe0e140db10e110db00e100daf0dae0dad0dac0e0e0dab0e0d0daa0da90da80e030d980e020d960e010d950d940d92046c0d8f0d8d04740df8045b0df70d7e0dec044c0dea0de80d7a04430d740d720d710d700d6f0dc10d6a0dc00d690dbd0d680dbc0d670d5c04340d5b0d5a0d590d580d570d560d550d540d970d930d910d4e0d4d0d4c0d8e0d8c0d4b0d4a044104370d660d65040e043304320431042b042a042904280a4d0a4e0a4b0d3e0a430a3f0a380d420a490d300d2f12750d2c0a4512670d2a12720d3b0d270a4212610d260d250a3012600d240d3a0a3e03ca0a3d0d230a2b0a2a0d220a290a270a260a230d36126e0d2e0d2d0d2b12660d1c03a70393039203910d17038203790d120378036c0d090d080d070d060d050d04034e0d030d160cf90d150cf803810cf50d110d100ceb0ce90ce703700cdd0cdc0cdb0cda0d0a0cd10cc8031e0313030d0cc50cc40cc10cc00cbf0cbe0cbd0cbc0cbb0cba0cb90cf70caf0cf60cae0cf40cad0cf30cac0cab0caa0ca90ca80ca70ca60ca50cea0ce80c970c950ce60ce50c930c910c8f0c850c840c830c820c7f0c7e0c7d0c7c0ccf0c730cce0c720ccd0c6f0c690c680c670c66031202c502b90c6402aa0c610c600c5f02a90c5d0c5c0c5b0c5a0c960c940c920c900c8e028a02890c5902880c810c800c7b0c7a02e70c71026a0c7002690c6e026802d202d102c40a1f0a1c0a150a120a1e0c500c4f12570c4e0a0e0c4d0c470c460a1a0a190a0d0a1712510c3f0c3e0a0c0c390c3801fa0a070c370c360a060c520a110c330a030a100a0f124a0c310c450c440c3001fd0c3d0c3c0c2f0c350c320197019601830c2c124609f50c2a09fa09f90c24124209f409f80c1d0c1c0c1b09f2123c09f00c2d09f70c1711a209ec09f609eb0c1412380c130c120c2312410c1012370c0f12350c1609e90c0e09e60c0d0c0c09e509e80c09123009e40c0409e10c03119509e009e709de0c010c000bff0bfe0bfd0bfc00ff0c08122f09e20bfa0bf9122c0bf609db09d80bf509d709d60bf10bf00bef122a0bee0bed09d30bec0bf209d509d20bea122809d112270be70be612260be50be409d00be30be209ce0be10be012250bdf0bdb12240bda0bd11189118811871186118211810bcc1185117f11840bc911800bc8117c117b0bc30bc21223117a11790bc10bc0117711761222) (by decide +kernel) (by decide +kernel))
def z189 : Cubes := q125xInput
theorem z189Ok : Cover pMidSeven .post 512 z189 :=
  q125xDone.apply (z169Ok.routeTo (v:=q125xLeft) (code:=0x09c109c009bf09be09bd09bc09bb09ba09b809b709b609b309b009ac09ab09aa09a909a809a409a1099e0981097b097a0977097409730971096f096a11511150114f114e09280922091a091009090907114c114b114a11491148114711461145114211371136113511341133113211311130112f08a0089c089b089a0898089711230882087c08790877087608750874111a1119111811171116110911081107110611051104080f110110fb10fa10f910f810f710f610f510f410f310d910d810d707f210d510c810c710c410c310c207e610be10bd10bc10bb07db10b910b807d407d107ce121410b207cd07cc10b110ae07cb07ca10ad07c907c8121107ae07ad07ac07a910a2121007a607a507a410a007a3109f07a2079f079e07980789109e0781076d074707440741109c109b109a109910980738109210911090108f108e072f108d108c108b072a108510841083107d070a107c107b107a10791070106f0702106e106d106c106b106a1069106810671066105f105e105d105c105b104e104d104b104a104906f4104710461040103f103e103d103c103b103a10391038102910271026102510241023102210211020101f101e101d101c10091008100710061005100410031002100110000fff0ffe0ffd0ffc0ffb0ffa0ff90ff80ff60ff50ff406d606cf0fec0feb0fea0fe90fde0fdd0fdc0fdb0fda0fd90fd80fd706c106ba06b70fd20fd106b112960fd00fcd0fcc06af06ae129412930fc606ad06ac0fc50fc406ab06aa11f30fbf06a406a0069c069b129006990fba06970694069106900fb3068e068a0689068811f1068706800fb106790678067706750fab06400faa0fa90fa80fa70fa306340fa20fa10fa0062f0f9c06280f9b0f9a0f95061905fd0f920f910f900f8f05fa0f8e0f8d0f8c0f8b0f810f800f7f0f7e0f7d0f7c0f7b0f7a0f790f780f720f710f700f6f0f6e0f6d0f6c0f5e0f5d0f5c0f5b0f590f580f570f5605f40f550f540f4405f20f430f420f410f400f3f0f3e0f3d0f3c0f370f360f350f340f2c0f2b0f2a0f290f2805d40f260f250f240f170f160f150f140f130f120f110f100f0f0f0e0f030f020f010f000eff0efe0efd0efc0efb0efa0eef0eee0eed0eec0eeb0eea0ee90ee80ee70ee60ee50ee10ee005be0edf0ede05b60ed60ed50ed40ed30eca0ec90ec80ec70ec60ec50ec405ad05ac0eb70eb60eb505aa0eb30eb20eb10eb00eae0ead05a305a00eaa0ea905890588128c0ea7128a0ea205830ea00e9c058112870e9b057f11ce057705760e9205700e8e056d056c056a056905680567127c0e8c05660564056305620561127a0560055f055905580e87055705560548054705430542051d0e850e840e810e800e7f0e7e0e7d0e7c0e770e760e750e710e6a0e680e670e6604ae0e600e5f0e5e) (by decide +kernel) (by decide +kernel)) (z169Ok.routeTo (v:=q125xRight) (code:=0x0b850b840b7e0b730b750b740b6d0b6c0b6b0b6e0b690b660b650b5b0b5a0b590b580b5e0b530b5c0b550b4b0b400b3f0b4e11570b4c0b380b470b360958093c0957093b0b270b230b1b0b160b120b1008fc08da08fb08d908f808d808f708d708c608d408b808d3114108d2113f08d108d0113a08a50b0e0b010b000afc0afb0afa0b020adb0aff08990af911220af4083c083b083a08350834085a1115085911120858082b08210820080908080807080611000804080310ff10fd080510fe10fc07fa10db10d310d110cf10cd10da07ec10d210d010ce10cc07e310c010bf07e10ad90acf0ace0ad710b50acb0aca0ad610b00ac50ac412130ac30ac20aa90ad00aa712150acd0acc129f10b410b30ac910a10ac8129e121210af0abd0aa3078607850788075707560755075407520750074e074c074a0737073610971096073507341095073307320731077b077a109d0729071707160715071407120753075107050704074f074d10781076074b07491074107210941093073010651060105a10581056105410860713071106fb0703107710751073107106f110451044104210641036103510631062103410331032106110311030102f102e105910571055105310521051101b101a101910181015101410131012100f100e100d100c06f01043104106e206ea102b0ff1102a0ff010110fe710100fe6100b0fe5100a0fe406d106c90fe30fe10fd406bd0a9e0a9d0a990a980fcf12950a970aa20aa10fca0fc90a920a9111f50a8f0a8e0aa00a9f0a7e06b012980a9c129212910fb80fb60fc80fc70a900fb411f40fc3068d0a8d128e0a870a860a800a7a0a7d0fbc0647064606450644064306420670066f0fa6063906380637066a06690f9f062c0f9806200659065806060657060506560604060306020f930faf0fae0f8a0f890fad0fac0f870f8506410f830fa50fa406360f770f7506350f730f9e0f6b0f6a0f69062a0f680f670f6606290f610f60061f061e0f530f520f510f500f4d0f4c0f4b0f4a05e305e20f390f3805f50f880f860f840f8205d60f320f300f2e0f760f230f220f210f200f740f1f0f1e0f1d0f1c0f650f0d0f640f0c0f630f090f620f080f5f0f050f4f0ef90f4e0ef80f490ef70f480ef60f460ef105e10f310f2f05c40ee40f2d05d30f190edb0f180eda0f0a0ed10f070ed00f060f040ecf05b10ece0ef50ec10ef40ec00ef30ebe0ef20ebd0ef00eb905b70ed90eba0eb805920eab0a770a760a720a710ea60a700a7812890a6d0a6c0e9a0a6a0a59128d0a750ea30a6e0e910e9005820e9e1288056b0e9d0a6b127e058012860e9905650a69127b0e8a0a62055e0a610e880a560e9512810e89055d052705250524051405130e830e8205120511053f0e7b050504fa04f004e504cf04ce0526052304b10522) (by decide +kernel) (by decide +kernel))
def z190 : Cubes := (q126xInput.drop 0)
theorem z190Ok : Cover pMidSeven .post 6 z190 :=
  (q126xDone.slice (offset:=0) (m:=6) (by decide +kernel)).apply (z169Ok.routeTo (v:=(q126xLeft.drop 0)) (code:=0x09cb09ca09c909c809c509c3) (by decide +kernel) (by decide +kernel)) (z169Ok.routeTo (v:=(q126xRight.drop 0)) (code:=0x0b990b920b900b8c0b8a0b86) (by decide +kernel) (by decide +kernel))
def z191 : Cubes := (q138xInput.drop 271)
theorem z191Ok : Cover pMidSeven .post 241 z191 :=
  (q138xDone.slice (offset:=271) (m:=241) (by decide +kernel)).apply (z169Ok.routeTo (v:=(q138xLeft.drop 271)) (code:=0x078a077807741089108707271080107f1050104f104c104806eb06e906e106d306d20ff206cc06cb06ca0fe806c806c706c406be0fd506b411f711f606a906a80fc006a606a50fbd06a2069d069a0fb90fb706980fb506840681067f067e067d067c0f9d0f970f960f5a0f470f450f3a05d50ee205c105b905b80edc05b305b20ed205b005ab0ebb059d0eac05980595058f058e11cf0ea4128b057e0e98057d0e96057b057a128312820575057411cc05710e8f0e8d055a0553055205510550054f054c054b05440e780e720e6f0e6b0e340e230e1e0e160e120e0f0e070e060e040dfd0476046e0d900d82044b04480442043a04380436041a0d430d410d3d0d3c0d38126f0d3703dd03dc0d32126a11c103db11bf126911bd0d290d28126503be03bd03bc03bb125b03b203b10d1b0d0c035303510cd90cd80cd20cd00cca0cc90cc702fc02fb02b30c540c53125811b711b111af11ad0c3b125001e811ab0c2e12470c2b0c2811a50c2512400c1a0c18119f1236119a122e11910bf800b900b80bde0bdd0bdc0bd90bd7118e0bd30bd0118b118a0bce11830bca00680bc6117d0bc40bbf00570bbc0bbb004e004c0bb511730bb3116f0bb10bb0116b11670baa0ba91160115e115c0ba50ba30ba2121a11590ba00b9e00190014001300110002) (by decide +kernel) (by decide +kernel)) (z169Ok.routeTo (v:=(q138xRight.drop 271)) (code:=0x0aa807790775108a108807280726072510821081107e0720103710280ff70ff3102d102c0fee0fed101710160fe00fdf0fef0fd60fe20fd30a9b0a9a0fc10a890a8806a70a850a840a8112970fbb0fce0a960fcb0a930fb20fbe0fb006a30a830a82062b062106620f9905f30f940f3b0f330ee30f270edd0f1b0f1a0ed80ed70f0b0ecb0ebf0ebc0ecd0ecc0ec30ec20eb40eaf11d00ea50a6f0a640a630a600a5f0a5c0a5b0ea80a740e940e9311cd0ea10e9f127d0e970e860a55057c0a5e0a5d0a540a5a0e8b050404f904f10e6c0e7404a60e7004a104ef04ee0e08049f04e40dfe04770dee04980d830d790de40d730d6e0dc40d640d7512770a4a0a470a460a3c0d440a4c0d340d33126b0a370a360d3f11c00a4811be0a3312730a440d1f0a280a3b0a3a0d350d1e0d1d126203710354035203330d0b032e036b03250366031d02fd0cb80c620a1b0a180a1d11b811b211b011ae0a0b0a160c4a0c400a0809fb09fc11a80c2711a409f309f109ed0c110c1e119b09e311920c0500ba09cf0080007f007e00790bd80bd50bd40bd6118d118c0bcf0bd20bcd00690bc7117e0bc511780bbe0bbd11750bba004d0bb711740bb411710bb200380bac11680bab00321161115f115d0ba60ba4115b0ba1115a11580b9f0b9d00150b9c00120003) (by decide +kernel) (by decide +kernel))
def z192 : Cubes := (q139xInput.drop 0)
theorem z192Ok : Cover pMidSeven .post 158 z192 :=
  (q139xDone.slice (offset:=0) (m:=158) (by decide +kernel)).apply (z169Ok.routeTo (v:=(q139xLeft.drop 0)) (code:=0x09b909ae097f097e097609720970095209501156115511541153093d0934093309320931092d092c0929091f091e091d091909180917091609140913090f090e090d090c090b090a09080906090508f108ef08ed08eb114408c208c008be114308b608b5113d113b113808ad08ac112c08aa08a91129112608a408a31124089d089608950894112108930af008910890111f088f088e088a088908880887088608850884088308810880087f0873087208710870086d0869111e08540852111d111c111b082f082d11131110110e082a110c110a1103110210f110ef10ed10eb10e910e710e510e310df07f907f110ca10c910c610c507e907e207e007d810b707cf10ac07c507c410aa07c307c210a810a607c107c010a407be07bd07bc07bb07b907b807b707b607b507b407b107b0079907930792078f078e078d) (by decide +kernel) (by decide +kernel)) (z169Ok.routeTo (v:=(q139xRight.drop 0)) (code:=0x0b6a0b620b440b430b3c0b370b45095309510947094609450944095d09351152093a0939092e114d0b2e0b350b1e0b1d0b300b2f0b180b170b2d0b2c0b150b140b130b290b280b110b0f0b1f0b1c08f208f008ee08ec08cf08c308c108bf08b908b71140113e113c113908ae112e112d08ab112b112a112708a6112811250b050b0c0af30af20af10b0b0b0a08920aee0aed0b090b080aeb0aea0b070b060ae60ae50b040b030ae00adf0ade11200aef088d0aec0ae70ada0856085508530833083208310830082e11141111110f0857110d110b0826082510f210f010ee10ec10ea10e810e610e410e010dc10d410e210e110de10dd10d610c110cb10ba0ad810b60ad510ab0abf0abe10a90abc0abb0ad410a50aba0ab907bf0ab80ab70ad30ab30ab20ab10ab00ad20ad10aab0aaa10a710a30ab60aa60aad0aac) (by decide +kernel) (by decide +kernel))
def z193 : Cubes := z170.append 11 z171
theorem z193Ok : Cover pMidSeven .post 267 z193 :=
  z170Ok.append z171Ok
def z194 : Cubes := z172.append 256 z173
theorem z194Ok : Cover pMidSeven .post 512 z194 :=
  z172Ok.append z173Ok
def z195 : Cubes := z174.append 256 z175
theorem z195Ok : Cover pMidSeven .post 512 z195 :=
  z174Ok.append z175Ok
def z196 : Cubes := z176.append 256 z177
theorem z196Ok : Cover pMidSeven .post 512 z196 :=
  z176Ok.append z177Ok
def z197 : Cubes := z178.append 256 z179
theorem z197Ok : Cover pMidSeven .post 512 z197 :=
  z178Ok.append z179Ok
def z198 : Cubes := z180.append 256 z181
theorem z198Ok : Cover pMidSeven .post 306 z198 :=
  z180Ok.append z181Ok
def z199 : Cubes := z182.append 82 z183
theorem z199Ok : Cover pMidSeven .post 338 z199 :=
  z182Ok.append z183Ok
def z200 : Cubes := z184.append 72 z185
theorem z200Ok : Cover pMidSeven .post 580 z200 :=
  z184Ok.append z185Ok
def z201 : Cubes := z186.append 426 z187
theorem z201Ok : Cover pMidSeven .post 452 z201 :=
  z186Ok.append z187Ok
def z202 : Cubes := z188.append 512 z189
theorem z202Ok : Cover pMidSeven .post 1024 z202 :=
  z188Ok.append z189Ok
def z203 : Cubes := z190.append 6 z191
theorem z203Ok : Cover pMidSeven .post 247 z203 :=
  z190Ok.append z191Ok
def z204 : Cubes := z193.append 267 z194
theorem z204Ok : Cover pMidSeven .post 779 z204 :=
  z193Ok.append z194Ok
def z205 : Cubes := z195.append 512 z196
theorem z205Ok : Cover pMidSeven .post 1024 z205 :=
  z195Ok.append z196Ok
def z206 : Cubes := z197.append 512 z198
theorem z206Ok : Cover pMidSeven .post 818 z206 :=
  z197Ok.append z198Ok
def z207 : Cubes := z199.append 338 z200
theorem z207Ok : Cover pMidSeven .post 918 z207 :=
  z199Ok.append z200Ok
def z208 : Cubes := z201.append 452 z202
theorem z208Ok : Cover pMidSeven .post 1476 z208 :=
  z201Ok.append z202Ok
def z209 : Cubes := z203.append 247 z192
theorem z209Ok : Cover pMidSeven .post 405 z209 :=
  z203Ok.append z192Ok
def z210 : Cubes := z204.append 779 z205
theorem z210Ok : Cover pMidSeven .post 1803 z210 :=
  z204Ok.append z205Ok
def z211 : Cubes := z206.append 818 z207
theorem z211Ok : Cover pMidSeven .post 1736 z211 :=
  z206Ok.append z207Ok
def z212 : Cubes := z208.append 1476 z209
theorem z212Ok : Cover pMidSeven .post 1881 z212 :=
  z208Ok.append z209Ok
def z213 : Cubes := z210.append 1803 z211
theorem z213Ok : Cover pMidSeven .post 3539 z213 :=
  z210Ok.append z211Ok
def z214 : Cubes := z213.append 3539 z212
theorem z214Ok : Cover pMidSeven .post 5420 z214 :=
  z213Ok.append z212Ok
def z215 : Cubes := (q41xInput.drop 50)
theorem z215Ok : Cover pMidSeven .post 206 z215 :=
  (q41xDone.slice (a:=50) (m:=206) (by decide +kernel)).cover
def z216 : Cubes := q42xInput
theorem z216Ok : Cover pMidSeven .post 256 z216 :=
  q42xDone.cover
def z217 : Cubes := q43xInput
theorem z217Ok : Cover pMidSeven .post 256 z217 :=
  q43xDone.cover
def z218 : Cubes := q44xInput
theorem z218Ok : Cover pMidSeven .post 256 z218 :=
  q44xDone.cover
def z219 : Cubes := q45xInput
theorem z219Ok : Cover pMidSeven .post 256 z219 :=
  q45xDone.cover
def z220 : Cubes := q46xInput
theorem z220Ok : Cover pMidSeven .post 256 z220 :=
  q46xDone.cover
def z221 : Cubes := q47xInput
theorem z221Ok : Cover pMidSeven .post 256 z221 :=
  q47xDone.cover
def z222 : Cubes := q48xInput
theorem z222Ok : Cover pMidSeven .post 256 z222 :=
  q48xDone.cover
def z223 : Cubes := q49xInput
theorem z223Ok : Cover pMidSeven .post 256 z223 :=
  q49xDone.cover
def z224 : Cubes := (q50xInput.drop 0)
theorem z224Ok : Cover pMidSeven .post 87 z224 :=
  (q50xDone.slice (a:=0) (m:=87) (by decide +kernel)).cover
def z225 : Cubes := (q77xInput.drop 72)
theorem z225Ok : Cover pMidSeven .post 184 z225 :=
  (q77xDone.slice (a:=72) (m:=184) (by decide +kernel)).cover
def z226 : Cubes := (q78xInput.drop 0)
theorem z226Ok : Cover pMidSeven .post 209 z226 :=
  (q78xDone.slice (a:=0) (m:=209) (by decide +kernel)).cover
def z227 : Cubes := (q108xInput.drop 426)
theorem z227Ok : Cover pMidSeven .post 86 z227 :=
  (q108xDone.slice (offset:=426) (m:=86) (by decide +kernel)).apply (z214Ok.routeTo (v:=(q108xLeft.drop 426)) (code:=0x012d0a460a450a420fbe0a410a3f012a0128012613ce01240111010f010d0109010800ff00fd00fc00fa00f800f600f400f200f000ec00e500da0c0100d400d20bff00cf00cd00c900c400c000bd00ba00b800b600b40bf600ad00ab00a800a600a400a20bf3009f00770071006c00690065006400630060005f005e005c005900560054004c00490bdf002e0bde0026002400220020001e001c001900140011000a00080005000300010000) (by decide +kernel) (by decide +kernel)) (z214Ok.routeTo (v:=(q108xRight.drop 426)) (code:=0x012e0fc90fc201420fbf0fbb0a40012b01290127012513cd01120110010e010a0123010000fe010c00fb00f900f700f500f300f100ed00e600db0c0200d500d30c0000d000ce00ca00c500c100be00bb00b900b700b50bf70bf500ac00a900a700a500a30bf400a000780072006d006a00ae00a1009800610be60be5005d005a00570055004d004a00670066002b0bdd002500230021001f001d004400150012000b00090bd700040002001b) (by decide +kernel) (by decide +kernel))
def z228 : Cubes := q109xInput
theorem z228Ok : Cover pMidSeven .post 512 z228 :=
  q109xDone.apply (z214Ok.routeTo (v:=q109xLeft) (code:=0x137f0b230b200b1f092c0920091e0917091509130911090f0904090208ff08fd08ef08ed08e808e008da08d408d108cb0b1a0f2a0b110b0a15130f22137108b908b608b308b008a808a0089e089c089a0898089608940891088f08890887087c087a08780872086908670864086208590856084a084808450843083a083608310aff0afe135b0af9082d0af70af30af114de14d914d60ae9082008140ef5080c080a08080804080207fe07fb07f907f707f507f307f107ef07e407d707d507d307cd07c107bf07bc07ba07ae07aa07a80ed2079c079a07960ecd078e07850782077e077b077907740772076c0ae80ade0adc0ad80acf13110eb80eb6074e148f074407410740073e073d073b0737073507330731072f072d072c072a0728072607240722071a07180716070d070b0703070106f806f606f206f006d706d506d306d006ce06cc06c806be06bc06b906b706b306b106a406a1069c06970690068b068706850680067c0676066a06670663065d14700aca0ac40ac00e53126f0e510ab9063b062d062b06230621061b06190610060a0608060105fd05fb05f905f705f405f005ec05ea05d805d505d205d005ce05cb05bb05b805b405af05ad059e059c0597058a05870581057c0579056805660563055e0554054f054d14430aa90de80aa30aa10de40a9f0dde05420535052c0528052605230521051a0518050d050b0505050304ff04fd04f804f504f10dd904da04d604d404ce04cb04c404c204bd0db70dae0dad04b304ad0d8904a504a2049c04970478047504730470046e04690466046004560452044d044b04470a9a0a9914050d5d0d5c043f0d5504370a8604320a830429041f041c041a04180411040e0409040703fe03fc03f803f403f003ec03e703de03da03d503d303cd03c803c603c103bd03b803b703b603b103ac03a503a303a0039f039c03960395038b03850382037c0379034603440333032e032c03280321031f031a03180313030c030a030803060304030202f80c8b02e902e502e002dc02d502d302cf02cd02c702c502bf02bd02bb02b502b302b202af02ae02a502a4029f029d029602940290028e028b028a02830280027f027b02790271026e026c026a02680c480264024a02440242023e023b02390237023502330231022e022902270223021b0210020d020b020802060202020001fe01fc01f701f401f201f00a720a6c0a6b0a620a6001ea01e801e301dd0a5f01d601d101cf01cc01ca01c701c601c001be01bc01ba01b801b701ad01ab01a901a601a401a1019f019d019c019901970195019301920191018d018b01880186018401820180017f017d017b017901780176017401720170016e0a5b0a5a0a5401680166015d01570155014b0a4e0a4c0a480fc70a47014701450143013b013901340132) (by decide +kernel) (by decide +kernel)) (z214Ok.routeTo (v:=q109xRight) (code:=0x093a137e0b21137b092d0921091f09660916091409120910090509030957095608f008ee08e908e1094908d508d208cc151713740b120b0b08c008be08bd08ba08b708b408b108a908a1089f089d089b08990897089508920890088a0888087d087b08790873086a086808650863085a0857084b084908460844083b083708320b0e151008b8135908b5135614e314df08ad14da0824135408210815080f080d080b08090805080307ff07fc07fa07f807f607f407f207f007e507d807d607d407ce07c207c007bd07bb07af07ab07a907a0079d079b07970793078f07860783077f077c077a07750773076d0aeb131b14a4149d0ad00eba07570754074f074b074507ee07e3073f07db073c07380736073407320730072e07d2072b0729072707250723071b07190717070e070c0704070206f906f706f306f106d806d606d406d106cf06cd07ad06bf06bd06ba06b8079e06b206a506a2069d0784077d068c068806860681067d076f066b06680664065e1471128e127f127e065606540653126a063c062e062c06240622061c061a0611060b0609060205fe05fc05fa05f805f505f105ed05eb05d905d605d305d105cf05cc05bc05b905b505b005ae059f059d0598058b05880582057d057a056905670564055f05550550054e1278126b064a11c90e4e054b11b2054405430536052d0529052705240522051b0519050e050c05060504050004fe04f904f604f204e904db04d704d504cf04cc04c504c304be04ba05a805a704b404ae04a704a60583049d04980479047604740471046f046a0467046104570453044e044c044810f20aa0140610eb04450532043c04380a8704330a84042a0420041d041b04190412040f04e3040803ff03fd03f904d904c803ed03e803df03db03d603d403ce03c903c703c203be03b90d110d1003b203ad03a603a40cf00cef039d03970ce70cb103860383037d0477034703450334032f032d032903220320031b03190446030d030b030903070305030302f902f502ea02e602e102dd02d602d402d002ce02c802c602c002be02bc02b602b40c790c720c7102a60c6b02a0029e029702950291028f0c540c5302840c4e0c4d027c027a0272026f026d026b026902670c39024b02450243023f023c023a0238023602340232022f022a02280224021c0211020e020c020902070203020101ff01fd01f801f501f301f1103c102a101302e30a6101eb01e901e401de01da01d701d201d001cd01cb01c80c6001c101bf01bd01bb0c450c4401ae01ac01aa01a701a501a201a0019e0230022b01980196019402220221018e018c0189018701850183018101fa017e017c017a01f60177017501730171016f0a690ff10fe401690167015e01580156014c0fd30fd00a490c100fc6014801460144013c013a01350133) (by decide +kernel) (by decide +kernel))
def z229 : Cubes := (q110xInput.drop 0)
theorem z229Ok : Cover pMidSeven .post 99 z229 :=
  (q110xDone.slice (offset:=0) (m:=99) (by decide +kernel)).apply (z214Ok.routeTo (v:=(q110xLeft.drop 0)) (code:=0x0bd50bd30f7c0bcf0bce0bcc0bc90bc70a340bc40a320bc10bbf0bbd0f780bb80f770bae0f750ba10b9e0f730b9c0f710f6f0b900b8e0b8c0f6a0b840b820f690b7a1391138f0b7709fa09f609f409f209f009ee09ec09ea09e809e609e409e209e009de0b600b5f0b5c09d509c809c609c409c209c009ba09b809ae09a709a509a1099f0b590b570b4d0b4709980b430b420f5e0f5c09890988098409820980097e096b09690967095e095c095a09580951094f094b0b400b3f0b3a13810b2d0b2c0b2b0941) (by decide +kernel) (by decide +kernel)) (z214Ok.routeTo (v:=(q110xRight.drop 0)) (code:=0x0bd60a3c0a380bd00a370bcd0bca0bc80a350f7b0a330bc20f7a0bbe0a2d0a2a139b0baf0a200ba20b9f0a1a0b9d13970a1713950b8f0b8d13930b850b830a00139209fd1390138e09fb09f709f509f309f109ef09ed09eb09e909e709e509e309e109df0b61138b09d709d609c909c709c509c309c109bb09b909af09a809a609a209a00b5d0b580b4e0b4809990b44099609911382098a09bf098509830981097f096c096a0968095f095d095b095909520950094c0b4509480b3b09460b2e094409430942) (by decide +kernel) (by decide +kernel))
def z230 : Cubes := (q126xInput.drop 6)
theorem z230Ok : Cover pMidSeven .post 506 z230 :=
  (q126xDone.slice (offset:=6) (m:=506) (by decide +kernel)).apply (z214Ok.routeTo (v:=(q126xLeft.drop 6)) (code:=0x086114ff14fe14fd14fc0855085014f314f214f10f0514f0084214ef14ee14ed083908350834083014ec082e082c14ea14e914e8082b14e514e4082a0efd14e0082914dc14db0efb1355082714d814d70ef8081c0818081708160813081208110810080e14d008060ef407fd07e907e807e707e60ef30ef20ef107dc14cf14ce14cd0eed0eec07cc07cb07ca14cc14cb14ca14c914c814c114c007b914ba14b914b814b70ed507a40ece14b414b314b214b107990795078c14b014ae14ad07810771076b14a614a5149f149e0768149914980ebe07670ebd1495149413160766076507641315075e130e130d075b075a075607550eb7149307530752075114921491074d074c0eb41490074a0eb2074807470746074307420739071d071c070f0eaf0705148b0eaa0ea906fa06ef06ee06ea148714860e8e06cb1485148414830e7d148206b6148006a0069b0696068f147e147b147a14771476068a0684067f067b067514741472066606620e5a127d0e570e561467146306520e5014610650064f145f145e145d064e064d064c12690649064806470645063f063e063d063a0630062f0625061d06120603060005ef05ee145a0e3105d705c7145914571456059614531452144f144e144c05860580057214471446144514440562055d05530deb11ca143814370de61435143411ba0de214320547142f142e142d05460545142b0ddf0ddd0540053c142a053905310530052f052e052b052a0507050104e4142604c904bf142514231422141f141e141c141804af04a8141614141412049b14110465045f045a0451044a044910f114091408140714041403140213ff13fe044210dc10db13fb13fa0d54043b043a10cf04390d520436043504340d5104310430042f13f813f7042613f60422041603fa03e903bf13f113f013ee13ec038703840368034b033f033703360335032b0327031e031703160312031110440c9713e40c9513e002fc02fa02f713df02f113dd02ed02540253024c0240023d022602250215021402130212020a0205020401f90c320c3013d51004100301ed13d3016d016b016a13cf0160015f01590153011d011c011b011a0118010b010700df00de00dd00dc00d700d600cc00cb00c700c600c300c200bf00bc00aa009e009d009c009b009a009900970096009500940093009200910090008f008e008d008c008b008a008900880087008600850084008300820081007f007e007d007c007b007a0079007500740073006f006e00680062005b00580053005200510050004f004e004b00480047004600450043004200410040003f003e003d003c003b003a0039003800370036003500340033003200310030002f002d002c002a002900280027001800160013000f000e000d000c00070006) (by decide +kernel) (by decide +kernel)) (z214Ok.routeTo (v:=(q126xRight.drop 6)) (code:=0x08660f100f0f0f0e0f0d0858085214fb14fa14f914f814f7085114f614f514f40847083f083e08380afd0f0114eb0efe0af60af514e714e60af414e214e10af214dd0efc0af00aef0afc08280aee0aed0afb081d081914d514d414d314d20ef614d10ef90aea08070801080007ed07ec07eb07ea07e207e107e007df0ef00eef0eee07da07d907d107d007cf0ee60ee50ee40ee30ee214c40ee107be14c714c614c514c314c207b214bf14be14bd14bc14bb07ac07a5079114b614b514af07980776076e14aa0add14a30ada149c0ec00ad70ad6149714960ad40ad30ae70ebc13170ad20ad1075f0ae40ae3131313120ec114a914a814a7076914a214a114a00ad90ebf149b149a0ad5148e0eb30749148d13070eb50750073a072107200715070a07090eac06fe06fd06fc06f506f406eb148c0eab06fb06d20e920e91148a1489148806bb148106a3069f06a90692147f147d147c14791478069e06980689067e067714751473066906700acc0abf0abb0aba14681465146f146e146d146c146b146a0ac20ac1065c14690e580abe064b12680ab806461462065114600e4f06340633062a0620061506380637063606350e470605060405f2145c145b145805991455145414511450144d05890592057314491448144b144a0565056e05590ab70ab30de7143a1439144214410aae1440143f143e143d0aa70aa6143c143b0aa50aa40aa20541054a1433054905480de1143114300de0142c050a0502051c142704d104c714291428142414211420141d141904b004a9141a14151413049e1417046804620480045b0450044f0a9c0d60140b140a14100a9b140f140e140d04430a970d59140c0a920a9113fd13fc0a8b0d610a900d5310ce0a890a880a8f0a8e0a850d5013f9044414000423042703fb040a03c013f513f213ef13ed0399038c036a034d034c033e033d033c0330032a0323031d031c035803570a8213e6104513e813e702fd0a750a730c8d02f313e102ee0287025d0252027002410c470c460219021802170216020f02490248022d13db13dc13d60a6d0c2d0a6413d70c1e0a520a5013d10fe80fe70a4f01540fbc0c0a0fba0c09011901150a3d00e700e200e00c050c040c030bfe0bfd0bfc0bfb00c80bfa0bf90bf800b10bf20bf113cc13cb13ca0bf00bef0fb70fb60fb50fb413c90fb313c813c713c60fb20fb113c513c413c30fb013c213c10bee13c013bf13be13bd0bed0fa913bc00800bec0f9e13bb13ba13b913b813b70f9713b60be80be70f9613b50f950be413b413b30f940be313b213b113b00be213af0f930be113ae13ab13ad13ac13a80f8c13aa13a913a613a413a313a70f8b13a20f7f13a50f810f8013a0139f0f7e13a1139e0be0001a0bdc0bdb0bda00170bd9139d0bd80010) (by decide +kernel) (by decide +kernel))
def z231 : Cubes := (q127xInput.drop 0)
theorem z231Ok : Cover pMidSeven .post 236 z231 :=
  (q127xDone.slice (offset:=0) (m:=236) (by decide +kernel)).apply (z214Ok.routeTo (v:=(q127xLeft.drop 0)) (code:=0x0a3b0a360a30139c0a2f0a2e0bbb0a2b0a270a26139a0a2513990a240a230a220a210ba70a1f0a1e0f7413980ba40a1d0ba30a1c0a1b0a180a1513960a140a130a120a100a0f0a0e0a0d0a0c0a090f6b0a070a060a050a040a030a020a010b7d09ff09fe09fc152b0b7609f909f8138d0b6a09dc09db0b640f6809d9138c0f66138a0f6509d809d409d30f6409d209d009cf09cd152a09ca09b709b609b509ad09ac09ab09aa09a4099e0f62099a13891388138509970995099409930f5f099213840990098f098d098c0f5d098b0986097309720971096f096e096d0f5b0f5a0f590f5809530f560f55094e0f540f530f520f51094a09470f50094515291528093e093d0f4b0f4a093b138009390f4809381527137d137c0933152609310930092f0f441379092e092b092309220f430f420f410907090608fe08fc08fb08fa08f908f608f50f3a0f39152415230f380f370f360f35152215211520151f08e708e60f340f310f30151d151c08df08d91519151808d008ca08c908c508c4151515140f2413720f2308bf1511150f150e0f21150d08bb150a15091507136f08b208af08ae08ac08ab08aa0f1f08a708a608820f1b0f1a087f087e15041503150215010f1908710870086f086e0f160f150f140f130f121500) (by decide +kernel) (by decide +kernel)) (z214Ok.routeTo (v:=(q127xRight.drop 0)) (code:=0x0bd40bcb0bc60bc50a310bc30bc00bbc0bba0bb70bb60a280bb40bb50bab0baa0ba90ba80f760bb30bb20bb10bb00bad0bac0ba60ba50ba00b9b0b9a0b990a160f700b980b970a110b960b950b940b910f6c0b8a0f6d0b890b810b800b7f0b7e0b880b870b790b780b860b750b7c0b7b0b740b690b680b670b730b630b620b710b700b6f0b6e0b6d0b6c0b6b0b6509d10f630f670b5e09ce09be09bd09bc09b409b309b209b109b00b560b5b0b4c0b4b0b4a0b5a0b46099c0b540b530b520b500b4f13830b41138713860b490f600987097c097b097a09770976097d097909780975097409650964096309550962096109540f57094d0b3e0b3d0f4c0b300b2f093f0b290b280b270b260b250b390b380f490b240b360b350f4e0b3209321525137a0b1e0b1d09370f45092a092909280927092609250924091c0901091b091a090009190918090e090d0f400f3f090c090b090a09090f3e0f3d0f3c0f3b08ec08eb08ea08e30f330f32151e08e208dc151b151a08db08d30b1c0f2515160b090b080b050b040b0315120b020b190b180b170b010f2b0b160b150b140b13150615050f2008bc150c150b0b0015081370089308a508a408a308a20f1e0f1d0f1c088108800877087608750874086d086c0f180f17086b0f11) (by decide +kernel) (by decide +kernel))
def z232 : Cubes := (q139xInput.drop 158)
theorem z232Ok : Cover pMidSeven .post 354 z232 :=
  (q139xDone.slice (offset:=158) (m:=354) (by decide +kernel)).apply (z214Ok.routeTo (v:=(q139xLeft.drop 158)) (code:=0x105910580cd40cd10cd00ccf0cce0ccd0ccb104d104b10490cc70cc30cc1104810470cbc0cbb0cba038e10460cb60cb40cb2038a038803810380037f037e0caf0cae037703750373037203710370036f036e0cab0caa0ca903690ca803660ca70ca60ca50ca40364036203610360035e035d035c035b035a03590356035503540353035203510c9c0c9b03490c9a0348034303420340033a03380332033103260325032403140310030f030e10430c9910420c9810400c961038103710350c940301102e102c102b03000c92102710260c9002ff02fe0c8f0c8e02fb02f60c8c10230c8a02f40c891021102013de02f2101e101d101c02f002ef02ec02eb02e802e702e402e202df02de02d70c8302d202d10c7f0c7e02c902c302c102b70c7d0c7c02b10c750c7302ac0c6f0c6e02a902a70c6a02a20c680298029210180c670c660c650c610c5f0c5d0c5b0c59028c0c580c5702890c520c5102860285027d027702750c4c0c4b0c4a0c490c420c400c3e0c3c02650c3b0c3a025f0c380c37025c025b025a0259025702550251024f024d024702460220021f021e021d021a01fb101513da10111010100c0c2e1009100710060c2c1002100101ef0c2b0fff01ee01ec0ffe0ffd0c2a13d40c290ffa0ff90c2701e701e601e501e101e001df01dc01db01d901d801d501d401d301c901c201b601b501b101af01a8019b019a018f018a0ff213d20c200fed0c1f0fe60fe50fe3016c0c1d0fe20fe10c1c13d00fdf0fdc0fdb0fda0fd90c1a0164016301620161015b015a0152015101500c16014f014e014d0c150c130c120fcf0fce0fcd0fcc01410140013f0c0e0fc401380137013601310130012f0fc1012c0c0c01220c0b0c0801170116011401130c070c0601030102010100ea00e900e400e300d900d100b000af0fae0fac0faa0fa70fa50fa30fa10f9f0f9c0f9a0f9800760070006b0f910f8f0f8d0f890f870f850f820f7d) (by decide +kernel) (by decide +kernel)) (z214Ok.routeTo (v:=(q139xRight.drop 158)) (code:=0x107d107c0cf71053105210511050104f0ccc104e104c104a0cc80cc40cc2106b106a0cec0ceb039b039a10680ce80cb50cb30cb00389039303920ce40ce30ce20ce10378037603740cad0cac038f0cd90cd80cd70cd60cd50cd3105703671056105510540cd2036503630ca30ca2035f0ca10ca00c9f0c9e0c9d0cca0cc90cc60cc50cc00cbf0cbe0cbd034a0cb90cb80cb7038d0341033b0339037b037a036d036c036b03150350034f034e0a7d0a7c0a7b13e510410a7a0a810a800a7f0a7e1030102f102d0c93102910280c910a790a78102510240a770a760a74103f103e103d103b103a103913e313e2103610341033103210310c87101b0c86101a0c8510190c8410220c88101f02d802db02da02d90c8002cb02ca02c402c202b80c820c8102cc0c760c7402ad0c7002ab02aa02a802ba02b9029a029902930c7b0c7a0c780c7702b010160c5e0c5c0c5a028d0c6d0c6c02a30c6902a1029c029b027e0278027610170c640c630c620c430c410c3f0c3d02660c560c5502880c500c4f0c360c3502820281025802560c340250024e027402730263026202610260025e022c0c330a710a700a6f0a6e100b100a10080a6a10050a680a6710000a660a650a6310140c3113d9101213d8100f0c2f100e100d0c260ff60ff501e20c250ff40c240c230ffc0ffb0c280ff80ff701ce01c301c501c401b201b001b901b401b3019001a30ff30a5e0a5d0a5c0fe90a560a550a530a510ff00c220fef0c210fee0a590fec0feb0fea0a580a5701650c180fd50fd4015c0c170c1b0fe00fde0fdd0c190fd80fd70fd60a4b0a4a0c140fd20fd10a4d014a0c110fcb0fca0fc801490c0f0fc5013e013d0c0d0fc30a440a430fc00fbd0fb901210120011f011e0fb80a3e01060105010400ef00ee00eb00e800e100d800b300b20faf0fad0fab0fa80fa60fa40fa20fa00f9d0f9b0f990beb0bea0be90f920f900f8e0f8a0f880f860f830f84) (by decide +kernel) (by decide +kernel))
def z233 : Cubes := q140xInput
theorem z233Ok : Cover pMidSeven .post 512 z233 :=
  q140xDone.apply (z214Ok.routeTo (v:=q140xLeft) (code:=0x05b205b105ab05a90e1a05a505a305a20e170e150e140e130e11122412221220121f121e121d121c12170e0f121512130e0e1212121112100e0b120e120c120a1208120612041202120011fe11fc11fa05a0059a059405930e08059105900e070e0611f90e03058d058c11f811f70e010e0011f40dff11f111ef11ed11eb0dfe11e811e40dfc11e011de11dc0584057f057e0df90577057505740570056f0df60df5056d0df40df30df011d911d8056a0560055c055b055a0558055705560ded0dec055111d511d411d311d211cf0dea054c14360de511c611c511c211c111c011be11bd11bb11b911b70de311b4053f053e053d0ddc053b053a0538053711ad0534053311ac0ddb0511050f050804ed04ec04eb04e804e70dd60dd404e604e511ab11aa11a90dcc0dcb11a811a70dc80dc704dd11a20dc50dc404dc0dc10dc004d80dbe04d0119e0dbc0dbb04c6119d0db90db804bc0db50db40db10db00daf0dab0da90da80da70da5119b0da411981196119411921191118f118e118b118a1187118611820da3117f0da2117d117b11790da10da01177117511730d9e117111700d9b0d9a04b704b604b50d990d9804b10d940d920d90141b0d8d116e116c116a116811671166116511621161115e115c115b115a115811561155115411521150114e114c114a11481146114411421140113b1139113511331131112e04ac0d8a04a40d8604a30d830d82112911270d7f1126112411230d7d0d7c111e111c111a111811161114111311111110110d110c11091108110711031102049a0499049504930492049104900d7b048e048d0d7a0d7904890487048604850d75048404830d720d7110fb0d6f0d6e10fa10f910f80d6a047d10f710f6047c047b10f510f4047a0d650472046d046c046b0463045e045d045c04590458045504540d6410f30d5e10ed10ec10e810e610e310e2044110e00d58044010dd10da10d910d8043e10d6043d0d5610d210d110d0042d042c042b04280d4f10cb10ca0425042410c910c80421041e041704150413040204000d4a0d490d4603ef03ee0d420d4110c510c403ea10c30d3c0d3b03e410c210c10d380d3703e010c00d3603dd03dc0d3303d703cf10bd0d3003ca0d2f03c30d2e0d2d0d2c0d2b0d2a0d2910bb10b910b710b50d230d2110b310b110af0d1f0d1d0d1c10ae10ad0d1b0d1a0d1903bb10a910a710a50d150d140d1203ba10a30d0e0d0d03b30d0b0d0a03ae0d0803a70d060d050d020d010d000cff0cfe109b109910971095109410921090108e108c108b0cfa108410831080107f0cf90cf8107a1078107610740cf50cf310721070106e0cf1106d106c0cee0ced039e10690cea0ce9039803940ce60ce51067106613e9039103900cde0cdd0cdc10610cdb0cda1060105f105e105d105c105b105a) (by decide +kernel) (by decide +kernel)) (z214Ok.routeTo (v:=q140xRight) (code:=0x05c205c105ac05aa0e2f05a605a40e190e180e160e240e23124d124c124b12481247124412431241123d0e21121612140e20123c0e0d0e0c123a120f120d120b1209120712051203120111ff11fd11fb05b6059b05950e0a0e0905a10e120e1012231221121b058e0e02121a121911f611f5121811f311f211f011ee11ec11ea11e911e511e311e111df11dd0585058f0e050e04057805760df805710df711db11da0dfd11e711e611e20dfb0dfa057b0561056c0df20df1056b0def0dee11d711d605520ab10ab00ab60ab50ab40ab211c811c711d111d00aaf11ce11cd11cc0aad0aac11cb0de90aab0aaa0aa811af11ae11c411c311bf11bc11b811b611b511b311b111b0051305120510050905250520051f051e051d05170516051505140dcf0dce0dcd04e204e10dca0dc904e004df04de0dda04fc04fb04fa04f704f404f304f004ef0dbd04cd04ca04ee0dba04c104c004ea0dd80dd70dd50dd30dd20dac0daa0dd10dd00da6119c119a119911971195119311a611a511a411a30dc611a111a00dc30dc2119f117e0dbf117c117a04d304d21178117611740d9f11720d9d0d9c04b804bb04b90db60db30db204b20d950d930d910d8f0d8e116f116d116b11691190118d118c118911881185115d11841183115911571181118011531151114f114d114b11491147114511431141113c113a1136113411320d8b0d970d960d880d870d850d84112b112a1128116411631160115f11211120111f111d111b111911171115113f113e113d113811370d8c1130112f112d112c04ab04aa0496049404a104a00d810d80049f0d7e11251122048a04880d770d7610ff0d740d7310fe10fd10fc1112110f110e110b110a1106047e110511040d690d68110111000d670d66048f048c048b0d780464048204810d70047f0d6d0d6c0d6b0a9e0a9d0d5f0a8d0d6310f00a9810ef0d6210e10a960a9510df10de0d5710ee0a9410d70a9310d510d410d30a8c0a8a042e10cd10cc10ea10e914010d5b10e710e50d5a10e410c60d4d0d4e10c70414040304010d4c0410040d040c040b040604050d400d3f04040d3e0d3d03e603e50d3a0d3903e303e203e10d4b03f703f603f503f303f203f10d3103cc03cb03c503c40d480d470d450d440d4303eb10bc10ba10b810b60d240d2210b410b210b00d200d1e03bc10bf10be0d350d3403d903d80d3210a810a603d203d10d1303d010a40d0f03b503b40d0c03b003af03a903a80d280d270d2613f413f30d2513ea109c109a109810960cfd10931091108f108d0cfc0cfb10ac10ab10aa0d180d170d16107b1079107710750cf60cf410731071106f0cf210a210a10d0903ab03aa10a00d0703a203a10d040d03109f109e109d13eb0ce00cdf1065106410631062108a1089108810871086108510821081107e) (by decide +kernel) (by decide +kernel))
def z234 : Cubes := (q141xInput.drop 0)
theorem z234Ok : Cover pMidSeven .post 405 z234 :=
  (q141xDone.slice (offset:=0) (m:=405) (by decide +kernel)).apply (z214Ok.routeTo (v:=(q141xLeft.drop 0)) (code:=0x0a3a0a390a2c0a290a190a0b0a0a13940a0809dd09da09cb09a3099d099b098e09600f4f0f4d0940093c0f47093609350934090808f708f308f108e41377137508dd08d708d608ce08cd08c80f2908c708c60f2613730b0608c308c208c1088d088b08850883136d136b13691367085f085d085c1364136213600f09135d0853084f084e0f080f0708410840083d083c08330f02082f135a135813570826082508230822081f081e081b081a07dd07c80eeb0eea0ee90ee80ee713481346134407b707b507b10ede0edc0eda134313411340133f133c133b07a707a607a307a20ed40ed30ed10ed013381337133607940790078d0ecc078a132f07890eca132d132c132b132a078807870ec713270780077707700ec50ec41324132313211320131f0ec3131d131c0763076207610760075d075c130b075907580eb9130a13091308071e0eb1071207100eb0070606ec06e806e606e406e206e00ea70ea60ea30ea20e9f0e9e1303130213010e970e960e9512fa12f912f612f50e940e930e9012ee0e8f06c906c606c406c20e8c0e8a06c10e890e8712ec12eb12ea12e712e612e312e212df12de0e840e830e8212db12da12d912d206b406af06ad06ac0e7806a806a70e770e7612d112d00e7312ce12cd12cc12cb12ca12c50e7012c312c212c112c012be12bd0e6e12bb12b912b812b712b612b512b412b312b112af12ad12ab12a912a7069a0699069506940e6d0e6c06910e6a0e6912a6068e0e6612a512a40e65068d0e6312a0129e129c129a129812960683068206790678067306720e60066e066d0e5e0e5d1291066506610660065f128f128d128c128812870abc065b065a12791466065906581464127706570e5412751274127306550e5212711270126e126c06440643064206410640063106280626061e0613060c05e40e460e450e440e430e410e3f0e3e0e3d0e3c126612650e3b0e3a05dc1260125f0e380e3705db125a12590e3505da0e3205cd05c905c605c405c305c005be05bd0e2c0e2a0e280e260e2512521250124e124a12491246124512420e221240123f123e123b0e1f1239123712361235123412321231122f0e1c122e122d0e1b122b12291227122505ba05b705b3) (by decide +kernel) (by decide +kernel)) (z214Ok.routeTo (v:=(q141xRight.drop 0)) (code:=0x0bd20bd10f790bb90f720b8b0b930b920f6e0b660b7209cc09a90b550b510f6109700b370b310b2a0b3c0b220b340b330f46091d08f808f408f208e51378137608de08d80f2f08cf0f2e0b100b0f0f280f270b0d0b0c0b070f2d0f2c0b1b088e088c08860884136e136c136a13680860085e0f0c136513631361135f135e0854085b0f0b0f0a1366084d0f06084c0f040f03135c0f000afa0eff0af80efa0aec0ef71353135213511350134f07de07c907c707c607c507c407c313491347134507b807b60ee00edf0edd0edb0ed9134e134d134c134b134a07b407b307b00ed80ed713420ed6133e133d133a133907a1079f0ecf1335078b13340ecb132e13331332133113300ec90ec813291328079207780ec6132613250ae60ae513220ae20ae10ae0131e0adf14ac14ab0ebb13141310130f130c076a131a131913180ec20adb071f0714071307110708070706ed06e906e706e506e306e10ea8130406df06de06dd06dc0e9b0e9a0e990e9806db06da130613050eae0ead070006ff12f012ef06d906ca06c706c506c30e8d0e8b0ea50ea40ea10ea00e9d0e9c130012ff12fe12fd12fc12fb12f812f712f412f312f212f112ed06b506b006ae0e7a0e7906c00e880e860e8512e912e812e512e412e112e012dd12dc12d80e8112c40e800e7f0e6f12bf0e7e12d712bc12ba12d612d512d412d30e7c0e7b12b212b012ae12ac12aa12a806ab06aa06a60e750e7412cf0e720e7112c912c80e680e6712c712c612a30e6412a212a1129f129d129b1299129706930e6b067a0e6206740e611295066f0e5f1294129312920671066c0e5c12900acb0ac80ac70ace0acd0abd127c127b127a0ac9128b128a0e5b128912861285128412830ac61282128112800e590ac50ac312670e5512761272126d063206290627061f0614063905e505e305e205e105e00e420e4005df05de05dd0e4d0e4c0618061706160e4b0e4a060f060e060d0e490e480607060605ff05f605f305e905e805e705e605bf0e2e0e2d0e2b0e290e27125412531251124f12641263126212610e39125e125d125c125b0e361258125712380e1e0e340e1d12330e331230125612550e3005d4122c122a1228122605ca05c805c5) (by decide +kernel) (by decide +kernel))
def z235 : Cubes := z215.append 206 z216
theorem z235Ok : Cover pMidSeven .post 462 z235 :=
  z215Ok.append z216Ok
def z236 : Cubes := z217.append 256 z218
theorem z236Ok : Cover pMidSeven .post 512 z236 :=
  z217Ok.append z218Ok
def z237 : Cubes := z219.append 256 z220
theorem z237Ok : Cover pMidSeven .post 512 z237 :=
  z219Ok.append z220Ok
def z238 : Cubes := z221.append 256 z222
theorem z238Ok : Cover pMidSeven .post 512 z238 :=
  z221Ok.append z222Ok
def z239 : Cubes := z223.append 256 z224
theorem z239Ok : Cover pMidSeven .post 343 z239 :=
  z223Ok.append z224Ok
def z240 : Cubes := z225.append 184 z226
theorem z240Ok : Cover pMidSeven .post 393 z240 :=
  z225Ok.append z226Ok
def z241 : Cubes := z227.append 86 z228
theorem z241Ok : Cover pMidSeven .post 598 z241 :=
  z227Ok.append z228Ok
def z242 : Cubes := z229.append 99 z230
theorem z242Ok : Cover pMidSeven .post 605 z242 :=
  z229Ok.append z230Ok
def z243 : Cubes := z231.append 236 z232
theorem z243Ok : Cover pMidSeven .post 590 z243 :=
  z231Ok.append z232Ok
def z244 : Cubes := z233.append 512 z234
theorem z244Ok : Cover pMidSeven .post 917 z244 :=
  z233Ok.append z234Ok
def z245 : Cubes := z235.append 462 z236
theorem z245Ok : Cover pMidSeven .post 974 z245 :=
  z235Ok.append z236Ok
def z246 : Cubes := z237.append 512 z238
theorem z246Ok : Cover pMidSeven .post 1024 z246 :=
  z237Ok.append z238Ok
def z247 : Cubes := z239.append 343 z240
theorem z247Ok : Cover pMidSeven .post 736 z247 :=
  z239Ok.append z240Ok
def z248 : Cubes := z241.append 598 z242
theorem z248Ok : Cover pMidSeven .post 1203 z248 :=
  z241Ok.append z242Ok
def z249 : Cubes := z243.append 590 z244
theorem z249Ok : Cover pMidSeven .post 1507 z249 :=
  z243Ok.append z244Ok
def z250 : Cubes := z245.append 974 z246
theorem z250Ok : Cover pMidSeven .post 1998 z250 :=
  z245Ok.append z246Ok
def z251 : Cubes := z247.append 736 z248
theorem z251Ok : Cover pMidSeven .post 1939 z251 :=
  z247Ok.append z248Ok
def z252 : Cubes := z250.append 1998 z251
theorem z252Ok : Cover pMidSeven .post 3937 z252 :=
  z250Ok.append z251Ok
def z253 : Cubes := z252.append 3937 z249
theorem z253Ok : Cover pMidSeven .post 5444 z253 :=
  z252Ok.append z249Ok
def z254 : Cubes := (q50xInput.drop 87)
theorem z254Ok : Cover pMidSeven .post 169 z254 :=
  (q50xDone.slice (a:=87) (m:=169) (by decide +kernel)).cover
def z255 : Cubes := q51xInput
theorem z255Ok : Cover pMidSeven .post 256 z255 :=
  q51xDone.cover
def z256 : Cubes := q52xInput
theorem z256Ok : Cover pMidSeven .post 256 z256 :=
  q52xDone.cover
def z257 : Cubes := q53xInput
theorem z257Ok : Cover pMidSeven .post 256 z257 :=
  q53xDone.cover
def z258 : Cubes := q54xInput
theorem z258Ok : Cover pMidSeven .post 256 z258 :=
  q54xDone.cover
def z259 : Cubes := q55xInput
theorem z259Ok : Cover pMidSeven .post 256 z259 :=
  q55xDone.cover
def z260 : Cubes := q56xInput
theorem z260Ok : Cover pMidSeven .post 256 z260 :=
  q56xDone.cover
def z261 : Cubes := q57xInput
theorem z261Ok : Cover pMidSeven .post 256 z261 :=
  q57xDone.cover
def z262 : Cubes := (q58xInput.drop 0)
theorem z262Ok : Cover pMidSeven .post 81 z262 :=
  (q58xDone.slice (a:=0) (m:=81) (by decide +kernel)).cover
def z263 : Cubes := (q78xInput.drop 209)
theorem z263Ok : Cover pMidSeven .post 47 z263 :=
  (q78xDone.slice (a:=209) (m:=47) (by decide +kernel)).cover
def z264 : Cubes := q79xInput
theorem z264Ok : Cover pMidSeven .post 256 z264 :=
  q79xDone.cover
def z265 : Cubes := (q80xInput.drop 0)
theorem z265Ok : Cover pMidSeven .post 163 z265 :=
  (q80xDone.slice (a:=0) (m:=163) (by decide +kernel)).cover
def z266 : Cubes := (q110xInput.drop 99)
theorem z266Ok : Cover pMidSeven .post 413 z266 :=
  (q110xDone.slice (offset:=99) (m:=413) (by decide +kernel)).apply (z253Ok.routeTo (v:=(q110xLeft.drop 99)) (code:=0x0950029a094e10cb10c910c810c60de1029910c410c110bf02970b4710bd0290028e094d028c10ba10b8028802840282027d027a02790278027702760274027302710270026e026c026b026a0268026702650b3c02630262025f025e025c025a10b30259025810b102560b3302540b320251024f024d024b024a0247024602450243024210af0b2c0b29024110ad023f0b25023c023a023802370235023302320230022f022a0225022402220220021d021c021a021802170215021402130211020f020e020c020a02090207020502040202020001ff01fd094910ab10a609420940093f093d10a210a0109e109c0b14109401f90b12093c01f4093a09390dd9108d108b01ef01ed01e701df01dd01db01da01d801d601d401d201d001ce01cc01ca01c801c601c401c201c001be01bc01ba09350934108710850b0801b501b309320b06107e01ac0b0401a5019f019d019a092a10790afc0afa0af801970195092901930191018d018b01890183017e0af40177017501730171016f016d016b01690167016501630161015f09280927015b0926015801570151014f014901470141013f013d013b01390137013501330131012f012d012b01290127012501230121011e011b011901130111010c010a010801060102010000fc0ae10dca00f900f700f50dc80adf0dc600f100ef0dc500ed0dc400eb00e90adc00e600e400e2092500df00dd00db00d900d700d500d400d200d000ce00ca00c800c00dc10dbf0dbd00be00bc0dba0db80db50db300ba00b80db00dae0dac106100b400b200af00ad0da9105e0da7105c00aa00a800a600a400a200a00da4105a0d9f009b00990097009510570d9d0ace008e008c0088105500860acc007f007c007900780077007400730071006f0d98006e006c006a0d970d960068006600650d950d930d920d900ac0006400620061005f10540d8d0d8b10530d8a0d88005e005c005b005a00580056005410510d87104f0d860d840d82005300520050004e004c004a104d0d800d7b0d790049004800460044004200400d720d70003e0aba00370ab700320030002e002c002a002800260024002300210020001e0ab5001c001a001800160d6900150d6700120010000e000b000900080006000400020000) (by decide +kernel) (by decide +kernel)) (z253Ok.routeTo (v:=(q110xRight.drop 99)) (code:=0x0b4b032f094f10cc10ca112a10c710c503290b490b4810c00327029610be0291028f028d03250b4510b9028902850283027e027b030b030803010b4302750b4102720b8102f9026d02f802f502690b3e026611040b3b0b7702600b7302ec025b10f40b370b3610f102570df602550df5025202500b6b024c02e1024802de02dd024402d910b00b2d10ae0b2810df02400b5c023d023b023902d80236023402d4023102cf022b022602c002230221021e02b7021b021902b2021602ad02aa0212021002a7020d020b02a40208020602a102030201029c01fe0b1810ac10a710a509410dde093e10a310a1109f109d01fc0b1301fa01f80b1101f5093b01f301f2108e108c01f001ee01e8026401de01dc024e01d901d701d501d301d101cf01cd01cb01c901c701c501c301c101bf01bd01bb09360b0d108810860b0901b601b401b20b07107f01ad01a701a601a0019e019b092b10800b050afb0af901ab0196019401a8019201a1018c018a01990198017b01780176017401720170016e016c016a016801660164016201600af30dd2015c015a01590af101520150014a014801420140013e013c013a01380136013401320130012e012c012a0128012601240122011f011c011a01140112010d010b010901070103010100fd00fb0dcb00fa00f800f60dc900f30dc700f200f00ade00ee0add00ec00ea00e800e700e500e300e100e000de00dc00da00d800d60adb00d300d100cf00cb00c900c10dc20dc00dbe00bf00bd0dbb0db90db60db400bb00b90db10daf0dad106200b500b300b000ae0daa105f0da80da600ab00a900a700a500a300a10da50da30da0009c009a009800960acf0d9e0092008f008d00890acd008700850080007d00c700c600c200750ad2007200700dbc0ac8006d006b0db70db2006900b700b60dab0d9410600d910d8f00b1006300ac0060105d0d8e0d8c105b10520d89009f005d009e009d005900570055105910501058104e0d850d83009400930051004f004d004b0d9c0d810d7c0d7a008b008a00470045004300410d730d71003f007e007b0036007a0031002f002d002b0029002700250ab600220d6f001f0d6e001d001b001900170d6a0ab30d680aaf0011000f000c000a0aae0007000500030001) (by decide +kernel) (by decide +kernel))
def z267 : Cubes := q111xInput
theorem z267Ok : Cover pMidSeven .post 512 z267 :=
  q111xDone.apply (z253Ok.routeTo (v:=q111xLeft) (code:=0x04310430042c04290c0a0425042404220420041d041c041a041704160c090c070411132b13290c03132804100e520bff040e040d04090407040213271325132313221320131e131c131a131913171315131413120bfa1310130e130d0e500bf7130a0e4f03ff1307130513041302130112ff12fd12fb12f912f812f612f412f312f112ef12ee0e4d12eb12ea12e912e812e612e40e4b12e20e4a12e012df12de12dc12d912d712d412d212d112cf12cd12cc12ca12c812c712c612c412c212c012be12bd12bb12b912b812b612b412b312b112b012ab12a912a712a612a512a312a20e43129f0e42129d129b129a1298129612951293129103fe0e4103fd128b1289128812860e4012821280127f127d127b127a127812761275127412721270126e126c0be803f803f603f50be7126b0be5126a03f212680be303f00be21266126412620be0126003ec0bdd0e3a03ea03e803e603e403e303e103de03dc03da03d6125e097b0e370e36125c125b0e3212591256125409761252124f124e12490e2c09740e280bd40e220e20097112470e1d1243124112400e1b123c03cb123b03c60bcd03c1123a03bc123903b803b603b403ae03ac0bcb03a703a512360bc603a3039f039c039a03980396039503930391038f038d038b123412320bc2122f122d122a1228122612240bc01221121f0389121d0bbd0387121a03850bbb0383038212170381037f0bb8037d037b121512131211120f120d120b1209120712051203120111ff11fe11fc11fa11f90bb70e1311f50bb411f311f1037a11ef0bb1037811ed11eb11e711e511e111df11dd11db11d911d711d511d311d111cf11cd11cb11c90bae11c611c4037711be11b811b611b411b211b011ae11ac11aa11a811a611a411a211a0119e119c119a1198119611940baa0ba911871185118311811180117e117c117a11781176117411721170116e116c116a1167116511620e0b0ba40375116003720ba30e090ba1115d036e0e070b9e0e04115b1159036a0b9b03620360035e035c0b9703590357035503530351034f034a03480346034403420340096e1157096b0967096511541153115111500963114d1142114109610b950960113e113b1139033d1134113311310339112f033403320330032a112b03220320031d031b03190317031603120310030e1121030c0b8703060b8603040302030002fe02fa111811140b7e11120b7c0b7b02f602f402f202ee110f110a110511020b7410fd02ed0b7002ea02e902e802e602e402e210f910f510f210ef10ed10eb10e910e70df410e40b690b6802e002df02dc02da0df010e210e00dee0dec0de90b5502d702d502d002cc02c802c302c102bb02b902b502b302b002ae02ab02a802a502a2029f029d095810dd10dc095610d910d610d510d4095409520951) (by decide +kernel) (by decide +kernel)) (z253Ok.routeTo (v:=q111xRight) (code:=0x049c048b042d042a0c4004260c3e04230421041e0483041b0418047f0c330c08041213f1132a0c0413ec0c0113e70c00040f0bfd040a0408040313db1326132413d7132113d2131d131b13cd1318131613c81313131113c3130f13bb13ba130c130b130904000e81130613b0130313aa130012fe12fc12fa13a512f712f513a012f212f0139b12ed12ec139213910e4c12e712e512e3138c12e10e4913870e4812dd12da12d812d512d3138212d012ce137d12cb12c913750e7e12c512c312c112bf137212bc12ba136e12b712b5136912b20e47136812aa12a813650e4412a4136212a112a0135e129e129c0e7612991297135812941292046c0bea046b128c128a135712871285128312811356127e127c135312791277134e134d12731271126f126d03fa03f903f7045e03f40be6045b0be403f3126903f1045a03ef0e3e1265126303ed126104500bde0e3b03eb03e903e703e5044f03e203df03dd03db03d7125f0bda0e38125d0bd90e35125a0e310e3012550977125312500bd6124a0e2d0e2b124803d40e230e21097203d00e1e124412420e1c123d0e1a03cc0bcf03c703c503c20bcc03bd0e1903b903b703b503af03ad123803a803a612370bc703a403a0039d039b039903970bc3039403920390038e038c1235123312311230122e122b1229122712251223122212200bbf121e0bbe0388121b0386121903840bba12180bb903800e16037e037c1216121412121210120e120c120a120812061204120212000e1511fd11fb0e1411f811f711f611f40e1211f20bb311f00bb2037911ee11ec11e811e611e211e011de11dc11da11d811d611d411d211d011ce11cc11ca11c811c711c50bad11bf11b911b711b511b311b111af11ad11ab11a911a711a511a311a1119f119d119b1199119711950e110e1011881186118411820e0f117f117d117b11791177117511731171116f116d116b1168116611630e0c0e0a03761161037303710ba20370115e036f0b9f036c0b9c0e03115a036b036903630361035f035d035b035a03580356035403520350034b03490347034503430341096f115811560968096611550e0111520dfe114f114e11430dfd0dfc033f0dfb0dfa113c113a033e11350df90df7033a0b93033503330331032b0b9103230321031e031c031a03180b8e03130311030f11220b890b8803071120030503030b8502ff02fb111911150b7f11130b7d111102f70b7a02f302ef1110110b1106110310ff10fe0b720b7102eb0b6f0b6e02e702e502e310fa10f610f310f010ee10ec10ea10e810e610e50b6a0df30b660b650b6402db0df110e310e10def0ded0dea0b560b5402d602d102cd02c902c402c202bc02ba02b602b402b102af02ac02a902a602a302a0029e0962113d0de709570df810d70de5113010d209530de2) (by decide +kernel) (by decide +kernel))
def z268 : Cubes := q112xInput
theorem z268Ok : Cover pMidSeven .post 512 z268 :=
  q112xDone.apply (z253Ok.routeTo (v:=q112xLeft) (code:=0x06020601060005fe05fc05fb05fa05f805f605f305f10cb305ee05ec05e705e505e30f2c0cae05e105df05dd05db05da05d805d60cac0caa0ca80f2a0f260f240f230f220f2005d405d205d105d005ce05cc05c70ca60ca30f1c14ec14eb14e914e70f1a0f180f1614e614e40f1405c405c205c105bf05bd05bc05ba0ca00f1314e214e114df14dd14dc14da14d80f120f100f0e05b805b605b405b305b10c9e05af0c9c14d60f0d14d414d214d114cf14cd0f0c0f0a0f0805ad05ab05a905a705a60c9a0f070c9814cc14cb0c9614c914c814c714c50f0314c314c114c014be14bd05a305a10c95059f0c94059c14bc0c93059a0c9214bb0c900f0014b905970595059305910590058e0eff058c09bb09b314b614b209af09a90ef709a40ef50ef309a10eee09a014ac0eed14aa0ee914a60ee814a30ee20c850ede058405810ed90c83057c05760ed60572056e056a0568056605620560055e055c055a05580556054f054d0c7e0547054505430541053f053d053b05390c7a0c780ed30c710c6f0ed00ecd0ecb0c690530052e052a052805260eca149c14991497149514931491148f148d148b14891487148514830ec60ec505230521051d0c660c611481147e147c147a14781476147414721470146e146c146a0ec20ec00ebf051905170515051305110c5c14681466146414621460145e145c145a14581456145514531451144f144d144b14491447144514431441050f050d050b0c5905080506050405020ebc05000ebb143f0eba143d143b14390eb91437143514330eb814300eb6142e0eb4142c142a04fe04fc04fa04f80eb304f60c5304f30eb204f114280eb104ef0eb014260eaf14240eae1421141f141e04ed04eb04e904e70c4e04e40c4d141d0c4c141c141a04e004de04dc04da04d804d514191417141509991414099014121411140e1408140514010ea00e9b0e9504d013ff04ca04c70e930c4204b904b704b504b304b104af04ad04ab04a704a4049d049a0498049604940490048904870e900c410e8d0c3c04840c3a04800c360c3413f413f213ef13ed13ea13e813e513e313e013dd0e850c2c13dc13da13d813d513d313d013ce13cb13c913c613c413c113bf13be13bc0e8213b713b413b213b113af13ad0c2513ab13a813a613a313a1139e139c1399139713951393138f138d138a1388047c047a0c230e8013831380137e0e7f137a137813760e7d13731371136f136c136a04770475047304700e7a0e79136613631361135f135c0e770e751359046d0469046704640c1c04610e7313541351134f0e71045c045804550c170451098f134b134a098b13481347098809840e6d0e6c13441343133f133d133c13390e680e600980097f044c0e5d1334044813331331132f04450444132e04420c0b0e54043c043604330432) (by decide +kernel) (by decide +kernel)) (z253Ok.routeTo (v:=q112xRight) (code:=0x06030661066005ff05fd0657065605f905f7065105f20cd905ef05ed05e805e605e40f6b0f2b05e2064f05de05dc064a05d905d70cd20cab0ca90f670f620f2514ed0f610f2105d505d30646064505cf05cd064005c60ccf0f1d0f1b150b14ea14e80f5c0f190f17150514e50f1505c505c3063c05c005be063905bb0ccc0c9f14e3150414e014de150014db14d90f550f110f0f05b905b705b5063205b205b0062f0c9d14d70cc914d514d314fe14d014ce0f510f0b0f0905ae05ac05aa05a8062b05a50c9906280f060f50062214ca0f050f0414c614fa14c414c20f4d14bf0f0205a405a205a0061e059e059d0f01059b061d05990c91061a0c8f14ba05980596059405920619058f0c8e058d09bc09b414b714b309b009aa0ef809a50ef60ef40ef20eef0c8914ad058a14ab0eea14a705880ee50ee305860edf058505820580057f057d057705750573056f056b0569056705630561055f055d055b055905570550054e0c7f05480546054405420540053e053c053a0c7b0c7914a20ed20c70149e0ece0ecc0c6a0531052f052b052905270c670ec9149a14981496149414921490148e148c148a1488148614840ec7148205240522051e051c0c620ec4147f147d147b14791477147514731471146f146d146b0ec30ec11469051a05180516051405120c5d0ebe1467146514631461145f145d145b145914570ebd145414521450144e144c144a14481446144414420510050e050c050a05090507050505030c5805010c5714400c56143e143c143a0c55143814361434143214310eb7142f0eb5142d142b04ff04fd04fb04f90c5404f704f504f40c5204f214290c5104f00c5014270c4f14251423142214200ead04ee04ec04ea04e804e604e504e30eac04e20eab141b04e104df04dd04db04d904d60c4a14181416099a0ea9099114130ea6140f140914060ea20ea10e9c04d204d104cf04cb04c804c304c204ba04b804b604b404b204b004ae04ac04a804a5049e049b0499049704950491048a048813fb0e8f13f80c3d0c3b13f60e8a0c370c3513f513f313f013ee13eb13e913e613e413e10e870e860c2d0c2b0e8413d913d613d413d113cf13cc13ca13c713c513c213c00e8313bd13b913b813b513b30c290c2713ae047e13ac13a913a713a413a2139f139d139a1398139613941390138e138b1389047d047b04790c2213841381137f137c137b1379137713740e7c0e7b1370136d136b04780476047404710c200c1f136713640e781360135d135b135a0e74046e046a04680465046304620c1a1355135213500c18045d0459045604540452099c134c0ea513491407140209890e9d0e6e134513fe0e6b1340133e13fc133a0e940e610e5f0e5e04c0044b133504be0e5c0e5a1330044604bc0c0c0443043e0e55043d043704a604a1) (by decide +kernel) (by decide +kernel))
def z269 : Cubes := (q113xInput.drop 0)
theorem z269Ok : Cover pMidSeven .post 460 z269 :=
  (q113xDone.slice (offset:=0) (m:=460) (by decide +kernel)).apply (z253Ok.routeTo (v:=(q113xLeft.drop 0)) (code:=0x0aac0aaa0aa809230921091d091b09180916091309110910090e090c090b090909070aa509050903090108ff08fd08fb08f908f708f508f308ef08ed08eb08e808e60aa00a9f08e108df08de08dc08da08d908d708d50a9b08d308cf08cd08cb08c908c708c508c30a9508bf08bb08b908b708b50a8e0a8c0a8a08ad08ab08a908a70a870a7e08a11048089d089b089908970a790a76088e088c088908870a710a6f0a6d0a6a104408820a681042087f1041087b087908780876087408700a630a60103e0a5d0a5c08680a5b08631032085f085d085b0859084b08410a580a550a530a4e083d0839102d08310a4a0a460a440a420a400a3f08170a3d10291027153c10260a3c10230a3a08121022080e080c080107ff07fd07fc07fa07f807f707f507f307f107ef07ed0a300a2e0a2c0a2a10190a270a250d420a24101710150d410d4007db07d907d707d507d107c907c707c10d3f07b807b507b307ae07ac0a200a1d0a190a180a1610120a150a14100e0a13100a0d31100807a51005100315380793078c078a0781077f077b07790d2807750771076e0a100a0f0a0c0a090ff80a060a050ff70a020ff6076707630ff109fc0761075f0fe607560755074e074c074a0740073e073c073b073907360734073207310d1515330fdd0fdb072f072d072b072a07290d1207260d100d0f0fda0fd80d0e0fd50fd30723072107200fd2071c071a0718071609f709f60fd009f209f009ea07140711070f0fc9070d152c0fc109e307050703070106fd0fb906f80fb806f206f006ea06e806e606e406e206e006da06d806d606d406d206d006ce06cc06cb0fb4152a0fb106c906c706c506c306c106bf06bd06bb06b906b70cf60fb00faf0fad15290faa15270fa80fa60fa40fa20fa00f9e06b506b306b106af0cf20cf10f9b0f990f97152406ac06aa06a806a6152315210f9306a306a1069f0cee0f92151f069a06980696069409df09db09d40f8e15150f8a0f8509d209d10ce30ce106870f7a0f780682067d067b067906770675067306700cde066b0668066606640662065e065c065a0658065406520cdc0cda0cd715130cd515110f720f6e0f6c064d064b0f6a0f680f650f63150f150d06430641063e0f5f0f5d15081506063a063706350633150315010f580f560630062d0cca0cc714ff14fc0f52062906260cc606230f4f14fb06200cc4061b09ce09cc0f4c14f60f4809c10f460f430f3d0f3b14f40f3909bd061514f214f00f3714ee0f340cb60f320f30060d060706060604) (by decide +kernel) (by decide +kernel)) (z253Ok.routeTo (v:=(q113xRight.drop 0)) (code:=0x0aad0aab0aa909240922091e091c09190917091a09120915090f090d0914090a09080aa6090609040902090008fe08fc08fa08f808f608f408f008ee08ec08e908e70aa208f108ea08e008e508dd08db08e408d808d60a9c08d408d008ce08cc08ca08c808c608c40a9608c008bc08ba08b808b60a920a8d0a8b08b408ac08aa08a80d600a7f08a2089f089e089c089a08980a7a0896088f088d088a08880a7510460a6e0a6b104508900a6910430880087c088b087a08860877087508710a64103f086c103b103608691034086410330860085e085c085a084c08420a590a560d501031083e083a083708320a4f0a470a450a430d4c102a08180a3e08381028153d102c102510240a3b08130810080f08300821080007fe081c07fb07f9081b07f607f407f207f007ee0a310a2f101d0a2b101a07e90a2607e8101807e4101607e007df07dc07da07d807d607d207ca07c807c207c007b907b607b407af07ad0a210a1e0a1a10140a17101310111010100f100b07a907a7100907a607a307a1079d07940d30078b07820780077c077a077707760772076f0d340a120a0d0d2307a80a07100710060d2210040768076407a00fee079f079e0759075707920789074d074b0783073f073d077e073a077d0735073307780fdf15370fde0fdc0730072e072c07740773072807270d1107250d250fd9076d0fd60fd407240722076c0d0c071d071b0719071709f80d0b0fd10d0909fb0fcd0715071207100fca070e152d0fc20d0107060704070206fe06fb06f906f406f306f106eb06e906e706e506e306e106db06d906d706d506d306d106cf06cd0cf80fb50fb30fb206ca06c806c606c406c206c006be06bc06ba06b80cf70cf50cf40fae0fac0fab15280fa90fa70fa50fa30fa10f9f06b606b406b206b00cf306ae15260f9a0f98152506ad06ab06a906a70f9615220f9406a406a206a0069e0ced1520069b06990697069509e009dc0ce90f8f15160f8b0f8609d30f80068b0689068806840f790683067e067c067a06780676067406710cdf066c0669066706650663065f065d065b0659065506530cdd0cdb0cd815140cd615120f730f6f0f6d064e064c0cd10f690f660f641510150e06440642063f150a0f5e15091507063b0638063606340f5a15020f590f570631062e062c0cc80f5414fd0f53062a0627062506240cc50f4e0621061f061c0ce80f890f8314f70f490f470f7c0f7b0f3e068114f50f3a09be061614f314f1061314ef0f3506110f330f31060e06080672066a) (by decide +kernel) (by decide +kernel))
def z270 : Cubes := (q127xInput.drop 236)
theorem z270Ok : Cover pMidSeven .post 276 z270 :=
  (q127xDone.slice (offset:=236) (m:=276) (by decide +kernel)).apply (z253Ok.routeTo (v:=(q127xLeft.drop 236)) (code:=0x13f913f70e8c0c320e890e880c3113e20c260c2413850460045f04570c110e6a1342133b044d044a04470440043f043a0c0504130e530c020bfe131f0e510e4e0bf312d60e450bed0bec12ad12ac128e128d0be103e00bdc03d903d80e33125103d503d303d203d103ce03cd03bf03be0bc90bc803a203a1122c0e170bc1038a121c0bbc11e411e311bd11bc11bb11ba0ba7118d118c118b118a1189036d0ba0036703660b9903650b980364034e034d034c0b960dff033c033b0338033703360b92112d03280326032411290b8f1125112411230b8b0b8a030a0309111c111b0b830b82111a02f102f01109110811071101110010f810f70b600b5f0b5e0b5702d302d20b5302c702c602c502bf02be02bd02b810db10da10d310ce029b02980295029402930292028a0287028602810280027c0b4210b60b3d026110b20b380b31025302490b2b0b2a0b24023e0b1e022e0b1d022d0b1c022c022902280227021f10aa10a9109a109901fb10930dda01f701f601ec01eb01ea01e901e501e401e301e201e101e001b801b701b101b001af01ae01aa01a901a401a301a2019c10770afd0190018f018e0188018701860185018401810180017f017a0179015e015d0156015501540153014e014d014c014b0120011d01180117011601150110010f010e0105010400ff00fe00f400cd00cc00c500c40ad300910090008400830082008100760ac90ac40ac300670ac1003d003c003b003a0039003800350034003300140013000d) (by decide +kernel) (by decide +kernel)) (z253Ok.routeTo (v:=(q127xRight.drop 236)) (code:=0x04a904a0049f048f048e048d048c04850c2a0c2813860c190e720c1b0982098d098c098a0c1313461341132d132c0c0e042f042e04280427041f041504140bf6040112db0e460bef0bee12af12ae1290128f12840e3f12670bdf0e3c097d09780bd50e270e260bd2123f123e1246124503bb03ba03b303b20bca03ab03aa03a90bc4039e11ea11e911c311c211c111c01193119211911190118f118e0e08115f0e0e11690ba60ba511640e0d0b9d0e060e05115c097011371136114a11491148114711461132112e112c0b90031f1128112711260b8d030d03150314111f111e0b8c0b84111d02fd02fc110e110d110c1117111610fc10fb0b6d0b630b620b5b0df20b6710de0b520b510b500b5a0deb0b590b58095e095d095509590b4c10d810d110d010cf0b4610cd10c310c210bc10bb027f0b4410b70b40026f10b510b40b350b34025d0b390b300b270b260b2f0b220b2e0b210b200b1f0b1b0b1a0b190b23094c094b0948094710a80944094310a40ddf1098109710961095109210911090108f01e60b10108a1089108410831082108101b90b0a107c107b107a0b030930092f1076107510740dd410731072107110700af70af60af5017d017c106f106e106d106c106b0af20af00aef0aee0aed0aec0aeb0aea0ae9106a10690ae8106810670ae710660ae410650ae00ada0ad9106410630ad70da20da110560d9b0d9a0d990acb0aca0ac70ac60ac50ac20d7f0d780d7e0d7d0d770d760abb0d750d740d6d0d6c0ab2) (by decide +kernel) (by decide +kernel))
def z271 : Cubes := (q128xInput.drop 0)
theorem z271Ok : Cover pMidSeven .post 208 z271 :=
  (q128xDone.slice (offset:=0) (m:=208) (by decide +kernel)).apply (z253Ok.routeTo (v:=(q128xLeft.drop 0)) (code:=0x091f0aa408e308d2154315420a9308c108bd08b308af08ae08a60d5e0d5d08a508a308a00d5a0a770895089415410891088508830d570d560881087e087d086f086e086d086a086508620861085208510850084f084e084d08460d510d4f0840083f083c083b0834083308200d4e0d4d08190816153e0814080d08020d4a07ec0d4607ea0d4307e507e207e107de07dd0d3e0d3d0d3c0d3b0d3a0d3907bd07bc07ab07aa0d320a1107a40d2f0d2e0d2d0d2c076b076a15360769076507620760075e0d1c075d075c075b0d1a0d0a153109eb0d041530070c0d02070907080d000fbd0fbc06f706f606f50fb70fb60cfe0cfd0ceb151c151b0690068f0f840ce506860685067f0f710f700cd40cce0ccd0f60150c0ccb0f5b0cc20f4b0cbf0cbd0cbc06170cb806140cb7060c060b060a0caf0f270ca70ca50ca40ca20ca10efe0c8b0c8a0efa0ef90ef10ef014ae14a90583057e0c810c800ed40c7d0c770c760c750c740c730c7214a114a0149f0ed10c6e0c6d0ec8149b0c650c640c6014800c5f0c5e0c5b0c5a140d0e9f0e970e9604d304c604c504c404c104bf04bd13fa) (by decide +kernel) (by decide +kernel)) (z253Ok.routeTo (v:=(q128xRight.drop 0)) (code:=0x09200aa70aa10a9d0a9a0a990a980a9408be0a8f0d6108b00a860a890a880a800a850d5f0a7d0a7c0a7b0d5b0a780d580a740a730a720a70154008840a6c087308720a67086b0d530d54086608580857085608550854085308470a540a5a0a500a570d52153f0836083508250a4c0a4b0a410d4b0a48081a081108070a320a390a350d450a290d4907e30d470d440a2807cc07d007cf07cb07ce07cd07bf07be0a1f15390a1c0a1b153a079a0799079807970a0e0d240a0809fd0d1f0d1e15350d1d09ff0ff50ff41534074f09f509ef09f90d0509e6152f09f10d030d0809ee09ed09ec152b0fc00fbf06ef06ee06ed06ec09d909e209e10ce70ce609d809d70f880f870f77066f066e066d0649064806470cd3063d0cd009cb09cf0cc309c009bf0cbb09c514f914f80cb50f3c0cb9060505f505f405cb05ca05c905c809b809ab09a809b609b50c8d09b214af09b10c840c88056d056c056505640538053705350534053305320c820555055405530552055105360c7c052d052c05250c680520051f051b0c6314100996099309920c430c440ea40ea30e9a140013fd04aa) (by decide +kernel) (by decide +kernel))
def z272 : Cubes := (q141xInput.drop 405)
theorem z272Ok : Cover pMidSeven .post 107 z272 :=
  (q141xDone.slice (offset:=405) (m:=107) (by decide +kernel)).apply (z253Ok.routeTo (v:=(q141xLeft.drop 405)) (code:=0x13380c0f0e62044e044904410e590e580e570e56043b04390438043504340c060bfc0bf90bf813080bf50bf40bf20bf003fc03fb03ee0bdb0e340bd8125812570e2e124c124b0e250e2403cf03ca03c903c803c403c303c00e180bc50bb50baf0bab037403680e00114c114b114511441138032e032d032c0b790b750b6c02ce02cb02ca0b4f0b4e0b4d0de60de3028b0b3a0b170de0109b0ddd0ddb01f10b0f0b0c0b0b107d0b020b000aff0afe10780dd70dd50182014501430dd00dcd0dcc0ae30ae20dc30ad50ad10ad00abe0ab90ab80d6b0ab0) (by decide +kernel) (by decide +kernel)) (z253Ok.routeTo (v:=(q141xRight.drop 405)) (code:=0x0986098509830c120c100e660e650e640e6309810c0d1337133613320e5b042b0419040c040b0406040504040bfb0bf10be90beb0e3d097e0e39097c097a09790e2f124d09750bd309730bd70e2a0e290bce0e1f0bd10bd003b103b00bb60bb00bac0ba80b9a0e02096d096c096a096909641140113f0b940b800b760b780b610de80b5d095f095a095c095b0de40b4a0b3f094a0b16094609450ddc0b1509380b0e093709330931092c0b01092e092d0dd80dd60dd3014601440dd10dcf0dce0ae60ae50ad600c30ad80ad40abf0abd0abc0ab40ab1) (by decide +kernel) (by decide +kernel))
def z273 : Cubes := (q142xInput.drop 0)
theorem z273Ok : Cover pMidSeven .post 234 z273 :=
  (q142xDone.slice (offset:=0) (m:=234) (by decide +kernel)).apply (z253Ok.routeTo (v:=(q142xLeft.drop 0)) (code:=0x08f208e20d6508d108c20d6208b208b1104b08a40d5c104a104908930892103d103c103a103910381037086710350845084408431030102f102e082a0829082808270826081f081e081d102b0815080608050804080307eb1020101f101e101c101b07e707e607c607c507bb07ba07b207b107b00d35100d100c07a2100107960795078807870786078507840d290ffd0ffc0ffb0ffa07700d260d200ff20ff00fef0feb0fea0fe90fe80fe7075a07580d1b07480746074507440743074207410fe40fe30fe20fe10fe00d140d13071f071e153207130d060fcc0fcb070b070a0fc40fc307070fbe0fbb0fba070006ff06fc06fa0cfc0cfb0cfa0cf906a50cf0069d069c069306920691151a151915170f820f81068e068d068c068a0ce20f7d06800ce00f760f750f7409c706180cc00cbe0f4a0f420f410cba0f3806120f360610060f06090cb40f2d0cb10cb00f290f280f1f0f1e0c9714b514b40c8c0efd058b0eeb058914a814a514a405870ee40ee10ee00edb0eda057b057a0579057805740ed505710570149d0ecf0c6c0c6b04d70c490eaa0c480c47140c140414030e9e04d40e9804ce04cd04cc04c90e9104bb0e8e0c3f0e8b0c380c3013df13de0c2f13b60472046f046604530c150c140e690e67) (by decide +kernel) (by decide +kernel)) (z253Ok.routeTo (v:=(q142xRight.drop 0)) (code:=0x0aa30d660a9e104c0a970a910d640d630a900a840a830a820a8110470d590a5f0a5e10400d550a660a650a620a61084a084908480a520a510a4d082f082e082d082c082b0824082308220a49153b080b080a0809080810210a380a370a360a340a330d480a2d07d407d307c407c307b70d380d370d360a230a220d331002079c079b07910790078f078e078d0d2b0d2a10000fff0ffe0d270ff90a0b0a0a0a040a030a010a000ff30d2109fe07660fed0fec07490747075407530752075107500fe50d190d180d170d16073807370d0d0fd709fa0d0709e709f409f30fc60fc509e509e40fcf0fce09e909e80fc80fc7152e0cff06df06de06dd06dc0f9d0f9c0cef0f950cec0f910f9009de09dd09da09d609d50cea151e151d0f8d0f8c15180ce40f7f0f7e09d0065009c80cc109c309c209cd09ca09c909c609c40f450f440f400f3f0f2f0f2e05eb05ea05e90cb205f00cad05e00c9b09ba09b909ae09b714b80eec14b114b009ad09ac0efc0efb09a709a609a309a20c870ee70ee60c860edd0edc0ed80ed7054c054b054a05490c4b099d099f099e0995099b0998099709940ea80ea7140b140a0c460c450e990e9204a304a20493049204860c39048204810c2e0c210c1d0c1e0c160e70098e0e6f0987) (by decide +kernel) (by decide +kernel))
def z274 : Cubes := z254.append 169 z255
theorem z274Ok : Cover pMidSeven .post 425 z274 :=
  z254Ok.append z255Ok
def z275 : Cubes := z256.append 256 z257
theorem z275Ok : Cover pMidSeven .post 512 z275 :=
  z256Ok.append z257Ok
def z276 : Cubes := z258.append 256 z259
theorem z276Ok : Cover pMidSeven .post 512 z276 :=
  z258Ok.append z259Ok
def z277 : Cubes := z260.append 256 z261
theorem z277Ok : Cover pMidSeven .post 512 z277 :=
  z260Ok.append z261Ok
def z278 : Cubes := z262.append 81 z263
theorem z278Ok : Cover pMidSeven .post 128 z278 :=
  z262Ok.append z263Ok
def z279 : Cubes := z264.append 256 z265
theorem z279Ok : Cover pMidSeven .post 419 z279 :=
  z264Ok.append z265Ok
def z280 : Cubes := z266.append 413 z267
theorem z280Ok : Cover pMidSeven .post 925 z280 :=
  z266Ok.append z267Ok
def z281 : Cubes := z268.append 512 z269
theorem z281Ok : Cover pMidSeven .post 972 z281 :=
  z268Ok.append z269Ok
def z282 : Cubes := z270.append 276 z271
theorem z282Ok : Cover pMidSeven .post 484 z282 :=
  z270Ok.append z271Ok
def z283 : Cubes := z272.append 107 z273
theorem z283Ok : Cover pMidSeven .post 341 z283 :=
  z272Ok.append z273Ok
def z284 : Cubes := z274.append 425 z275
theorem z284Ok : Cover pMidSeven .post 937 z284 :=
  z274Ok.append z275Ok
def z285 : Cubes := z276.append 512 z277
theorem z285Ok : Cover pMidSeven .post 1024 z285 :=
  z276Ok.append z277Ok
def z286 : Cubes := z278.append 128 z279
theorem z286Ok : Cover pMidSeven .post 547 z286 :=
  z278Ok.append z279Ok
def z287 : Cubes := z280.append 925 z281
theorem z287Ok : Cover pMidSeven .post 1897 z287 :=
  z280Ok.append z281Ok
def z288 : Cubes := z282.append 484 z283
theorem z288Ok : Cover pMidSeven .post 825 z288 :=
  z282Ok.append z283Ok
def z289 : Cubes := z284.append 937 z285
theorem z289Ok : Cover pMidSeven .post 1961 z289 :=
  z284Ok.append z285Ok
def z290 : Cubes := z286.append 547 z287
theorem z290Ok : Cover pMidSeven .post 2444 z290 :=
  z286Ok.append z287Ok
def z291 : Cubes := z289.append 1961 z290
theorem z291Ok : Cover pMidSeven .post 4405 z291 :=
  z289Ok.append z290Ok
def z292 : Cubes := z291.append 4405 z288
theorem z292Ok : Cover pMidSeven .post 5230 z292 :=
  z291Ok.append z288Ok
def z293 : Cubes := (q58xInput.drop 81)
theorem z293Ok : Cover pMidSeven .post 175 z293 :=
  (q58xDone.slice (a:=81) (m:=175) (by decide +kernel)).cover
def z294 : Cubes := q59xInput
theorem z294Ok : Cover pMidSeven .post 256 z294 :=
  q59xDone.cover
def z295 : Cubes := q60xInput
theorem z295Ok : Cover pMidSeven .post 256 z295 :=
  q60xDone.cover
def z296 : Cubes := q61xInput
theorem z296Ok : Cover pMidSeven .post 256 z296 :=
  q61xDone.cover
def z297 : Cubes := q62xInput
theorem z297Ok : Cover pMidSeven .post 256 z297 :=
  q62xDone.cover
def z298 : Cubes := (q63xInput.drop 0)
theorem z298Ok : Cover pMidSeven .post 197 z298 :=
  (q63xDone.slice (a:=0) (m:=197) (by decide +kernel)).cover
def z299 : Cubes := (q80xInput.drop 163)
theorem z299Ok : Cover pMidSeven .post 93 z299 :=
  (q80xDone.slice (a:=163) (m:=93) (by decide +kernel)).cover
def z300 : Cubes := q81xInput
theorem z300Ok : Cover pMidSeven .post 256 z300 :=
  q81xDone.cover
def z301 : Cubes := (q82xInput.drop 0)
theorem z301Ok : Cover pMidSeven .post 80 z301 :=
  (q82xDone.slice (a:=0) (m:=80) (by decide +kernel)).cover
def z302 : Cubes := (q113xInput.drop 460)
theorem z302Ok : Cover pMidSeven .post 52 z302 :=
  (q113xDone.slice (offset:=460) (m:=52) (by decide +kernel)).apply (z292Ok.routeTo (v:=(q113xLeft.drop 460)) (code:=0x008900870083007e007c007a007800750073114b006f1149006900620060005f005e005c005a00590057005500540052004f004a0049004800470045004400421140113f113d113b0040113800360030002e002c0029002700250023001a00150006000400020000) (by decide +kernel) (by decide +kernel)) (z292Ok.routeTo (v:=(q113xRight.drop 460)) (code:=0x008a00880084007f007d007b007900760074114c0070114a006a0063009600940091005d005b0a2800580086008200530050004b0a06007700720046006e004311481147113e113c0068113900610031002f002d002a00280026002409d309d10007000500030001) (by decide +kernel) (by decide +kernel))
def z303 : Cubes := q114xInput
theorem z303Ok : Cover pMidSeven .post 512 z303 :=
  q114xDone.apply (z292Ok.routeTo (v:=q114xLeft) (code:=0x0449044304410440043d043b043904360434042f042b04290427042113c913c71280041d13c5127e13c30418127c0416127a04140412040f040b04090407040203fe03fa03f4086513c01275086412731272127113ba13b813b613b413b213af13ac13aa03ea03e503e003de03d903d703d303d103cf03cc03c503c303bb03b403b2126d126b12691267126512631261125f13a813a6125d125b1259125712550e5e03ad03aa03a803a503a3039e039a03940392038e085913a0139e139b12511399124d038503830381037f037a037803760371036f036c036803630361124813931246139112441242138e035c123c0358034e034b0348084e084a0846123812371383138112351234137e137c137a123213771375033b033903360334032e032c032603240320031d031603121374122d122c1373122a13711370136e12281227122612221220121f1369030c0309121d121b0303030102fd02fb02fa02f602f4083d08391364121913610834135f12161213135c1359121102ed02e902e502e002db02d902d702d402d202cf02cd02cb02c702c3120f135602bd02b9120b120712051203120111ff11fd11fb11f911f711f302b611f111ef02ad02a902a502a3029d029b11ee134e134c11ec11ea11e81349028f028d028b02890287028402820280027b11e202740272026f11e011de026c11d9026b11d211cf11cd11c711c611c411c0025f025d025a0258025502530250024e0825133e11bd11bc11bb11b911b811b611b411b211b0023e023c023a0238023502330231022c022a022902270225022111ae021e021c021a021911ad02170214021302120210020e11a911a7020d020b0209020711a202060203119c119b1199119801ff01f801f601f401f201f101eb01e901e701e501e301e201e0119608151337119413361191118f118d118b01d901d701d401d11189118701ce01ca01c801c601c401c201be01bc01ba01b801b601b501b301b101af01ad01ab01aa01a801a601a401a301a1019f019d019b01990197019501930191018f018d018b01890186018401820180017e017a01780176017401720170016e016c016a08101183080c080a016708091181117f0162015f117b0157015501530150014d014b014801450142013f0807132c117708040802013c013a08001176132b117411731171116f116e116c01320130012e012c012a0128012601240123011e011d011a011901170115011401120110010e010b0109010601040102010011681166116400fc07fc1162116000f800f600f4132700f200f000ee00ec00ea00e800e600e400e200e000de00dc00da00d800d6115a00d400d200d01158132600cd00cb00c91155132400c600c4115300be00ba00b400b10a6e00ae00a300a107fa009d009a0097008f008d008b114f1320) (by decide +kernel) (by decide +kernel)) (z292Ok.routeTo (v:=q114xRight) (code:=0x04a304440442049d0496043c043a0437043504300490042a0428042213d913c81293048913c6127f13c40482127d047c127b047904130410040c040a046e0403046603fb03f5086613c112760eda127413bd13bc13bb13b913b713b513b313b013ad13ab03eb03e603e103df03da03d803d403d203d003cd03c603c403bc03b503b3126e126c126a1268126612641262126013a913a7125e125c125a1258125603af03ae03ab03a903a603a4039f039b03950393038f085a1254139f139c1252139a124e0386038403820380037b0379037703720370036d036903640362124913941247139212451243138f035d123d0359034f034c0349084f084b08471239138513841396124b124a1395137d137b123313781376036b033a036703350360032d032703250321031e031703131390122e1241138d122b1372138c136f1229123e138b12231221123b1388030d0350121e121c0304030202fe02fc034702f702f5083e083a1365136313620835136012171214135d135a121202ee02ea02e602e102dc02da02d802d502d302d002ce02cc02c802c41210135702be02ba120c1208120612041202120011fe11fc11fa11f811f402b711f211f002ae02aa02a602a4029e029c1350134f134d11ed11eb11e9134a0290028e028c028a0288028502830281027c11e302750273027011e111df026d11da0bac11d311d011ce11c8134311c511c10260025e025b0259025602540251024f0826134b11be133d11e711e611e511b711e411b311b1027f023d027d02390236027a02320277022b027102280226022211d6021f021d021b026a11d10218021502690b9e0211020f11aa11a80b30020c020a020811a30b1a0204119d11c3119a11bf0200025c01f701f501f30257025201ea024d01e601e4024c01e11197081613381195119311921190118e118c01da01d801d501d2118a118801cf01cb01c901c701c501c301bf01bd01bb01b901b70ae301b401b201b001ae01ac0ae001a901a701a50add01a201a0019e019c019a01980196019401920190018e018c018a0187018501830181017f017b01790177017501730171016f016d016b08111184080d080b016801661182118001630160117c0158015601540151014e014c0149014601430140080e1331117808050803015e013b0801117a1175132a1179117211701329116d014f0131012f014a012b0129012701250147011f0144011b014101180116013e01130111010f010c010a010701050103010111691167116500fd00fb1163116100f900f700f5132800f300f100ef00ed00eb00e900e700e500e300e100df00dd00db00d900d7115b00d500d300d11159115700ce00cc00ca1156132500c700c5115400bf00bb00b500b200b000af00a400a207fb009e009b00980090008e008c1321114e) (by decide +kernel) (by decide +kernel))
def z304 : Cubes := (q115xInput.drop 0)
theorem z304Ok : Cover pMidSeven .post 365 z304 :=
  (q115xDone.slice (offset:=0) (m:=365) (by decide +kernel)).apply (z292Ok.routeTo (v:=(q115xLeft.drop 0)) (code:=0x09c909c709c609bf09bd09bb09ba09b809b709b509b409b209b009ae09ac09aa09a309a107f809a0099607f607f307ef09920990098e07e3131807df098007d609760973097107c507c3096c096a0968096607b207b0096207a207a0095d0958078a078809540952094e094c078613140773076f076d094713100768075a09460944093c130d0741073c0937130914631461093107340731071f071b092c092a0927071907140711070206ff0926091d0919091706f906f306ee06ec06e706e506e306df06dd06d806d306cf09150911090f090d090b145d145912f6145706ca12f306bf06bd06bb06b906ae06a706a506a306a0069c090108fd08fb145206990695068c0687068306760674066d08f008eb08e708e608e4144808e2066812dd0665065f12dc065c065b0659064c064a06450643063806340632062d08de08d708d508d308cd1441143f143d062b08cb143b12d412d1061e0617061506130611060f06060604060205fc05f605f412ce12cb05f012c9143705ec05ea1435143305e605e105dc05da08c508c0143105ca05c805c605c405c205bd05b905b712c212c005ae05ac142b14291426142405a505a3059f059c1421059308b208ac08aa08a7141d141b141812b51417141505820581057f057d05780576056b056605650563056114121410140e055c055a140d140b14090556055514070551054b14050545053c089a08990894140013fe13fc13fa12a713f612a4052f052c052905270523051f051d0516051405120510050e050c05060504050212a212a004fc04fa04f813f213f004f504f304f104ee04e904e704e304e113ee04dd04da13ec04d704d313ea04ce04cb088d0888129d13e413e113df129704c504c204bf04bc04b704b504b204b004ab04a904a404a0049e04990497049304911294048c048a048504831291128f047d047a128d047704750472046c04690464087e087a08770875087413d413d213d00871128413ce13cc128213ca045b0451044c) (by decide +kernel) (by decide +kernel)) (z292Ok.routeTo (v:=(q115xRight.drop 0)) (code:=0x09ca09c809cb09c009be09bc09c409b909c209b609c109b309b109af09ad09ab09a409a207f909a9099707f707f407f009930991098f07e407e207e0098107d7097e0974097207d407c4096d13170969096707b307b1096307a307a1095e0959078b078909550953094f094d0787146a07740770076e0948076b0769075b13120945093d07540759073d0938073b146414620932073507320720071c092d13050928071a0715071207030700092910e3091a0918071306f406ef06ed070806e606e4070706de06d906fe06d009160912091c090e090c145e145a06ce145806cb06c706c006be06bc06ba06af06a806a606a406a1069d090210c508fc1453069a0696068d0688068406770675066e08f710bc08e808f608e5145110b70669068f068e0660065d06860682065a064d064b0646064406390635066f062e08df08d808d608d408ce14421440143e062c1099143c06240621061f0618061606140612061006070605060305fd05f705f512cf12cc05f112ca143805ed05eb1436143405e705e205dd05db08c608c1143205cb05c905c705c505c305be05ba05b812c312c105af05ad142c142a1427142505a605a405a0059d1422059408b312c508ab08a8141e141c141912b6058c1416058305c105bc057e05b60577056c056705ab0564056214281411140f055d055b1423140c140a055705a214080552059b14060546053d089b102b12b0140113ff13fd13fb12a813f712a50530052d052a052805240520051e0517051505130511050f050d05070505050312a312a104fd04fb04f913f313f104f604f404f204ef04ea04e804e404e213ef04de04db13ed04d804d413eb04cf04cc088e0889129e13e513e213e0129804c604c304c004bd04b804b604b304b104ac04aa04a504a1049f049a0498049404921295048d048b0486048412921290047e047b128e047804760473046d046a0465087f087b13d80876088413de13d313da0f76128513cf13cd129613cb04b904af044d) (by decide +kernel) (by decide +kernel))
def z305 : Cubes := (q128xInput.drop 208)
theorem z305Ok : Cover pMidSeven .post 304 z305 :=
  (q128xDone.slice (offset:=208) (m:=304) (by decide +kernel)).apply (z292Ok.routeTo (v:=(q128xLeft.drop 208)) (code:=0x0c210c2013530c1f0c1e0c1d0c190c180c170c160c150c140c100c0f0c0e0c0a0c090c080c050c040c030bff0bfd0bfc0bfb02b50bf20bee02b202b10be802a8029f0be70be60be00bdd0bdc0bd60bd50bd1029a0bcc0bca02990298029702960295029402910bc50bc20bbd0bb80bb70bb40bb30bb00baf0baa0ba80ba60ba50ba20ba10ba00b9f0b9c0b9a0b990b980b970b940b930b8f0b8e0b8a0b890b880b870b840b830b820b7e0b7b0b7a0268026602630262026113400b700b6c0b6b0b690b630b620b610b5e0b5d0b550b54024802470246024502440240023f023b0237022e0b4d0b490b480b460b400b3d0b3a0b380b330b320b310b2f0b2c0b270b240b230b200b1f0b1c0b1b0b1702050b150b110b100b0f0b0e02020b0b02010b070b060b050b010b0001fe01fd01fa01f90af90af70af20af00aec0aeb13350ae80ae701de01dd01dc01db01d601d301d001cd01cc0ae10ade0adb0ad80ad70ad50ad20ad101880ace133313320aca01690ac70ac60165016401610ac3015b015a015901520abd0abc0abb0ab70ab6013d0139013801370136013501340133012d0aaf01220aac01210120011c0aa90aa7010d01080aa20aa00a9f00ff0a9c00fe00fa0a980a970a930a920a910a8d0a8c0a8b0a8900c300c2132200c100c000bd00bc00b900b800b600b300ac00ab00aa00a900a700a600a0009f009c00990a62009500920a5f0a5e131e0085008100800071006d006c006b00660065004d004c0041003f003e003d003c003b003a0039003800370035003400210020001f001e001d001c001b00190018001700160013001200110010000d000c000b000a) (by decide +kernel) (by decide +kernel)) (z292Ok.routeTo (v:=(q128xRight.drop 208)) (code:=0x0c380c240c370c230c360c220c300c1c0c2f0c2e0c1b0c1a0c2a0c290c280c0d0c0c0c0b0c0713520c060c010c130c120c110bf80bf40bfe0bf10bf0135102ab0beb0832083008310bdf082d0be20be10bd30bdb0bda0bd70bd40bd20bd00bcf0bce0bcd13480bc70bc80bc30bbc0bba0bbf0bbe0bbb0bb90bab0bb50bb20bb10bae0ba40bad0ba30b9d0ba90b9b1347134513460ba70b920b910b8c0b8b0b960b950b90134413420b800b860b850b790b770b740b7d0b7c082708280b6f082008240b720b71133f0b6e0b6d0b650b640b600b5f0b5c0b5b0b5a0b56133c0b530b520b51022d0b4b0b4a0b4e0b420b470b44133b0b3f0b3e0b350b340b3b0b2a0b260b250b220b210b2e0b2d0b290b280b160b1e0b140b130b1d0b120b190b180b0a0b090b080b040b030afe0afd0b0d0b0c081b08190afb0afa0af808180af50af40af30af10aef0aee0aed08140ae90ae40ae60ae50ae20adf0adc0ada0ad90ad60ad40ad30ad00813133408120acf080f0acd0acc0acb0ac90ac80ac40ac50ac20ac10ac00abe132e132d132f0abf08060aba0ab90ab80ab50ab40ab30ab20ab10ab00aae0aad116b116a0aab0aaa0aa80aa40aa307ff0aa107fd07fe0a9d0a9e0a9b0a9a0a990a960a950a940a900a8f0a8e0a8a0a810a8213230a800a7f0a7e0a7d0a790a7c0a780a730a700a6d0a6f0a6c0a6b0a6a0a680a670a660a650a640a6300930a610a60131f0a5b0a570a560a360a340a310a300a2e0a2d0a210a1e09ed131d09ec131c09ee131b09eb09e909ea09e8113a09e609df09dd09de09dc131a09db09da09d809d609d709d51319113509d409d209d009ce09cf09cc) (by decide +kernel) (by decide +kernel))
def z306 : Cubes := q129xInput
theorem z306Ok : Cover pMidSeven .post 512 z306 :=
  q129xDone.apply (z292Ok.routeTo (v:=q129xLeft) (code:=0x14451444144312db10ab10aa10a910a810a710a610a410a310a210a1109b12d6109312d20619060e1090108f108d108c143a1439108b108a12d012cd108910871082107f107e107a107712c41074142e142d10721071106612bd1063105e1420141f105d12ba105a058f058d0588058605850580105512b31054105314141413104c104b10451044102a12ae1025102413f913f81020053713f40531052b05221018101710161011100d100c100b04f004ed100110000fff0ffe04e60fed04df0fe30fde04d604cd0fd413e813e70fd00fcd04ca13dd04be04bb04ba0fc10fc00fbd0fbc0fbb0fba0fb90fb40fb30fa90fa80fa10fa00f9a0f970f900f8b0f84046b0f8304630f7f0f780462045d045a04590457045604530f6a0f690f680f6704230f660f650f640f5f0f5b0f58041c041b0f510f500f4f0f450f440f3f0f3e0f3a0f390f380f310f300f2c0f2b0f270f260f250f1e0f1a0f190f150f140f130f0c0f0a0f090f050f0413c20efa0ef90ef804060ef30ef20ef10ef00eec0eeb0eea03fd0ee30ee203f30ee00ede0edd13be0ed70ed20ec903f103ed03e903e803e703dc0ec203ce0ec00ebf0ebd0ebc03b60eba0eb90eb80eb70eb40eaf0eae0ead0ea10ea00e9f0e9c0e9b0e970e960e950e8c0e8b0e880e870e830e820e810e780e770e730e720e6e0e6d0e6c0e620e610e600e5d0e5c0e5a0e560e550e540e500e4f0e4e0e4d0e4c0e4b0e470e460e450e420e410e400e370e360e320e310e300e2c0e2b0e270e260e25039913a50e1f038d0e1d0e190e16139d0e0e139703890387037e03750e090e030e000dfe0df90df80dec0deb0de80de70de10de00ddd0ddc0dd90dd80dd10dd00dce0dcd0dcb0dc80dc70dc40dc30dc20dc10dbe0dbd0dbb0db70db60db10db00dad0dac0da60da50da30da20d9f0d9e0d9b13890d970d950d940d9303560d910351034d0d8a0d880d830d820d7f0d7e137f0d770d74034603450d731379033f033e033d033c033303310d610d600d5d0d540d530d4f0d480d470d430d420d410d3d0d3c0d350d340d310d30136c0d2f0d2e0d2d0d290d280d270d230d220d210d200d1f0d1e0d1a0d190d180d150d140d100d0f0d0e0d070d060d050d010d000cff0cfb0cfa0cf90cf50cf40cf30cef0cee0ced0cea136b0ce70ce60ce50ce20ce10ce00cdc0cdb0cda0cd90cd80cd703100ccf0cce0ccd0ccc0cc90cc80cc30cc203080cb90cb802f902f813680cb213660caf0cae0cad0cac0ca7135e0c9f0c9e02f30c9b02f102ef0c9502ec02eb02e802e702df02de0c910c8c0c870c840c7e0c790c780c770c760c720c710c700c6c0c6b0c6a0c640c5e0c5d0c5c0c580c570c560c500c4f0c4e0c4a0c490c480c450c440c400c3f0c3e0c3a0c3913540c350c340c330c310c2d0c2c0c2b0c270c260c25) (by decide +kernel) (by decide +kernel)) (z292Ok.routeTo (v:=q129xRight) (code:=0x0653065206510650064906480647064206410640063d063c063b063a08dc08db12d8109c10951094060a06090601060005ff05fe05fa108e05f905f805f205ee08c908c808c708bf10811080143005c005bf05b305b208ba08b808b708b008af08ae106508ad1062105f12bc105c105912b8058a0573057205710570056f056e055905580554055308a0089e12b21404089608951402102713f51021101e101c051c051b051a05080501050004ff04fe04f71010100f100e100604eb04ec04e50fee0fe504dc04d208930890088f13e6088a13e913e30fc90fc70fc604a804a704a2049c049b048f048e0fc204950488048704810480047f0f9f0f980f920f8904710f880468088113d113d70f790f750f7404610f720f6f044a04470446043f043e042604250424043804200431042d042c0f540f530f52041f041e0f430f410f4e0f4d0f4c041a04190f420f400f3d0f3c0f3b04170f2e0f2d0f2a0f290f2804150f1d0f1c0f180f170f160f030f010eff040e0f070ef60f060ef50f020f000efe04000eed0ee603f8086f086e086d086c08670edf0ed90ed40eca0ec70ec613b10ec303d603d503cb03ca03c103c003db0ebb03b103b00ec10ebe03b903b803b70eb20eb10eb00eac0eab0eaa0ea90ea80ea30ea20e9e0e9d0e9a0e990e980e8e0e8d0e8a0e890e860e850e840e6b0e690e670e7a0e790e5f0e760e750e740e710e530e700e520e6f0e510e6a0e680e660e590e580e570e3c0e3a0e4a0e490e480e3b0e390e350e340e3303a10e280e2203900861085b0e1e08580e170e150e1013980e0c0e0a036e03730e020e080e050e040df70df60df50df40df00def0dee0ded0dea0de90dd70dd50de30de20dcf0ddf0dde0ddb0dc60dda0dc50dd60dd40dbc0dca0dc90db50db30dc00dbf0db90db80db40db20daf0dae0da80da70da40da10da00d96035a0d990d9003540855085313870d8c0d89084d0d850d840d810d760d750d80138003420d6d0d790d780d6f0d6c0329032803230d640d630d5f0d5a0d590d570d560d550d520d510d3b0d390d4b0d4a0d33136d0d490d320d460d450d440d400d260d3f0d250d3e0d240d3a0d380d370d170d160d2c0d2b0d2a0d0d0d0b0d090d1d0d1c0d1b0d130d120d110d0c0d0a0d080d040d030d020cec0ceb0cfe0cfd0cfc0cf80cf70cf60cf20cdf0cf10cde0cf00cdd03110ce90cd20ce80cd10ce40ce30cc70cc5030a0cc60cbe0cbb0cba08450cb708430cb10840083f0cb0083c0cb50cb40cb30c9d0c9c0ca50ca10ca00c940c930c9a0c990c96135802e20c9202ca02c60c830c8d0c7c0c7b0c7a0c8a0c890c880c6f0c860c6e0c820c610c600c5f0c750c740c730c550c530c510c670c660c650c470c460c5b0c5a0c590c540c5213550c4d0c4c0c4b0c320c430c420c410c3d0c3c0c3b) (by decide +kernel) (by decide +kernel))
def z307 : Cubes := (q130xInput.drop 0)
theorem z307Ok : Cover pMidSeven .post 140 z307 :=
  (q130xDone.slice (offset:=0) (m:=140) (by decide +kernel)).apply (z292Ok.routeTo (v:=(q130xLeft.drop 0)) (code:=0x09a609a5099c099507f507f207ee0987098609851134113311321131113007e907e807e1097c112f112e112d112c07da07d50975112b112a11291128112711261125112407c907c211231122112107c01120111f111e111c111b07b707af1119146d111811171116111407a51113079f079e079d146c110f110e110d110a078e078d146b11090785110611051101146910fe075d146507570740130b10f10738073610ec130213010710070f10e910e810e010de06fc06fb06f610dc10d910d810d712f912f8145c145b10ce10cd06c510cc10cb12f212f112f012ef12ee12ed12ec14561455145412ea10c312e6069810c10692069112e512e41450144f144e144d144c12e3144b144a1449066c144710b210b106671446) (by decide +kernel) (by decide +kernel)) (z292Ok.routeTo (v:=(q130xRight.drop 0)) (code:=0x09a809a7099d09990998099407f1098d098c098b098a098909880984098307eb07ea07e50982097b097a07de07dd07dc07d809770970096f07d207d107d007cf07ce07cd07cc07c6096b07c10965096407bf07be07bd07bc07bb07b807b40961096007ae07ab07aa07a907a7095f095c095b1112095a079707960795079407910790095709560951077c077b0779094a0763075f093f09430742093a0939093507370726092f092b1460145f070a070910e50922091b091f12ff10e206e206e106e006dc06db0914091310d4090810d310d206b806b506b406b306b206b106b006ad06ac06ab06aa09040905090308fa08fe12eb10c2068a06890680067f067e067d067c067b067a0679067808ea10b408f308ec08e10654) (by decide +kernel) (by decide +kernel))
def z308 : Cubes := (q142xInput.drop 234)
theorem z308Ok : Cover pMidSeven .post 278 z308 :=
  (q142xDone.slice (offset:=234) (m:=278) (by decide +kernel)).apply (z292Ok.routeTo (v:=(q142xLeft.drop 234)) (code:=0x0e3d0e2f03a203a0039d039c03980e2303970396039113a40e1c0e1b13a20e1a0e140e121253038c124f038b124c038a0388037d0e0703650e010dff0dfc0dfb0df30df10de60dd30dd20dcc0dba035e0d9d035b0d9a0357035503530352034a0d8d0d8b0d870d86123a0d7d13820d7c0d7b034403430341034012310338032b0d6a0d68031f0d670d660d620d5e0d5b03141230122f0d580d500d4e0d4d0d361224030f0cd3030e0cc1030b030703060cbf0305030002ff0cb61367121a0caa0ca90ca80ca40ca30ca202f2135b02f002e402e30c900c8e02c2120e120d0c850c810c800c7f120a12090c6d0c680c630c6211f50bf502b402b302b00bec02af02ac02a702a202a102a00be50be40bde0bd90bd802920bc90bc60bc10bc011dd11dc11db11d711d511d411cb11ca11c2026702650b75026413410b730b6a11ba0b6811b5024a02490b570243024202410b5011af0b4f0b4c0b4311ac11ab0b3c0b3611a60b2b11a411a0119e01fb01ef01ed01ec01e80afc133a133901df0aea01c101c0017c015d015c13300aa5115f115e0a85115c0a8300c811520a7600b70a720a7100a800a511500a5c0a5a0a550a540a4f0a4e0a4b0a4a0a470a460a430a420a400a3e0a3d0a3c0a390a370a350a32006700640a2a114611450a250a220a2011440a1d0a1b0a1a11410a160a150a120a110a100a0c0a0b0a090a070a050a040a0109fe09fc09fa09f909f809f709f409f209f009ef0033003209e309e109e009d91136000f00090008) (by decide +kernel) (by decide +kernel)) (z292Ok.routeTo (v:=(q142xRight.drop 234)) (code:=0x0e3e0e430e3f0e380e2e0e2d0e2a0e290e210e200e240860085f085e085d085c13a313a108570e180e130e1112500e0f0e0d0e0b037c0374035f036a0e0603660dfd0dfa0df20de50de41240123f0daa0dab0da9138a0d9c0d920d980d8f0d8e085608540852085108501386084c084908480d710d700d6e12360d7a0d720d6b032a033703320330032f0d690322031c031b0d65031a031903180d5c03150d4c12250cd5136a0cd00cd60cd40cc00ccb0cca0cc40cbd0cbc0844084208410cab0836083b08330838083712180ca612150c980c9702dd02d602d10c8f02c902c502bc02bb02c10c8b02c002bf0c690c7d02b811f60c020c000bf30bfa0bf90bf70bf60bef0bed0bea0be9082e082c082f0be3082b0bcb02930286027e02760bc40279027811d80bb6026e11cc0b8d11c90b780b760b810b7f082a0829082308220821081f0b670b66081e024b0b590b5802340230022f022402230b410b4502200b370b39021611a511a1119f01fc01f001ee0b020aff081c081d081a0af6081711861185017d117e117d08080aa60a880a870a86115d0a8400cf0a7b0a7a0a770a750a7400ad0a6911510a5d114d0a590a580a530a520a510a500a4d0a4c0a490a480a410a3f0a450a440a3a0a380a3b0a330a2f0a2c0a2b0a290a270a2600560a240a2300510a1f114311420a1c004e0a190a180a170a140a130a0a0a080a0f0a0e0a0d09ff09fd09fb0a030a020a0009f509f309f109f609e709e509e409e2002b00221137001409cd000e) (by decide +kernel) (by decide +kernel))
def z309 : Cubes := (q143xInput.drop 0)
theorem z309Ok : Cover pMidSeven .post 452 z309 :=
  (q143xDone.slice (offset:=0) (m:=452) (by decide +kernel)).apply (z292Ok.routeTo (v:=(q143xLeft.drop 0)) (code:=0x09c3099b099a07ec07e6097d07d9097807d307c807c707ba07b607b507ac07a807a4079c11111110079807930792078c0784078307821107077e077d1104077807770772077111001313076c076a0765076410fc07610760075c0758130f10f9093e07560755075307520751074d074b074910f7074710f6074507440743073e10f3073a10f2073913081307072f072d072c072b10ef072710ee07240723071e071d10eb1306071807170716070c070b07060705070106fd130012fe10e112fd10df06fa06f806f706f506f206f010db10da06e806d706d606d206d110d106cd10d006cc10cf06c906c606c406c306c110ca10c906a9069f069e10c6069b08f812e70697069406930690068510bf0672067012e210bd12e108e9066b12e010ba10b9066a066610af066406630662066110ae065e065810ac064f064e063e063606330630062f12da109f109e109d062a06290628109a062612d5062306220620061d061c061b061a10921091060805f305e905e505e405e005df05de108412c7107c107b05d905d805d605d512c605d205d105d005cf05ce05cd05cc142f107305b105b005a805a7106e106d059e05990598106a059605951068106712be1061106005910590105b141a12b7058e058b058905870584057c1056056d056a05690568105210511050104a1049054f054d054c1041103f103d103c103b103905490548103510340544054310330540053f1030053e053a102e089d102d102c12b110291403102612ab1023102205390538053605340533053212a6052e05250521101a1019101510141013100a100410020ffa0ff80ff60ff50ff30ff20fec0feb0fe80fe70fe604e00fe20fe104d90fda0fd904d50fd80fd704d104d00fd3129f0fd20fcf129b12990fcc04c904c804c713dc13db04c404c104a60fc40fc30fbf0fb70fb50faf0fad0fac0fa70fa60fa30fa20f9e0f9d0f940f9304740f8f0f8e0470046f0f870f8604670f820f810f8013d6128a0f7e0f7d0f7b12880f7712860f7304600f70045e0f6d045c0458045504540450044f044b044804450f620f600f5e0f5c0f590f550f4b0f470f460f370f360f350f210f200f1f04110f120f110f10040d0efd0efc0efb040804050404040103ff03fc0ee703f903f703f60ee1127912780edc0edb0ed60ed50ed00ecd127003f2126f03f013ae03ef03ee03ec03e403e303c803c703be03bd0eb60eb30ea70e910e900e8f0e800e7f0e7e0e650e640e6303ac03a7) (by decide +kernel) (by decide +kernel)) (z292Ok.routeTo (v:=(q143xRight.drop 0)) (code:=0x09c5099f099e07ed07e7097f07db0979096e07cb07ca111d07b9111a07ad111507a61316079b079a0799110c110b078f09501108131507810780077f077a1103110207760775094b094910ff131107670766076210fd10fb075e10fa094109400942146810f814671466130e0750074f074e074c074a0748074610f510f4073f093b09340933130c0936130a10f007330730072e072a07290728072510ed072207210930092e10ea13041303070e070d10e710e6070409250924092310e409210920091e12fb12fa12fc10dd06f106eb06ea06e906da10d606d506d4091010d5090a12f70909090712f512f406c806c206b706b610c806a210c70906090008ff10c408f912e912e810c0068b06810673067108f508f408f208f110be08ef08ee08ed10b310bb08e310b812df10b610b512de10b010ad065706560655063f10a50637063110a008da08d908e008dd08d208d108d008cf12d908cc12d312d706271098109706251096060d060c060b05fb05ef05e8108805e31086108508ca107d08bd08c408c308c212c8108308be05d705d41079107805d31076107508bc05bb05b505b405aa05a91070106f05a1059a106b106c0597106908b408bb08b908b608b512bf106408a908b108a6059212bb105812b912b41057057b057a0579057505740560055f055e104f104e0550054e104d10421040103e104810471046054a1043103a10380547103710360542103210310541053b08a508a408a308a208a1102f089f089c12ac08980897102812af12ad0535101d12aa12a9101f0526101b05190518050b050a05091012100510030ffb0ff90ff71009100810070ffd0ffc0ff40ff10ff00fef0fea0fe90fe40fe00fdf0fdd0fdc0fdb0fd60fd50892088b0891088c0fce129a08870fd1129c0fc8088608850fcb0fca04b404ae04ad0fc50fb80fb60fb00fae0fbe0fb20fb10fab0faa0fa50fa40f9c0f9b0f990f960f950f910f8a0f8d0f8c0f850883088208780880128b087d087c128c08790872087313d50f7c128912870f7a12810f71045f0f6e0f6c12830f6b0452044e0f630f61043304320f5a042e0f5d0f570f560f4a0f490f480f340f330f320f2f0f240f230f220f1b0f0f0f0e0f0d0f0b0f080ef40ef70ee90eef0eee0ee80ee50ee40870086b086a086908680863086213bf12770ed80ed30ed10ecf0ece0ecc0ecb0ec80ec50ec403c903e203bf03dd03c203ba0eb50ea60ea50ea40e940e930e920e7d0e7c0e7b0e5b0e44) (by decide +kernel) (by decide +kernel))
def z310 : Cubes := z293.append 175 z294
theorem z310Ok : Cover pMidSeven .post 431 z310 :=
  z293Ok.append z294Ok
def z311 : Cubes := z295.append 256 z296
theorem z311Ok : Cover pMidSeven .post 512 z311 :=
  z295Ok.append z296Ok
def z312 : Cubes := z297.append 256 z298
theorem z312Ok : Cover pMidSeven .post 453 z312 :=
  z297Ok.append z298Ok
def z313 : Cubes := z299.append 93 z300
theorem z313Ok : Cover pMidSeven .post 349 z313 :=
  z299Ok.append z300Ok
def z314 : Cubes := z301.append 80 z302
theorem z314Ok : Cover pMidSeven .post 132 z314 :=
  z301Ok.append z302Ok
def z315 : Cubes := z303.append 512 z304
theorem z315Ok : Cover pMidSeven .post 877 z315 :=
  z303Ok.append z304Ok
def z316 : Cubes := z305.append 304 z306
theorem z316Ok : Cover pMidSeven .post 816 z316 :=
  z305Ok.append z306Ok
def z317 : Cubes := z307.append 140 z308
theorem z317Ok : Cover pMidSeven .post 418 z317 :=
  z307Ok.append z308Ok
def z318 : Cubes := z310.append 431 z311
theorem z318Ok : Cover pMidSeven .post 943 z318 :=
  z310Ok.append z311Ok
def z319 : Cubes := z312.append 453 z313
theorem z319Ok : Cover pMidSeven .post 802 z319 :=
  z312Ok.append z313Ok
def z320 : Cubes := z314.append 132 z315
theorem z320Ok : Cover pMidSeven .post 1009 z320 :=
  z314Ok.append z315Ok
def z321 : Cubes := z316.append 816 z317
theorem z321Ok : Cover pMidSeven .post 1234 z321 :=
  z316Ok.append z317Ok
def z322 : Cubes := z318.append 943 z319
theorem z322Ok : Cover pMidSeven .post 1745 z322 :=
  z318Ok.append z319Ok
def z323 : Cubes := z320.append 1009 z321
theorem z323Ok : Cover pMidSeven .post 2243 z323 :=
  z320Ok.append z321Ok
def z324 : Cubes := z322.append 1745 z323
theorem z324Ok : Cover pMidSeven .post 3988 z324 :=
  z322Ok.append z323Ok
def z325 : Cubes := z324.append 3988 z309
theorem z325Ok : Cover pMidSeven .post 4440 z325 :=
  z324Ok.append z309Ok
def z326 : Cubes := (q63xInput.drop 197)
theorem z326Ok : Cover pMidSeven .post 59 z326 :=
  (q63xDone.slice (a:=197) (m:=59) (by decide +kernel)).cover
def z327 : Cubes := q64xInput
theorem z327Ok : Cover pMidSeven .post 256 z327 :=
  q64xDone.cover
def z328 : Cubes := q65xInput
theorem z328Ok : Cover pMidSeven .post 256 z328 :=
  q65xDone.cover
def z329 : Cubes := (q66xInput.drop 0)
theorem z329Ok : Cover pMidSeven .post 92 z329 :=
  (q66xDone.slice (a:=0) (m:=92) (by decide +kernel)).cover
def z330 : Cubes := (q82xInput.drop 80)
theorem z330Ok : Cover pMidSeven .post 176 z330 :=
  (q82xDone.slice (a:=80) (m:=176) (by decide +kernel)).cover
def z331 : Cubes := q83xInput
theorem z331Ok : Cover pMidSeven .post 256 z331 :=
  q83xDone.cover
def z332 : Cubes := (q84xInput.drop 0)
theorem z332Ok : Cover pMidSeven .post 17 z332 :=
  (q84xDone.slice (a:=0) (m:=17) (by decide +kernel)).cover
def z333 : Cubes := (q115xInput.drop 365)
theorem z333Ok : Cover pMidSeven .post 147 z333 :=
  (q115xDone.slice (offset:=365) (m:=147) (by decide +kernel)).apply (z325Ok.routeTo (v:=(q115xLeft.drop 365)) (code:=0x015f015d01570155079201530150014e014b0149014601430141013e013a0137057c057a0130012e012c012a012801260124012201200ec7076901180b040b010115011301110ec50aff010d010b01090ec20afc0761010601040102010000fe00fc00fa00f500f300f100ed00ea00e800e5057700e000d900d600d400d00ebd00cd0ebb0ae900cb00c900c70eb90eb700c20eb50eb30eb1074e00c0074c00be00bb00b200aa057400a400a100a0009f009d0743009a0096009400910ea50ea2073c008b008900880e9f0e9c0086008400800e9a0e970e95007c00640062005e00560054004e004c004a00470e850046004300410e8407290728003f0ad00036003400320030002d002b002900280025001e00190017001500130011000c0009000600020000) (by decide +kernel) (by decide +kernel)) (z325Ok.routeTo (v:=(q115xRight.drop 365)) (code:=0x0160015e01580156015401850151014f014c014a014701440142013f013b0138057d01320131012f012d012b01290127012501230121011d076a0119076607650116011401120ec60764010e010c010a0ec307630762010701050103013900ff00fd00fb013600f400f200ee00eb00e900e6057800e100da00d700d500d10aec00ce0ebc0aea00cc00ca00c80eba0eb800c30eb60eb40eb2074f00c1074d00bf00bc00b300ab057500df00a2074500db009e0744009b0097009500cf0ea60ea30ea1008c008a00c60ea00e9d0087008500810e9b0e980e96007d00650063005f005700a8004f004d004b00480e9e072b004400420e99073b073a00400e810037003500330031002e002c00610060005d0055001a0018001600140012000d000a000700030001) (by decide +kernel) (by decide +kernel))
def z334 : Cubes := (q116xInput.drop 0)
theorem z334Ok : Cover pMidSeven .post 320 z334 :=
  (q116xDone.slice (offset:=0) (m:=320) (by decide +kernel)).apply (z325Ok.routeTo (v:=(q116xLeft.drop 0)) (code:=0x071e071c07170713070306f406f20ab506e60564055c06d10e760e740e730e7111540e6e11530aa60e6c05590aa405560e6b0e650551054f06bf06be0aa00a9d054506b50a9a0a980535053306aa06a806a40529069f069d0a93068d0a8e05060682067c0a86113204fa04ee06771127066f04e404d1066b06670665066404ce0a7804be04bc04b10660065a06570e2804ac04a704a4049d04970656065204900489048704850481047f0e1b047a04780471046f06450641063e0e190637046c0e120e100e0e0e0c0e0a0450044e044804430631062a0e010dff0dfd0dfa0df8042c042704230622061d0422041304110df20df00dee04090407040003fb03f403ee06150a1703e803db03d903d70dd803d203d003cb03c903c703c203bc03b5060a060603ac0dc903a7039b03970391038b05f60dc11073037b037903770db20370036e036903670365035a0355034e034705ec05e80da80341099d099a03220320031a03130310030905e10d8b100e02f202e805d402d202cd02c305c90d2909030902090008ff02b902b802b602b508fc02b202a902a702a305c20cd4029705b705b40f490f4208ae0c3a028c0285027e05b20f3505aa0f250f1f08830bf80be80be6026e026c02680261025f025b05a705a50f020eff0bad0efd0ba30853024c02460244059b059a0237023502330eea0b7e022c0ee60ee40b7608240ee10ede0b600b5d08110226021a02170212021005970591058f0ed207f3020301ff01fd01fc07ef01f901f601f401f301f207e801ef01ee01ea01e701e501e301df01d801c801c301bc0ecf01b701ae01ac01a301a1019b019901960190018901830181017e058407b005810176017401720170016e016c0b1c0168016601640161) (by decide +kernel) (by decide +kernel)) (z325Ok.routeTo (v:=(q116xRight.drop 0)) (code:=0x0720071d071f07140704070206f306f706e70565055d06d20e7a0e750e790e720e780e770e6d055b0aa5055a0558055711520aa20552055011500aa10e640a9e054606b60a9b05440536053406ab06a90a96052a06a7069e0e47068e0e3b05180683067d113404fd04fb04ef067b0e32067004e504d20a7c0a80066604cf04e60e2e04bf04bd04b20661065b06580e2904ad04a804a5049e0498065c0a6b049104a6048804a3049c04800e1c047b04790472047006460642063f0e1a0638048f0e130e110e0f0e0d0e0b0451044f044904440632062b0e020e000dfe0dfb0df9042d04280424062e061e043b041404120dfc0df10def040a04080401042603f503ef061603ec03e903dc03da03d80dd903d303d103cc03ca03c803c303bd03b6060b060703ad0dca03a8039c03980392038c05f70dc2108903a6037a03780db303a1036f039d03680366035b0356034f034805ed05e90da903420361035d03230321031b03140311030a05e20d8c100f02f302e905d502d302ce02c405ca0fb7093702d902bc093302ba02cf02b702c702b402b302aa02a802a405c30f81029805b805b50f4a0c43028f08ad028d0286027f05b30f3605ab0f260f200c0208810be90be7027c026d027a02620260025c05a805a60f030f0008560efe0ba40b9e024d02470245059c05a20252023602340f040831022d082c0ee50b770b750ee20edf0b610b5e08120227021b0218024102110598059205900ed307f40830020001fe07f0082b082a01f701f507ea07e9082201f00820081d01e807dc07d601e001d9021601c401bd0ed001b801af01ad01a401a2019c019a01970191018a01840182017f0b2907b1058201b50175017301ab016f016d0b1d01a0016701650198) (by decide +kernel) (by decide +kernel))
def z335 : Cubes := (q130xInput.drop 140)
theorem z335Ok : Cover pMidSeven .post 372 z335 :=
  (q130xDone.slice (offset:=140) (m:=372) (by decide +kernel)).apply (z325Ok.routeTo (v:=(q130xLeft.drop 140)) (code:=0x034c034a104d0346104c104b104a104909bd1043104209b910411040103f103d0da509b11038033e033d033c09af1037103609ae033609a809a709a61035103410330330102c102b102a10291028102710261025032a102109931020101f0319101b101a0990030f03060305098c1017101610150d87100d0985100c09840983097e097d100b097c100a100910031002100110000fff0ffc0ffb0ff70ff50ff402f80ff302f102ed0ff209650ff109640ff009630fe8095d0fe6095b0fe50fe4095a0fe209580fdc09540fdb0fda095309520fd70fd60fd40fd309420fd20fd109400fcd0fcc0fcb0fc60fc50fc40fc30fc002db0fbf0fbb0fba0fb902d102c209300fb60fb50fb4092e0fb30fb20fae0fac09250fab0faa0fa909240fa809230fa4091809170fa209160fa10fa00f9e0f9d0f9c0f980f970f960f900f8f0f8b0f8a0f8902a608f808f70f820f7c0f7b0f7a08ec0f7908e80f7808e708e40f7308e20f720f700f6f0f6a0f670f660f64029c0f620f610f6008d70f5f08d608cf08ce0f570c8d0f560f5508c708c602920f540f4e0f4d0f4c0f4b08be08bd0f4808b808b708b60f440f400f3e0f3a0f390f38028908a10f32089e0f300f2f0f2e089a0f2d0f2c089902770276088e08880f240f210f1d0f1c0f1b0f180f130f110f100f0f0870086f0f0b0f0a0f09025702560f070f050ef802430ef608480ef20ef10ef00eef0240023f083a0ee90ee70ed90225022402230219020f0ed6080a0809080208010209020101d701d601d501cc01cb01ca01c501c201c101c001be07c801a801a5019e0194018007b5016b016a016901630162015c015b01590152014d01450140013d013c0108010100f800f700ef00ec00e40eae0ead0eab00b900b800b700b600b500b100af00ad00ac0093073d008e0e910e900e8f007a007900780e8b0e8a0e890076007500740ae000710070006f006e006d006c006800670066005b005a00490045003e003d003b00390038002f002a00270026002400230022000f000e000b) (by decide +kernel) (by decide +kernel)) (z325Ok.routeTo (v:=(q130xRight.drop 140)) (code:=0x0350034d104e034b05f305f205f105f005f405eb05ea10481047104609bc104409ba103c103b034409b5103a09b409b309b21039033a09ad09ac033709ab09aa09a9033309a0099f103210311030102f102e102d032d1024102309961022031e101e101d101c03120308030705e505e4098d1018098a0989101209881011101003020301098209810980097f100810071006100510040ffe0ffd0ffa0ff90ff802fb0ff602f602ef05df05de05dc05db05da05d905d305d209600fed0fec0feb095f0d6d0fe90fe10fe00fdf09560fde0fdd094d094c094b0fd90fd8094609450fd50fd00fcf0fce0fca0fc90fc80fc70fc102dc0fc20fbe0fbd0fbc02d702c50fb805cf05ce05cd05cc093105cb092c092a0fb1092909280fb009270faf092609210fa70fa60920091f0fa50fa30f9f090b090a0f9b0f9a0f990f930f920f8d0f8c0f8e02af0f880f860f850f8008f40f7f0f7e08f008ef08ee08ed0f770f760f750f740f7108df0f6b0f680f690f65029d0f6305bf05bd05bc05ba05b90f5e08d308d20f5c0f5b08ca0f5a0f590f5808cb0f530f520f5108c002900f500f4f0f4708ba0f460f450f410f3f08af0f3c0f3b028a0f3708a305ae08a205ac0f34089f0f33089d0f3108950f2b0f2a0f290f280f270f1e0f230f220f190f140f120f160f150f0c0f0e0f0d05a3086b025a08660f080f060ef90249059f0ef70ef50ef40ef305990eee0eed0eec0eeb0ee80eda08130edc0edb080c021c0ed805940ed70ed50ed4020e02040ed107d407d307ce07cd07cc01d101cf01ce01cd01c9058907bb07ba07b907b801880ece0b21079e0b1f079c0b1b079a0799079607940b1707900148078f078e0ec4076000f90ec10ec000f605790eb00eaf0eac00bd074a00ba07480eaa00b40ea90ae40ae3074207410ea40e940e930e920739007f007e0e8e0e8d0e8c07380737007b0e88073607350730007300770072006b006a00690e870e86072d072c0e83072a07270e82072607250e800ac70ac60e7f0e7e0724001007230722) (by decide +kernel) (by decide +kernel))
def z336 : Cubes := (q131xInput.drop 0)
theorem z336Ok : Cover pMidSeven .post 383 z336 :=
  (q131xDone.slice (offset:=0) (m:=383) (by decide +kernel)).apply (z325Ok.routeTo (v:=(q131xLeft.drop 0)) (code:=0x115705720abb0aba0ab90ab80ab70ab60ab4056705660ab10ab00aaf115611550aad0aac0aab0aaa06d30e700e6f0aa305550e66115106c006b7054b054a05490e5a054306ae0e570e560e5005370e4e0e4d06a00a950a94069605160515068f05120a8d0a8c113d0a8a050e050d0a880a8704ff04fe067e0e36113304fc0a8404ed06730e3304eb04ea04e911241123112204dc111b111a11190a7e0e31111804d404d30a7d04d011170a7b1116111511120a79110d110c110b110a11090e2c0a751108110704b404b30a7404b00a73065d11050a720a70110411020a6e04ab110111000e270e2610ff10fe0a6d10fd04990a6c10fc10fb0a6a10f910f810f704960e230a6910f304940a6610f20493049210f10a650a64048610f010ef10ee048404830e1f0e1e0e1d047e10ed10ec0a5d10eb10ea047404730a5c0a5b0a5a0a580a5510e9046e10e60a5310e5046d0a5210e410e2046a0465046410e110e00a500a4f04630462046104600e1410df10de045b045a045904540453045210dd044d0a4810dc10db044704460a4704420a460a450a4410d910d80a4304410a4210d410d30440043f043e043d10d20a3e0438043710d1043204310430042f042b0a3a10cc061c0df710cb0a380a3510c710c610c40a3110c3042104200a2d0a2c041804170416041510bc10bb040b0a2b0a2a0a290a2803ff0a2710b803fa03f910b610b503f203f103ed10b410b30a2210b20a1d10b10a1b10b010af10a90a1603ea03e703e60a120a1110a310a210a10a100a0f0a0e03cf0a0c0a0b10a00a050a04109f0a030a0203c003bf0a00109c109b109a03bb03ba03b409fd109909fc09fb1096109103b3109003b2108a0dcb03ae09fa09f909f809f709f6108803a503a41087108603a0039f1085108409ec09eb039a09e81081107e09e60396107d107c0390038a09e309e2107810771072106e106d03860385038209da09d90380106b106a09d410691068106709d3036d09cc09cb10661065106409ca09c909c8105f105b105a1059035f10581057105609c210550354035310511050104f) (by decide +kernel) (by decide +kernel)) (z325Ok.routeTo (v:=(q131xRight.drop 0)) (code:=0x06fd06f506ee06ed06ec06eb06ea06e906e80569056806e106e006df06d806d706d606d5055f055e06d406cd06cc06c706c50554055306c206ba054e054d054c0548054706af06ad06ac053d053806a606a506a1052c052b0697051a05190691068a06890688068c068b0687068605050504050305020681068506840680067f04f0067a067404ec0672067111261125112804e004df04de04dd04db04da04d904d804d704d604d5066e066a06690668066d066c04c804c704c604c204c104c004bb04ba04b904b804b704b604b5065f065e066306620a710659110611030a6f04af04ae04aa04a904a204a104a0049f049b049a06510650064f065506540653064e064d064c10fa0e2210f60a68064b064a0a6710f510f40495048e048d048c048b048a0a630a620a6104820a600a5f047d047c0a5e047704760475064806490647064406430a590a57063d063c0640063b063a0a5606390a5410e810e7046b0a5110e304690468046704660a4e0a4d045f045e045d045c0458045704560a4c04550a4b0a4a0a49044c044b044a04450636063506340630062f0633062d062c10da10d70e0610d60a4110d5043c0a40043a04390a3f0436043504340433042e06260629062706210620061f0625062410ce061b10ca10c90a330df310c110c010be041e041d0a2f0a2e041c0410040f040e040d040c0404040310b903fd03fc0a2610b703f703f603f30619061806170614061106100a210a20060e0a1c10ae10ac03eb10a80a1810aa0a140a1303e303e203e103e003d603d503d40a0d03ce03cd0a080a070a0603c603c503c40a01109e109d03c103be03b7060c0609060806050604060310951094109310981097108e108d108c108b03b003af09f503aa03a909f409f303a303a209f009ef09ee09ed039e09ea09e91083108203991080107f0394038d05fe05fd05fc05fb05f909e009df0389107109dc10700387106f09d809d7106c037f09d609d5037c03740373037209d209d109d009cf09ce09cd09c61063106209c5036010611060105e105d105c03590358105410531052) (by decide +kernel) (by decide +kernel))
def z337 : Cubes := (q143xInput.drop 452)
theorem z337Ok : Cover pMidSeven .post 60 z337 :=
  (q143xDone.slice (offset:=452) (m:=60) (by decide +kernel)).apply (z325Ok.routeTo (v:=(q143xLeft.drop 452)) (code:=0x0af4075c00e20af2075a0aef00dc0aee0aed075807570756075500d20aeb0752075107500ae80ae60ae500b000a900a7074600a300980ea70740073e0090008d0ae10082073307310ade0add0adb0ad90ad70ad5005c0053005200500ad30ad1003a0ace0acc0aca0ac80ac40ac2001d001c001b00080004) (by decide +kernel) (by decide +kernel)) (z325Ok.routeTo (v:=(q143xRight.drop 452)) (code:=0x0af5075d00e30af3075b00de00dd0af10af0075900d80ebf0ebe00d30754075300c500c4074b0ae70749074700ae057600a600a5009c0ea80099073f0092008f0ae20083073407320adf072f0adc0ada0ad80ad6072e0059005800510ad40ad2003c0acf0acd0acb0ac90ac50ac300210020001f07210005) (by decide +kernel) (by decide +kernel))
def z338 : Cubes := q144xInput
theorem z338Ok : Cover pMidSeven .post 512 z338 :=
  q144xDone.apply (z325Ok.routeTo (v:=q144xLeft) (code:=0x0cf60cf00cee0cec0ceb0cea0ce909010f940ce80ce70ce60ce00cdf0cde0cdd0cdc02bb08fe0cd902b108fb02ad02ac02ab02a505c50f870f840cd50f8308f608f50cd10cd00ccf0cce0ccd08e90ccc08e608e508e308e108e00cc10cc00cbf0cbe0cbb0cba0cb50cb30cb20cb10cb00f6d0caf0cae0ca70ca60ca50ca408de0ca30ca208dd0c9e02a10c9c02a0029f08da029b029a0299029502940c9908d80c980f5d08d10c930c9208d00c910c8e08cd08c908c80c8802930c8708c508c40c860c850c8408bf0c7e0c7d0c7c0c7b0c7a0c770c760c730c6d0c6b0c690c680c670c6608b40c650c640c630c620c610c570c560c550c540c530c520c510c5008b10c4f0c4e0c4d0c480c460c440c410c3f08b00c3e0c3d0c3908ab08a90c3802880287028302820281028008a508a4027b02790c340c330c310c300c2e0c2a089b0c290c280c2708980c2608930892089108900278088f0c1f088d088c0c1d0c1c0887088602720c1a08850c130c110c100c0f0c0e0c0d0c0c0c0b0c0a0bfe0bfd0bfc0bfb0bfa0bf908820bf70bf60bf50bf00bee0bec0bea0be50be40be30bdf0bde0bdd087c0f1a087b0f170bd70bd60879087802710877087508740bd1026b026a0269026502640263025e025d0bd00bcd0bcc0bcb0bca0bc50bc40bc30bc20bc10bc00bbf08640863025902580862085f085e0253085d085c0bbc0bb70bb608590bb508580bb408570bb00bae0bab0ba90ba80ba708550ba00efc08520b9a0efb0b980b970b96084d084c02510250024f024e024b024a02420b95084908470b9408440b8d0b8c0843084208410b8b0b8a083e083d0b82083c083b0b81083908380b800835023a023808340b7f08330232082f082e082d022e0b7b0b7a08280826022a0b740b730ee00b710b700b6b0b6a081b081a0b6908190b680b650b5f0b5c0b5b0edd0b5a0b590815080d022902280222022102200215021402130b580b570b5608080b4f080408030b4e0b4d0b4c0b4b0b4a07fe07fd020c020b020a0208020707f807f70206020507f607f101fb01fa07eb01f10b4507e707e601e90b4107e107e007df07dd01e60b400b3f07da07d707d501e107d207d107d001db01da01d401d301d201c601bf07cb07ca0b3a0b3907c90b380b3707c307c201bb01ba0b3307c10b3201b607be0b2f01b407bd01b201b001aa01a6019f0193018f018e018b0187018607b607b407b307af017d07ae07ad07ac0b280b270b260179017801770b2207a807a707a607a507a4017107a1079f0b1e079b0b190795015a0b180791078d0b150b140b1301340133078807870b100786078507840781077f077d0b0d0b0c0b0b0779077807770b070ecc0ecb0772077107700ec8076f076e011c011b076807670b060b0301170b00010f0afd0afa0af80af600f000e7) (by decide +kernel) (by decide +kernel)) (z325Ok.routeTo (v:=q144xRight) (code:=0x09060cf10cef0ced0cfa0cf90cf80f950cf50cf40cf30cf20ce50ce40ce30ce20ce102bd0f910cda08fd0cdb02b008fa0cd802ae05c805c705c60cd705c408f90cd60cd30cd208f30f7d08f208f108eb08ea0ccb0cca0cc90cc80cc70cc60cc50cc40cc30cc20cb60cb40cbd0cbc0f6e0cb90cb80cb70cad0cac0cab0caa0f6c0ca90ca80ca00c9f0c9d0ca102a208dc0c9b029e08db0c9a029608d905c105c005be05bb0c970c9608d50c9508d40c9405b60c900c8f08cc0c8c0c8b0c8a0c8908c308c208c102910c8308bc0c8208bb0c810c800c7f08b90c6e0c6c0c6a0c790c7808b50c750c740c720c710c700c6f0c600c5f0c5e0c5d0c5c0c5b08b30f4308b20c5a0c590c580c490c470c450c420c400c4c0c4b0c4a0c3c0c3b0f3d08ac028e08aa028b08a808a708a60c370c360284027d0c3505b105b005af05ad0c320c2f08a0089c0c2d0c2c0c2b08970c250c2408960c230c2208940c210c20088b088a02750274027308890c1e08840c120c1b0c190c180c170c160c150c140c090c080c070c060c050c040c030c010c000bff0bf10bef0bed0beb0bf40bf30bf20880087f087e0be20be10be0087d0bdc0bdb0bda0bd9087a0bd80bd50bd40bd3027008760bd2026f087308720267026605a90bcf05a408710bce086e0bc9086d086c0bc80bc70bc6086a086908680867086508600255025408610bbe0bbd0bbb0bba085b085a0f010bb90bb80bb10baf0bac0baa0bb30bb20ba60ba50ba20ba10b9f08540b9d0b9c0b9b0b990efa08510850084f084e084b084a024805a105a0059e059d0b9308460b9208450b910b900b8f0b8e0b890b8808400b870b860b850b840b83083f023c023b0239023e0837023d0836083202310230022f0b7d0b7c08290827022b08230b790b7808250ee30b7208210b6f081f0b6e0b6d0b6c081e081c0b670b660b640b630b6208180817081608140810080f080e021f021e021d05960595080b059308070b55080608050b540b53058e0b520b510b5007fb07fa07f9020d080007ff0b4907fc0b480b4707f5020207f207ec01f80b4607ee07ed01ed0b4407e507e407e301ec01eb0b430b4207e207de07db01e40b3e07d907d801e201de07cf01dd01dc01d001c7058d0b3d058c058b058a0b3c0b3b0b350b3407c707c607c507c40b3601b90b310b3007c007bf01b301b107bc01a901a7019d07b701950192018d018c058805870586058305850b2e0b2d0b2c0b2b0b2a07b2017c017b017a07ab07aa07a90b250b240b2307a307a207a00b20079d0b1a079807970ecd07930b160580057f057e0135057b078c078b0b120b11078a078907820780077e07830b0f0b0e077c077b077a0b0a0b090b080776077507740eca0ec90773011f011e076d076c076b0b05011a0b0201100afe0afb0af90af7075f075e) (by decide +kernel) (by decide +kernel))
def z339 : Cubes := (q145xInput.drop 0)
theorem z339Ok : Cover pMidSeven .post 426 z339 :=
  (q145xDone.slice (offset:=0) (m:=426) (by decide +kernel)).apply (z325Ok.routeTo (v:=(q145xLeft.drop 0)) (code:=0x0719071807150711070e070d070a07090706070506fe0ac10ac006fc06f906f8057105700abe0abd0abc056c056b056a06e306e20e7d0e7c0561056006db06da06d90e7b0aa90aa80aa706c906c806c40e680e6706c10a9f06b906b80e610e600e5f0e5b114e114d0a9c06b106b00e580540053f053e114c0e520e51053a05390a970e4f053205310e4b0e4a052e052d0e48114706980e460e450a9205280527114511441143052305220521114211410e3f051d051c051b05170a910a90051306900a8f113e05110510050f0e390e3811390509050805070a891136113505001130112f04f704f6112d112c04f304f204f10a830a820a81112a112904e304e204e1111e111d111c0e2f04ca04c90e2d1110110f110e04c504c404c30e2a0e210e200e160e150e070e050e03042a042904250a3b10cd10c80df60df410c2041f0a30041b041a041910ba04050dea0de90de803fe0de60de403f803f00a230a1e10ad0a1a0de10de010a710a603e50a150dde03df03de03dd0ddb0dda0dd60a0a0a090dd203b903b80dce0dcd0dcc03b103ab09f209f10395038f038e107b09e4107a10760dc30dc00dbf107409de03880dbb09db0dba0db9038403830381037603750db60db4036c0364036309c40daf0dae035e035c03520351034909be10450daa09b80da70da609b703430da20340033f09b0033b0335033409a509a40d9e032f032e099e099c0d9a0d980d970d9609990d940d930329032803250324099509940d90031f0318031703160991030d030c030b098e1019098b0d8a1014101309860d860d84030002ff097709760d800d7f0d7c0d7b09750d7a0d7909720971096d0d760d75096c02fd02fc02f909690d7302f702f409670d7002f002ec02eb02ea09610fef0fea095e0d6c095c0fe70fe30d6b02e702e6095502e502e402e3094a094909480d620d6109470d5d09440d5b0d580d570d560941093f0d550d540d4c0d4b093c0d4a0d490d48093b093a0d470d400d3f0d3e0d3d0d3c02df02de09380d360d340d330d320d3102da02d8093502d502d40d2e02d002ca02c902c802c60d2b0d2a092f092d0d250fad0d24091e091d02bf091c091b091a02be0d180d170d1609130d1509120d140d130d120d1109090d0d0d0c0d0b0d0a0d090d080d07090809050cff0cfe0cfd0cfc0cfb09040cf7) (by decide +kernel) (by decide +kernel)) (z325Ok.routeTo (v:=(q145xRight.drop 0)) (code:=0x071b071a071607120710070f070c070b070807070701070006ff0abf06fb06fa06f6057306f106f006ef056f056e056d06e506e40ab30ab20563056206de06dd06dc0aae06d006cf06ce06cb06ca06c60e6a0e6906c306bd06bc06bb0e630e62114f0e5e0e5d0e5c06b406b306b20e59054205410a990e550e540e53053c053b114b114a06a306a20e4c11490530052f11480e49069c069b069a0699069506940e4411460e430526052505240e420e410e400520051f051e0e3e0e3d11400514069306920e3c0a8b0e3a113f113c113b113a050c050b050a113811370e3705010a85113104f904f80e35112e04f504f40e34112b067906780676067504e804e70a7f11211120111f0e3011140a7a11130a770a76111104cd04cc04cb0e2b0e250e240e180e170e090e080e040a3d0a3c10d010cf062806230a390df50a340a370a3610bf0a3210c510bd04060ded0dec0deb04020de70de50a250a24061a060f061306120de30de20a1f060d0a1910ab0ddf03e410a510a40ddd0ddc0dd70dd50dd40dd309ff09fe0dd10dd00dcf1092108f0dc80dc709e7039309e506010600060205ff0dc60dc50dc405fa05f810790dbe09e10dbd09dd0dbc10750db8037e037d0db70db50371036b036a09c70db10db0036209c3035709c109c005f505ef05ee0dad0dac0dab09bf09bb09b603450da4103e0da3033903380da10da00d9f0332033109a309a209a10d9d0d9c0d9b099b0d990d95032c032b0327099809970d920d910326031d031c09920d8f030e0315098f0d8e05e70d8d05e60d8905e30d8809870d8503040303097b097a097909780d830d820d810d7e0d7d097409730d780d770970096f02fe096e096b096a0d7402fa09680d710d7202f502ee09660d6f05e005dd05d805d70fee0d6e05d60962095909570d6a0d690d680d670d66095102e202e10950094f094e0d650d640d630d600d5f0d5e0d5c09430d5a0d590d530d52093e0d510d500d4f093d0d4e0d4d0d460d450d440d430d4202e009390d410d370d350d3b0d3a0d3902dd09360d3809340d300d2f02d602cb09320d2d02cc05d105d00d2c0d280d27092b0d2602c109220d2302c00d220d210d200d1f0d1e09190d1d0d1c0d1b0d1a0d190915091409110910090f090e090d090c0d100d0f0d0e09070d060d050d040d030d020d010d00) (by decide +kernel) (by decide +kernel))
def z340 : Cubes := z326.append 59 z327
theorem z340Ok : Cover pMidSeven .post 315 z340 :=
  z326Ok.append z327Ok
def z341 : Cubes := z328.append 256 z329
theorem z341Ok : Cover pMidSeven .post 348 z341 :=
  z328Ok.append z329Ok
def z342 : Cubes := z330.append 176 z331
theorem z342Ok : Cover pMidSeven .post 432 z342 :=
  z330Ok.append z331Ok
def z343 : Cubes := z332.append 17 z333
theorem z343Ok : Cover pMidSeven .post 164 z343 :=
  z332Ok.append z333Ok
def z344 : Cubes := z334.append 320 z335
theorem z344Ok : Cover pMidSeven .post 692 z344 :=
  z334Ok.append z335Ok
def z345 : Cubes := z336.append 383 z337
theorem z345Ok : Cover pMidSeven .post 443 z345 :=
  z336Ok.append z337Ok
def z346 : Cubes := z338.append 512 z339
theorem z346Ok : Cover pMidSeven .post 938 z346 :=
  z338Ok.append z339Ok
def z347 : Cubes := z340.append 315 z341
theorem z347Ok : Cover pMidSeven .post 663 z347 :=
  z340Ok.append z341Ok
def z348 : Cubes := z342.append 432 z343
theorem z348Ok : Cover pMidSeven .post 596 z348 :=
  z342Ok.append z343Ok
def z349 : Cubes := z344.append 692 z345
theorem z349Ok : Cover pMidSeven .post 1135 z349 :=
  z344Ok.append z345Ok
def z350 : Cubes := z347.append 663 z348
theorem z350Ok : Cover pMidSeven .post 1259 z350 :=
  z347Ok.append z348Ok
def z351 : Cubes := z349.append 1135 z346
theorem z351Ok : Cover pMidSeven .post 2073 z351 :=
  z349Ok.append z346Ok
def z352 : Cubes := z350.append 1259 z351
theorem z352Ok : Cover pMidSeven .post 3332 z352 :=
  z350Ok.append z351Ok
def z353 : Cubes := (q66xInput.drop 92)
theorem z353Ok : Cover pMidSeven .post 164 z353 :=
  (q66xDone.slice (a:=92) (m:=164) (by decide +kernel)).cover
def z354 : Cubes := (q67xInput.drop 0)
theorem z354Ok : Cover pMidSeven .post 250 z354 :=
  (q67xDone.slice (a:=0) (m:=250) (by decide +kernel)).cover
def z355 : Cubes := (q84xInput.drop 17)
theorem z355Ok : Cover pMidSeven .post 239 z355 :=
  (q84xDone.slice (a:=17) (m:=239) (by decide +kernel)).cover
def z356 : Cubes := q85xInput
theorem z356Ok : Cover pMidSeven .post 256 z356 :=
  q85xDone.cover
def z357 : Cubes := (q86xInput.drop 0)
theorem z357Ok : Cover pMidSeven .post 10 z357 :=
  (q86xDone.slice (a:=0) (m:=10) (by decide +kernel)).cover
def z358 : Cubes := (q97xInput.drop 0)
theorem z358Ok : Cover pMidSeven .post 1 z358 :=
  (q97xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z359 : Cubes := (q116xInput.drop 320)
theorem z359Ok : Cover pMidSeven .post 192 z359 :=
  (q116xDone.slice (offset:=320) (m:=192) (by decide +kernel)).apply (z352Ok.routeTo (v:=(q116xLeft.drop 320)) (code:=0x09df05160511050e09d509d309cf09ce050b09c9050a068909c709c5068609c4050800fd00f800f600f500f309be02aa09bc09b809b609b509b209b009ae050100ec00e700e300e100df00dd09a3099e099b04f409950992098f04e200ca04df066c04dd00c400c100bf00bc00ba00b800b502a302a102a0029e098609840983029d00af0980097e097d097b097a097809770975097409720971096f096e096c09630961095f06690668095d04ba0667095c04b6009d009c066404b4009a0099009604b20091008f02990958029804b0008c0955008a0953008809510086094f0948066106600945065e065c065a007d007909400076049200730071006e048f006c006b00680652064c0936064506430934063f0931005c0058005600550053005200510050004e004d004c004a0049063b0048004700460044063a00420638003f092b0637003d046c0636003a0927046b046a003900380925046709240461002d002900280024002300220021001f001600120010000e0008000400020000) (by decide +kernel) (by decide +kernel)) (z352Ok.routeTo (v:=(q116xRight.drop 320)) (code:=0x09e00a1709dd09d90a0a09d40a060a0309cd0a0009c8069309fd09c6069209fa0683010a010400f7010300f409bf067e09bd09b909b7050609b309b109af050204fe00e800e400e200e000de0678099f099c04f509960993099000cc00cb00c800c700c600c500c200c000bd00bb00b900b609a202a209a102a4099d0985099a04da04f30994097f0991097c098e0979098d0976098c0973098b0970098a096d066e066d066b066a04dc095e00be04db066600b700b400b304b5009b00b200b100b0009500920090029a0959008e0957008d0956008b095404af0952008709500949066209470946065f065d0499007e007a09410089049300740072006f093f006d048d00690653064d093706460644093506400932005d005904950075005404900070048e004f0478006a004b00670654047504880065004509390043063900400651092a003e064b0928003b064706420641046904680933063e0930005b005a002a00570025045e045d062d0020045800130011000f0009000500030001) (by decide +kernel) (by decide +kernel))
def z360 : Cubes := q117xInput
theorem z360Ok : Cover pMidSeven .post 512 z360 :=
  q117xDone.apply (z352Ok.routeTo (v:=q117xLeft) (code:=0x05af01b301b001ad01aa01a501a0031803160315031303110816081508100c50080e080d0c4b0c4a019c019a01990197080201960194059e07fe07fc01920191059d07f907f707f607f4018e018d07f20c40018c0189030507ee07e90185059607dd07d907d7018007d207d005940c3807cd017d017b07cc0c36017907cb01770304030202ff07c907c2058d0c24058907b507b205870c1e0c1c07ab0c1a07a807a5017505840c1807a00172016f0c16016a0582016402f502f202ef07920c11057e0c0b078b078907840c07078307810780077e077d0c020c010bff0bfe0bfc077c077a0bfa0bf907780777077507740bf70bf60bf40bf30bf207720770057b0bf105790bf00bef0bed076e076c0163057805770bec0beb0be901610576015c015b0769015702ed02ea05750574076307610bdf075d075b0bdd0bdb0bd90bd80bd6075607540bd40bd20bd007520bce0bcc0bcb074f0bca0bc80bc705720bc60bc50bc30153014f014d02e607490bbd07410bb80bb50bb40bb20baf07350bab0ba90731072f0ba50ba20b9f072c0b9c0b9a0b9707280b940b920b8f0b8d0b8b0b890721014b0b870b850149056d0144056c056b071c07170b7d07160714071307110b7b0b790b780b76070e070c070b0b750b740b720b7107090b6f07080b6d0b6b0b6a0b680b670b65070707050b640b620b610b5f0b5e0b5c070407020b5b0b590b580b560b550b530b510b500b4e07010b4c0b4b0b490b48070006ff0b460b4506fd013f0b430b410560055f0b40013c013a0139013602d702d506fb055c0b380b3706f60b350b3306f306f10b3106f006ef06ed0b2d0b2b0b2906eb0b270b250b230b210b1f0b1d0b1b0b180b160b140b1206e70b100b0e0b0c0131012f012d02cf0b0b06e20b060b0306de06dc0aff06d806d70afa0af90af706d205580af40af106cc0aef0aec0ae90ae60ae30ae00add0ad70ad40acf0acd06c60ac90ac60ac3012901270124055102c602c10abf0abe06c406c1054f0aba0ab806bf06bd0ab706bb0ab60ab40ab30ab10ab00aae06ba06b80aad0aab06b70aaa06b60aa806b50aa60aa5054d0aa306b40aa106b20aa00a9e0a9d0a9b0a9a0a980a970a950a930a910a900a8e0a8c0a8a0a860a840a810a7f0a7e0a7c06af06ae0a7a0a790a760a740a72011f011d011a011901170115054202c002bc06ac0a6f0a6d0a6b0a690a670a660a640a6206a60a610a600a5e05400a590a580a520a4e0a4c0a4a0a470a450a410a3f0a3d0a3c01130110010e05370a390a360a33069d0a310a2e0a2b069a0a280a25053406980a210a1f0a1c052e0a18052b0a100a0b0a070a040a01069409fe09fb010b010502b40521069002b0068f02ae09f709f609f509f309f209f0068d09ef09ee09ec09eb068b09e709e6051e09e409e2068a0102) (by decide +kernel) (by decide +kernel)) (z352Ok.routeTo (v:=q117xRight) (code:=0x01b501b401b101ae01ab01a601a1031b0317083b031403120817083408110c51082d082a0809082501b6019b01b2019805a101af0195059f081e07fd019301a9019005ab07f80c5607f5018f01a408190c4101a2019f030607ef07ea0186018407de07da07d8018107d307d1017f07cf07ce017e017c05930c37017a0592017803070303030007ca07c3058e07ba058a0c2007b305880c1f07ad07ac07a90c1907a60176017407a207a101730170079d016b0168016502fb02f305800c270791058c0c0c0c23078a07b60c0807b4078207b1077f05860c030c1d0c000c1b0bfd07aa077b0bfb07a7077907a4077605850bf807a30bf50c170773079f07710171057a016e076f079e0bee079c076d016c01620169076b079b0bea01670160015d0166076a015802ee02eb07680be70be307620be0075e075c0bde0bdc0bda07580bd7075707550bd50bd30bd107530bcf0bcd07510750074e0bc9074d0156074c074b0bc401540150014e02e7074a0bbe07420bb90bb6073a0bb30bb00bad0bac0baa073207300ba60ba30ba0072d0b9d072a0b9807290b9507260b9007250b8c0b8a0722014c07200b86014a0146014507430740071d0bb70b7e073b0715073907120bb10b7a0bae0b770734070d0733070a0ba80b730ba70b70072e0b6e0ba40b6c0ba10b690b9e0b66072b07060b9b0b630b990b600b960b5d072707030b930b5a0b910b570b8e0b540b5207240b4f07230b4d0b880b4a056f0b470b8406fe0b830b440147071f0b42013e014306fc013d013b014201370b3f055d0b3c06f906f806f70b3606f50b3406f406f20b320b300b2f06ee0b2e0b2c0b2a06ec0b280b260b240b220b200b1e0b1c0b190b1706e80b130b1106e60b0f0b0d01320130012e02d406e506e30b070b0406df06dd0b0006d90afd0afb06d506d406d306d00af50af206cd0af00aed0aea0ae70ae40ae10ade0ad80ad50ad006c806c706c50ac70ac4012a012801250b0a02c702c20b0505500b0206db06c006da0ab90afe06be0afc06bc06d60ab50af80ab20af60aaf06d106b906cf0aac0af3054e06ce0aa906cb0aa70aee0aa40aeb0aa20ae806b30ae50a9f0ae20a9c0adf0a990adc0a960ad60a920ad30a8f0ace0a8b0acc0a850aca0a800ac80ac50a7b0ac206ad0ac10ac00a750a7301260123011b0122011801160a71054102bd0a7006ab0a6e0a6c0a6a0a6806a80a650a6306a706a506a40a5f0a5b0a5a053f0a530a4f0a4d0a4b06a30a460a420a400a3e06a201140111010f06a106a00a370a34069e0a320a2f0a2c069b0a290a26053505320a2206970a1d0a1a0a190a150a110a0c0a080a050a02069509ff09fc010c010602b70a380a35051f069c02af0a30068e0a2d09f40a2a09f10699068c0a2709ed0a24053309e80a2309e50a2009e30a1e0530) (by decide +kernel) (by decide +kernel))
def z361 : Cubes := (q118xInput.drop 0)
theorem z361Ok : Cover pMidSeven .post 197 z361 :=
  (q118xDone.slice (offset:=0) (m:=197) (by decide +kernel)).apply (z352Ok.routeTo (v:=(q118xLeft.drop 0)) (code:=0x045404520451044e044304400436041c041102920404040203f0028a03e5028403da03d809090907027c03c703c50cdc0cda0903027303b80cd60cd408ff0cd1026b03b503b203ae03ac08fb0ccc08f90ccb0cc902690cc80cc60cc408f802640cc2025f03a303a008f5039d0cc00cbe0cbc025b0cba08f2039b03920cb70cb20caf0cac024d0ca90ca6038d038b038603840ca20ca108e90380037e0ca00c9e0c9d0c9b0c9a0c980c970c9508e5023b0c9408e3023a023808e003740c920c900c8e0c8c0c8a022e037203670c8608d908d6022c0c840c8108d208cf021f0362035e08c90358035608c808c403550c7e0c7c021a0c7b0c790c780c7605e80213020e0350034f034a08b308b10c75034805e308ae02080205020001fd03440343033f08a2033c089c0898089605db0893088f01f201ed033903370336087e0333087d032e087b0c720c7108720871086f086e086c086a086801df01dd01dc01da01d801d401d1032a032805c108510c6f084801c501c305b901c005b801bd03210320082e05b4082801b7) (by decide +kernel) (by decide +kernel)) (z352Ok.routeTo (v:=(q118xRight.drop 0)) (code:=0x0457045604550453045004410437042b041202930410040303f1028b03e6028503e403d90ce30908028603c803c609050cdb0904027403b90cd70cd509000cd2026c03c003b303b703ad09010cd308fa08fe0cca02710cd00cc70cc508fd02650cc3026003a4060408f6039e0cc10cbf0cbd025c0cbb08f303a203930cb80cb30cb00cad024e0caa0ca70396038c039103850cb60cb108ea038e037f0cae0c9f0cab0c9c0ca80c990ca50c9608e6023c0ca408e40248023908e103750c930c910c8f0c8d0c8b022f037303680c8708da08d7022d0c850c8208d308d00220036d08dc08db0366035708d808c503650c830c7d021b0c800c7a08d40c7702140222021e035105e6034b08b408b208b0034908af05e202090206020101fe034505dd034008a3033d089d089901fc01fb0894089001f301ee033a0338033e089e05cf089b05ce087c0892087301e508910870088e086d088c086901f101de01ef01db01d901d501d2032b032908550852084d084901c601c401c201c101bf01be032205b7082f01b9082901b8) (by decide +kernel) (by decide +kernel))
def z362 : Cubes := (q131xInput.drop 383)
theorem z362Ok : Cover pMidSeven .post 129 z362 :=
  (q131xDone.slice (offset:=383) (m:=129) (by decide +kernel)).apply (z352Ok.routeTo (v:=(q131xLeft.drop 383)) (code:=0x09aa04fd00eb09a609a504fa00ea00e909a402a709a004f600dc00db00da00d900d800d700d600d500d400d300d200d104e5098700ce00cd04e300c904e000c300ae00ad00ac00ab00aa00a900a800a700a600a500a400a300a209660965096400a100a0009f04cb009e04c604c104c004be04b904b804b7009800970094009304b100850084094b094a0083008204a804a304a0049f00810080007f007c007b049600780077093c093b048a0487006604850480047f00640063006200610060005f005e04770472046f046e046d0041003c046600370036003500340033003200310030002f002e002c002b0026001d001c001b001a00190018001700150014000c) (by decide +kernel) (by decide +kernel)) (z352Ok.routeTo (v:=(q131xRight.drop 383)) (code:=0x09ab050004ff09a909a809a704fc04fb02a902a802a602a509990998099704f204f104f004ee04ed04ec04eb04ea04e90989098804e804e704e604e104e404de029f0982098104d904d804d704d604d504d404d304d204d104d0096b096a096904cf0968096704ce096204cc04c704c2096004bf04bc04bb095b066504b3095a029c04ae04ad094e094d094c04ac04ab04a904a404a1065b0944065904980943094204970297093e093d048c093a0489048b048604810938092f063d063c0479092e092d092c047604740470047304710929092606350634092306330630062f062e0922092109200460045f0027001e062c045c062b045b091f045a091e0459000d) (by decide +kernel) (by decide +kernel))
def z363 : Cubes := (q132xInput.drop 0)
theorem z363Ok : Cover pMidSeven .post 271 z363 :=
  (q132xDone.slice (offset:=0) (m:=271) (by decide +kernel)).apply (z352Ok.routeTo (v:=(q132xLeft.drop 0)) (code:=0x044d044a0449044604450442043e0434042c06290d030d020d0102960d000cff0cfe0cfd0cfc0cfb0cfa0cf90cf80cf70cf6091d0cf50cf4091c0cf30cf20cf10cf00cef091b091a0919091809170916062309150cee0ced0cec091409130ceb0cea0ce90ce809120911091006210ce70ce60ce50ce40ce2090f090e090d090c090b090a0ce10ce00cdf061e061d061c061b061a061906180617061606150614061302780cde0cdd0906061206110610060f03c203c10cd90902060e060d060c0cd80272060b060a026d06090ccf0cce0ccd06080268026706070606060506030602025e06010600039705ff05fe0cb90cb50cb4024b0ca308ee05fd05fc037905fa023705f508dd0c890c8805f305f208d5035d035c05ef05ee0c7f021d05ec05e905e5020b05e105e005dc03410c7301f601f505cd087a05cc05cb0875087401cc0c6b0c6a0c670c660c650c610c600c5f08180c540c4f0c4e0c490c4803080c3f07eb0c3b059507d40c32058f0c2d07c60c2a0c2607960c130c0f0c0a0be6057302e3074807470bbf0bbc0bbb05670565056205610b3b0b3a0b1506e90b090b0106ca0ad20ad1055505540acb0abd0abc0a8d054a054906b10a830a820a780a7706aa06a90a550a540a510a50053c053b0a440a430a3b0a3a052d052c0a160a0f0a0e0a0d052805270696052509f9052001010100051500ff09de09d809d709d609cc09cb09ca00fe00fc00fb09c000f200f100f000ef00ee00ed09ac) (by decide +kernel) (by decide +kernel)) (z352Ok.routeTo (v:=(q132xRight.drop 0)) (code:=0x044f044c044b044804470444043f0435042d0426042404230422041d0419041804170416041504140413040e040d040c040b040a0409040804070406040503ff03fe03fd03fc03fb03fa03f903f803f703f603f503f403f303f20291029003ee03ed03ec03eb03ea03e903e803e7028d028c03e303e203e103e003df03de03dd03dc03db03d603d503d403d303d203d103d003cf0283028202810280027f027e027d027b03cc03cb03ca03c902770276027503c403c303bf03be03bd03bc03bb03ba03b60270026f026e03b403b103b003af03ab03a603a502660263026203a1039f039c025a039a03990398039503940390038f024c038a038903880387037d037b037602310230036f036e036c0369036a03640363035f03610360035a03590217034c05e4020a020703470346034201f801f7033b0335033203310330032f01cf0c6d0c6c0c69031f0c680c640c630c62031a0c550c530c520c4d0c4c030e030c030b0c3c018301820c330c350c3402fe0c2e0c2c02f90c150c140c0e0be80be402e402e902e80bc20bc10bc0056a0569056805660b3e0b3d0b1a06ea02d20b080adb0ada0ad90557055606c902ca02c90a94054c054b0a890a880a870a7d06b002bf02be0a5d0a5c0a570a56053e053d0a490a4802bb02ba0531052f0a1b0a140a130a12052a05290a09052602b202b109ea09e9051b051a09e109dc09db09da09d209d109d0050909c3067f02ab09bb09ba050509b40504050309ad) (by decide +kernel) (by decide +kernel))
def z364 : Cubes := (q145xInput.drop 426)
theorem z364Ok : Cover pMidSeven .post 86 z364 :=
  (q145xDone.slice (offset:=426) (m:=86) (by decide +kernel)).apply (z352Ok.routeTo (v:=(q145xLeft.drop 426)) (code:=0x071a0b7c0710070f01410140013806fa0b390134013306e4055a06e106e00559012c012b02c806c30abb06c2012105450120011e011c05390112053602b5069f010d01090108010709f80519051805130512050f050c0685068400fa00f9050709c209c1067c067a00e600e504f70676067506720671066f00cf04ca04c804c404bd066304a704a5049d049c049a0657049106550483047e064a06490648047c047a046406310462000a0006) (by decide +kernel) (by decide +kernel)) (z352Ok.routeTo (v:=(q145xRight.drop 426)) (code:=0x02d90b7f0719071805630564055e02d602d30135055b02d102d002ce02cd02cc0553055202cb02c502c402c305480547054605440543053a053802b902b802b6052405230522069102b3051d051c051405170510050d0688068706820681068002ad02ac067d067b067904f904f8067704ef06740673067000d004cd04c904c504c3029b04aa04a604a2049e049b065804940656048404820650064f064e047d047b046506320463000b0007) (by decide +kernel) (by decide +kernel))
def z365 : Cubes := (q146xInput.drop 0)
theorem z365Ok : Cover pMidSeven .post 279 z365 :=
  (q146xDone.slice (offset:=0) (m:=279) (by decide +kernel)).apply (z352Ok.routeTo (v:=(q146xLeft.drop 0)) (code:=0x043c043a043804320430042e04280427062a0421041f041e041a0294062606250624028e062202880287061f027903cd026a03a803a70261025d02580256025502510250024f024a024908ed08ec08eb0246024502440240023f023e023d037a08e205f905f7023605f60233023205f4036b022a022908ce022502240223022105f008ca08c708c6021c03520219021808c008bf08be021508ba08b908b80210020f020d020c08b608b508ab08aa08a708a60203020201ff05de0c74089a089701fa05d8088d01f40887088605d501f005d405d308820881088001eb01e901e801e708790878087701e601e201e101e005ca05c905c808610860085f085c085b085a01d701d605c301d305c2085608540853084f084e0c6e084c01ce01cd01cb05bf08430842084101c801c705bc05bb05ba083e0323083d05b6083a0839083808350833083201bc01bb01ba0827082605ae0c5d0c5c0c5b08220c5a082101ac0c57081d081c01a801a701a305aa05a908140813019e019d080a05a605a505a40c470c4605a30801080007ff05a00c4207fb07fa018b018a01880187059a07f0059907e707e607e507e40598059707df07dc07db07d607d505910c3105900c2b07c507c107c007bd07bc07bb07b907b807b707b007af07ae016d02f4079a07990581079507940c100790078d0c0d078c07880c090c060c050c04057c015a01590766076407600be2075a07590152015105700744073f073e073807370736014802dc02d8071e0b820b810b80071b) (by decide +kernel) (by decide +kernel)) (z352Ok.routeTo (v:=(q146xRight.drop 0)) (code:=0x043d043b043904330431042f042a04290425062804200627041b0295040f04010400028f03ef0289062003d7027a03ce08fc03aa03a908f708f40259025708f102540253025208f008ef038303820381024708e808e702430242024105fb037c0378037705f808df08de0235023403710370022b05f108d102280227022608cd08cc08cb05ed035b0354035305eb05ea08c308c208c1021608bd08bc08bb0212021105e708b7034e034d08ad08ac08a908a8020405df08a508a408a0089f08a1089505da05d901f9088b088a088905d705d6088808850884088301ec01ea05d205d1087f05d00334087601e401e3086b086708660865086408630862085e05c705c605c505c4085d085908580857032d032c05c003270c700850084b084a01d0084708460845084401ca01c905be05bd0840083f032603250324031e031d031c083c0837083605b508310830082c082b05b305b205b105b00c5e0824082305ad08200c590c5805ac081f081b081a03190310030f081205a8080f05a7080c080b08080807080608050804080305a20c450c440c43059c07f3059b07f1030d030a030907ed07ec0c3e0c3d07e807e307e207e107e00c3a0c39030102fd02fc07c807c70c300c2f0c290c2807c407bf0c2507be0c220c21058b058302fa02f802f702f602f102f00798079707930c12057f078f078e078707860785057d015f015e02ec076707650be5075f0be10155057102e502e2074607450bba073d073c056e02e102e002df02de02dd02db02da) (by decide +kernel) (by decide +kernel))
def z366 : Cubes := z353.append 164 z354
theorem z366Ok : Cover pMidSeven .post 414 z366 :=
  z353Ok.append z354Ok
def z367 : Cubes := z355.append 239 z356
theorem z367Ok : Cover pMidSeven .post 495 z367 :=
  z355Ok.append z356Ok
def z368 : Cubes := z357.append 10 z358
theorem z368Ok : Cover pMidSeven .post 11 z368 :=
  z357Ok.append z358Ok
def z369 : Cubes := z359.append 192 z360
theorem z369Ok : Cover pMidSeven .post 704 z369 :=
  z359Ok.append z360Ok
def z370 : Cubes := z361.append 197 z362
theorem z370Ok : Cover pMidSeven .post 326 z370 :=
  z361Ok.append z362Ok
def z371 : Cubes := z363.append 271 z364
theorem z371Ok : Cover pMidSeven .post 357 z371 :=
  z363Ok.append z364Ok
def z372 : Cubes := z366.append 414 z367
theorem z372Ok : Cover pMidSeven .post 909 z372 :=
  z366Ok.append z367Ok
def z373 : Cubes := z368.append 11 z369
theorem z373Ok : Cover pMidSeven .post 715 z373 :=
  z368Ok.append z369Ok
def z374 : Cubes := z370.append 326 z371
theorem z374Ok : Cover pMidSeven .post 683 z374 :=
  z370Ok.append z371Ok
def z375 : Cubes := z372.append 909 z373
theorem z375Ok : Cover pMidSeven .post 1624 z375 :=
  z372Ok.append z373Ok
def z376 : Cubes := z374.append 683 z365
theorem z376Ok : Cover pMidSeven .post 962 z376 :=
  z374Ok.append z365Ok
def z377 : Cubes := z375.append 1624 z376
theorem z377Ok : Cover pMidSeven .post 2586 z377 :=
  z375Ok.append z376Ok
def z378 : Cubes := (q67xInput.drop 250)
theorem z378Ok : Cover pMidSeven .post 6 z378 :=
  (q67xDone.slice (a:=250) (m:=6) (by decide +kernel)).cover
def z379 : Cubes := (q68xInput.drop 0)
theorem z379Ok : Cover pMidSeven .post 206 z379 :=
  (q68xDone.slice (a:=0) (m:=206) (by decide +kernel)).cover
def z380 : Cubes := (q86xInput.drop 10)
theorem z380Ok : Cover pMidSeven .post 246 z380 :=
  (q86xDone.slice (a:=10) (m:=246) (by decide +kernel)).cover
def z381 : Cubes := q87xInput
theorem z381Ok : Cover pMidSeven .post 256 z381 :=
  q87xDone.cover
def z382 : Cubes := (q88xInput.drop 0)
theorem z382Ok : Cover pMidSeven .post 31 z382 :=
  (q88xDone.slice (a:=0) (m:=31) (by decide +kernel)).cover
def z383 : Cubes := (q118xInput.drop 197)
theorem z383Ok : Cover pMidSeven .post 315 z383 :=
  (q118xDone.slice (offset:=197) (m:=315) (by decide +kernel)).apply (z377Ok.routeTo (v:=(q118xLeft.drop 197)) (code:=0x081309b409b109ae00f109aa022a022902240220081209a809a6080d09a509a409a209a1099f099e099c099b0999099809960995099300de00d7021c021802150991098f098d098b098a09880986098409820980080a00d10212020e020c0209097d097b08090977080509750972096f096c0968096500ca096300c502040202020001fd09620803080209600800095f095d07fe095c095a095909570956095409530952095000c1094e00be094c00b701fb01f6094907fb0947094507fa09420940093e07f800b200af01f301ef093c07f50939093809350932092f00aa01eb01e901e701e501e3092b092907f107f00927092607ef0924092207ee0920091f091d00a200a0009d01e101de01dc091907ec09160914009a01d801d707e90910090e090c009201d201d101cf01ce0907090509040902090108ff008f008b008901cb01c808fb08fa07de008401c408f407da007f01be07d408ef08ed07d307d007ce07cc00780077007507ca07c807c607c2006f07bb08e0006a006701b401b207b408de07b207b007af07ae07ac07ab07a908d607a608d508d30061005f005e005c07a307a1079f08d0079d079b0799079708cd0056005407920790078d08ca078a08c8078708c7078304240423042204210050004e01ac01aa077c077a0779077707760774077307710770076e076d076b076907650760075e0049004501a6075b0759075708bb0750074e004101a401a2074c004008b9074608b50740073d01a101a0019f003b019e00390036073b00340033073607350730072f072d072c072a0728002f002d002b0029002700260024002300220720071e001c001a001900160014000800070397000500040003000200010000) (by decide +kernel) (by decide +kernel)) (z377Ok.routeTo (v:=(q118xRight.drop 197)) (code:=0x081409b509b209af00f209ab0234023106800221081509ba09a7080e09b909b609a309b309a009b0099d09ad099a09ac099709a9099400df00d8021d0219021609920990098e098c080c09890987098509830981080b00d20213020f020d020a097e097c097909780806097609730970096d0969096600cb096400c6020802070201064f097a08080807096108010974080407ff0971095b096e0958096b0955096a0967095100c9094f00bf094d00b801fc01f7094a07fc09480946094409430941093f07f900b300b001f4061707f707f6093a07f209360933093000ab01ec01ee01e801e605fb093b092a07f407f30928093709250934092309310921092e091e00a300a8009e01e201df05c307ed091809170915009b01d907eb07ea07e8090f090d009301d301d601d0090807e7090607e60903090b09000094008c008a01cc01c907e107e007df0085051608f507db008001bf07d507dc08ee07d907d607cf07cd0079007e007607cb07c907c707c3007007bc08e1006b006801b501b707b508e307b307b107bd07ba07ad07b707aa08d707a708df08d4006900600066005d07a407a207a0079e08cf079c079a079808ce0057005507930791078e08cb078b08c90788078508c6005b005a005900580051004f01ad077d078f077b078c077807890775078607720784076f0782076c0780077e0761075f004d004601a7075c075a075807520751074f004201a501a3074d03dd074a074708b60741073e074b003f03c8003e003a03c400370749003503bb074208b40731073f072e073c072b07290030002e002c002a00280727002503a007260721071f001d001b071d001700150009001f001e001800130010000c000a0006) (by decide +kernel) (by decide +kernel))
def z384 : Cubes := (q119xInput.drop 0)
theorem z384Ok : Cover pMidSeven .post 174 z384 :=
  (q119xDone.slice (offset:=0) (m:=174) (by decide +kernel)).apply (z377Ok.routeTo (v:=(q119xLeft.drop 0)) (code:=0x039303890380037f037e037d037503730371036f036d0369036803620360035e03450344033b032f019c03270321089c089a089801990316031408960313089303120891088f030b03060304088d088b02fa0882088002f7087e02f502f102ef087c087a0191087402e308720870018c02da02d802d302d1086a0868018602c0085902b80850017402b002ad02ab02a908470846084402a602a402a1029f0841016f09fe01630161029d0296029309fd015d01590290028d0286083409f80154015009f502820280027d027b0831082f0278027609f409f20273027109f109ef014809ee09ec01460144013f013b013a026f026d082d026a09e8026609e5013509e30829013002640261025e09e1082709df012709dc09d9011e02540253024a024809d6081f09d40119011709d109cf09ce0111011009cd09cb09c909c70244023e09c509c300ff09c109bf09bd00fb00f702350232022f09bb09b7) (by decide +kernel) (by decide +kernel)) (z377Ok.routeTo (v:=(q119xRight.drop 0)) (code:=0x0394038a03880387038603850376037403720370036e036c036b036a0361035f034e034d033c0330019d03280322089d089b0899019a031703200897031f0894031e08920890030c031503050895088c0311088e088102f8087f02f602f202f0087d087b0192087502e408730871018f02e602d902e202d2086f0869018702c1085a02b90851017502ba02ae02b502aa084f084c084502b302a502b102a0084201700a0101640162029e02970294083b015e015a029106e0028709fa09f90155015109f6028c02810289027c0835083002850277083309f30283027209f709f00153083209ed014f01450140013c014a0270026e09ea026b09e9026709e6013609e4082a013102650262025f09e2082809e0012809dd09da011f02550260025b024909d7082409d50126011809de09d009db0112012209d809cc09ca09c80245023f09c609c4010009c209c009be00fc00f802360233023009bc09b8) (by decide +kernel) (by decide +kernel))
def z385 : Cubes := (q132xInput.drop 271)
theorem z385Ok : Cover pMidSeven .post 241 z385 :=
  (q132xDone.slice (offset:=271) (m:=241) (by decide +kernel)).apply (z377Ok.routeTo (v:=(q132xLeft.drop 271)) (code:=0x05aa05a805a609130912009c05a3009805a20911059a05970593058f058a0588058605840583058100950909057f05740573056e056d05660565055e055d0554055305510550054d054c054a0549054808fe05440543054208fc008e053c05360533052f052b05260524052205210520051d051c051a051905180087008608f708f608f30512050f050b05070502050004fe04fd04fc04fa04f608f208f108f004f004ed04ea04e904e204e104da04d904d004cf04cc04cb04c804c704c604c504c404c304c004bf04b904b804b704b604b504b308e904b208e8007c04ae007b04ac04ab04aa04a704a3049e049d049b049a04980495049408e70491048f007208e508e4048b048704820480047e047d047c047a0477047604730472006c0470046e046b046804670463045f045e045b045a045808dc0457045608db08d904540450044f044e044d0448044708d1043e043c043a043904370432042f042e042c042b042904250052041b0418041704160413041204110410040d040c0409040808c408c203f8004c004b03f40048004703f103f003ed03ec03e903e808bf08be08bc03e1004403dc03d903d803d703d508b703ce08b308b2003d03c9003803c103c003bc03b703aa08b108af03a70031039e0021002000120011000f000e000d000b) (by decide +kernel) (by decide +kernel)) (z377Ok.routeTo (v:=(q132xRight.drop 271)) (code:=0x05ae05ac05ab05a905a705a505a4009901db01da059e059b05940590058e058c058b05890587090a058001d501d4057c057b05760575056805670560055f055c055b05580557055605550552054f054e054b0547054608fd0540053f053e053905370530052c052a0528052705250523051f051e051b08f908f80088051701c701c601c305150513050c0508050605040503050104ff04fb04f904f804f701c201c004f204ef04ee04e404e304dc04db04d804d704d404d304d204d104ce04cd04ca04c904c204c104be04bd04bc04bb04ba08ec08eb08ea04b404b004af007d01bd01bc04ad04a804a404a204a0049f049c0499049704960493049208e6007301b901b8048c04880486048404830481047f047b04790478047408e2047101b6046f01b3046a0469046d04660465046204610460045d045c045908dd08da045504530452045108d8044b044a08d20441043f043d043b04380435043108cc0430042d042a0428042001ab041e041d041c041a041904150414040f040e040b040a08c508c303fe03f903f703f603f5004a03f303f203ef03ee03eb03ea08c003e708bd03e403e003de03db08ba03da03d608b803d203cf03cd03cc03ca03c603c303c203bd03b903b003ab03a903a803a6039f039d039c08ae039b08ad039a03990398) (by decide +kernel) (by decide +kernel))
def z386 : Cubes := (q133xInput.drop 0)
theorem z386Ok : Cover pMidSeven .post 250 z386 :=
  (q133xDone.slice (offset:=0) (m:=250) (by decide +kernel)).apply (z377Ok.routeTo (v:=(q133xLeft.drop 0)) (code:=0x039503830381037b03780377071c071b071a071908ac071808a7035307170350034f08a60a170716034608a50a1408a4033d033803370a130a120a1108a308a208a10a1008a00a0f0a0e0715089f03250a0d089e0a0c019b031a07140a0b07130198030d071207110a0a0a09088a0889088808870886088502f9088408830a080194019307100a0702ed02eb02e902e7070e02e002de02dc018e0a05070c070b070a0a0402ce02cd02ca018b0189018802c30a0202be070707040855017d0854017a02b6070106ff084b06fd084a0849084806fc017206fb06fa06f906f806f60a0009ff06f206f106f006ec0169016806ea06e9083d083c06e806e706e5016006e306e2083908380837083606df06dd06db06d8014d06d706d606d206cc06cb06c806c706c4013806be06bc06ba06b906b8082506b406b306b1012406ad06ac0823082206ab082106aa06a906a7081e081d06a206a106a0069f01090105069b069a06990698081b081a0692068e08170816068906860681067e067d067c067b067a0670066f066e066d06690668066706660663066200d3097f065d0653064e064d064b0637063200c000ba00b9094b07fd062c062106160614093d060c06090605060105fe00ad05fd00a905fc092c05eb05ea091c05e505de05dd05d605d505cc05cb05c9091a05c600a405ba05b705b305af) (by decide +kernel) (by decide +kernel)) (z377Ok.routeTo (v:=(q133xRight.drop 0)) (code:=0x039603840382037c037a0379036703660365035d035c035703560355035403520351034c03490348034703430340033f033e033a0339033603350334033303320331032e032d032c032b032a0329032603240323031d031c031b031903180310030f030e030a030903080307030303020301030002ff02fe02fb02fd02fc01970196019502f402f302ee02ec02ea02e802e502e102df02dd02db0a0602d702d602d502d402d002cf02cb02c802c602c502c402c202bf02bd07050180017e017f017b02b702b4070002b206fe0179017801770176017302af02ac02a802a706f702a302a2017106f406f306ef016b016a029b029c029a02990298029506e60292015f06e4028f028e028b028a028806de06dc06d9014e027f027e06d306ce06cd06ca06c909eb013909e706bd06bb01320263025c06b6025a06b201250258025202510250024f024e024d024c024b0247024606a506a409d309d2010b01060242024302410240023d023c0695023902380237022c068a022b0228022702230222022500eb00ea00e900e8021b0217021a021400d600d500d40211021000cc0206020501ff063d063900c200bd00bc01fa01f901f8062401f501f201f10610060d06060602092d00ae05ff00ac01ea01ed05f305f205ed05ec05e005df05d805d705d405d305cf05ce05cd05c705be05bb05b405b0) (by decide +kernel) (by decide +kernel))
def z387 : Cubes := (q146xInput.drop 279)
theorem z387Ok : Cover pMidSeven .post 233 z387 :=
  (q146xDone.slice (offset:=279) (m:=233) (by decide +kernel)).apply (z377Ok.routeTo (v:=(q146xLeft.drop 279)) (code:=0x011b011a069e01140113010e010d010a010801040694069301020818010100fd00fa00f9023a068d068c068800f6068400f400f300f000ee00ec067f080f0677067406730672067100e500e400e200e100dd00dc00da00d9021e06640660065e00cf00cd065c065906570656065400c800c70650064c0647095e0645064406410640063c00c40636063500c30630062f062e00bb062a062806260623061f061c00b600b5061900b400b106150612060f060b06070604060005fa05f705f605f105f005e905e805e205e105dc05db05d205d100a700a600a500a1009f05c405c205c005bd05b905b505b205ad05a0059d059905950592058d00970096057a057905720571056a056905640563055a055907e407e200910090008d053b053a05350531052e052907dd0511050d050a050507d700830082008104f104e604e504e004df04d604d507d1007a04a604a107c4048e007107c107c0048a048507be07b807b6006d046404490446006500640063006207a504400436043307950794077f042600530406076804040766040003ff0763076203fc03fa08c1075d0755075303e503e200430745074303d303d0003c03c503ba073a073803b803b303b203b103ae03ac08b00732003203a303a107230722) (by decide +kernel) (by decide +kernel)) (z377Ok.routeTo (v:=(q146xRight.drop 279)) (code:=0x011c06a3081c01160115069d010f069c010c01070696069701030819069100fe0690068f023b022e022d068b0687068500f50683068200ef00ed022608110810067906780676067500e700e600e3066c00e0066b00db066a021f06650661065f00d000ce020b065b065a0658065506520651020301fe064a06490648064606430642063f063e063b063a0638063406330631062d062b06290627062506220620061e061d061b061a061801f006130611060e060a0608060301e405f905f805f505f405ef05ee05e705e605e405e305da05d905d005ca05c8091b05c501e001dd05c105bf05bc05b805b605b105a1059f059c05980596059105850582057e057d057805770570056f056c056b0562056107e507e305450541053d01cd01ca053805340532052d01c505140510050e050907d804f504f404f301c104ec04eb04e804e704de04dd07d204b104a904a507c50490007401bb01ba048d048907bf07b90475006e046c044c07a8044304420445044401b101b00796043401af01ae07810427041f0407076a04050767040304020401076403fd03fb01a901a80756075403e603e303df0748074403d403d103cb03c703bf03be0739073703b603b503b403af03ad0734073303a503a403a207250724) (by decide +kernel) (by decide +kernel))
def z388 : Cubes := (q147xInput.drop 0)
theorem z388Ok : Cover pMidSeven .post 80 z388 :=
  (q147xDone.slice (offset:=0) (m:=80) (by decide +kernel)).apply (z377Ok.routeTo (v:=(q147xLeft.drop 0)) (code:=0x0391038f038c038b03630359035808a908a8034a0a1803410a15087808760190086d086b018d02c90865086408620861018a085e085d085b018501830182085701810856017c08530852084d06f5016d016c0840083e01660165083a015b0158015701560152014b06d506d406d106d006cf014706c301420141013e013d026906c006bf01370133012e012c06b706b5012b012906af01210120025606a8011d) (by decide +kernel) (by decide +kernel)) (z377Ok.routeTo (v:=(q147xRight.drop 0)) (code:=0x03920390038e038d0364035b035a08ab08aa034b0a1903420a1608790877070f086e086c070d02cc086708660863070902c70860085f085c07080a030184085807060703070202bc02bb084e0843016e06ed06ee083f016706eb06e1015c09fc09fb028406da014c027a0279082e02750274014906c6014306c506c206c1026c082c0268082b0134012f012d025d08260259012a06b0012306ae0257082006a6) (by decide +kernel) (by decide +kernel))
def z389 : Cubes := z378.append 6 z379
theorem z389Ok : Cover pMidSeven .post 212 z389 :=
  z378Ok.append z379Ok
def z390 : Cubes := z380.append 246 z381
theorem z390Ok : Cover pMidSeven .post 502 z390 :=
  z380Ok.append z381Ok
def z391 : Cubes := z382.append 31 z383
theorem z391Ok : Cover pMidSeven .post 346 z391 :=
  z382Ok.append z383Ok
def z392 : Cubes := z384.append 174 z385
theorem z392Ok : Cover pMidSeven .post 415 z392 :=
  z384Ok.append z385Ok
def z393 : Cubes := z386.append 250 z387
theorem z393Ok : Cover pMidSeven .post 483 z393 :=
  z386Ok.append z387Ok
def z394 : Cubes := z389.append 212 z390
theorem z394Ok : Cover pMidSeven .post 714 z394 :=
  z389Ok.append z390Ok
def z395 : Cubes := z391.append 346 z392
theorem z395Ok : Cover pMidSeven .post 761 z395 :=
  z391Ok.append z392Ok
def z396 : Cubes := z393.append 483 z388
theorem z396Ok : Cover pMidSeven .post 563 z396 :=
  z393Ok.append z388Ok
def z397 : Cubes := z394.append 714 z395
theorem z397Ok : Cover pMidSeven .post 1475 z397 :=
  z394Ok.append z395Ok
def z398 : Cubes := z397.append 1475 z396
theorem z398Ok : Cover pMidSeven .post 2038 z398 :=
  z397Ok.append z396Ok
def z399 : Cubes := (q68xInput.drop 206)
theorem z399Ok : Cover pMidSeven .post 50 z399 :=
  (q68xDone.slice (a:=206) (m:=50) (by decide +kernel)).cover
def z400 : Cubes := (q69xInput.drop 0)
theorem z400Ok : Cover pMidSeven .post 80 z400 :=
  (q69xDone.slice (a:=0) (m:=80) (by decide +kernel)).cover
def z401 : Cubes := (q88xInput.drop 31)
theorem z401Ok : Cover pMidSeven .post 225 z401 :=
  (q88xDone.slice (a:=31) (m:=225) (by decide +kernel)).cover
def z402 : Cubes := (q89xInput.drop 0)
theorem z402Ok : Cover pMidSeven .post 84 z402 :=
  (q89xDone.slice (a:=0) (m:=84) (by decide +kernel)).cover
def z403 : Cubes := (q96xInput.drop 0)
theorem z403Ok : Cover pMidSeven .post 6 z403 :=
  (q96xDone.slice (a:=0) (m:=6) (by decide +kernel)).cover
def z404 : Cubes := (q97xInput.drop 1)
theorem z404Ok : Cover pMidSeven .post 6 z404 :=
  (q97xDone.slice (a:=1) (m:=6) (by decide +kernel)).cover
def z405 : Cubes := (q119xInput.drop 174)
theorem z405Ok : Cover pMidSeven .post 233 z405 :=
  (q119xDone.slice (offset:=174) (m:=233) (by decide +kernel)).apply (z398Ok.routeTo (v:=(q119xLeft.drop 174)) (code:=0x02e502e302d902cd02cb02c102b602b202b102af02a502a206b207ef07ed0290028e07ea07e902840281027f069a0698069600ce026a0261025c04b204b004af024f04ae02480246023e0680023c0234022b0226022402220220021f021e021d021c07e300c300c102170211020d020b0209020706650205020300be01f101ef07d100b601e101dd0483048100ac00a801c601c301b901b6063900a100a0009f009e01a00097009401950192018a008a01820177061b0083016f016801660162007b007a015b01590156060100750070014a014505ef013f013d0137013400610130012e05e4012b0128005c005a01240122011d05d50116004d010f010d05ad0047010701010583037a00420041004000fd00fc0573057207010371003b00f406fa054106f606f505360535036806f40534036703660037003600ed035706ef06ed0353002e06ec06e706e606e5051006e40339002a002806e206e0050106de06dc06da04fd04fc04fb03250024002206d806d206d104ea06d0031606cf031404e600da06cb06c904e006c706c606c406c20303030204db00d8001e06bd001902f602f5001802f402f302f204d604d404d304d202f100d40015001400130011000f000c0009000800070006000400020000) (by decide +kernel) (by decide +kernel)) (z398Ok.routeTo (v:=(q119xRight.drop 174)) (code:=0x02e802e402dc02d602cc02c202b702b502b402b302a602a306b307f007ee0298029707ec07eb028502820280069b0699069700cf026b0262026804b904b80692025f068b025b0247023f04a9023d0235022c04a40225023202310230022f022e022d07e600c400c602270212020e020c020a020806660206020400bf01ff01fd07d200bb01e201de048400b200b400a901c701c401ba01b7063a00a600a500a400a301a10098009501960193018b008e01890178061c00840170016901670163007f007d0161015a0157060400760071014b014605f0014001440138013500620131012f05e5012c0129005f005d01270123011e05df011700500112010e05b900480108010207120046004500440043010000fe058205810553003f003c00f506fb0542036b05460545054406fd054306fc003a036a0039003800ee035806f006ee0354002f051c06e8034a06e905160349002c002b002906e306e1032906df06dd06db04fe0326002700260025002306d906d706d604f306d504f206d404f006d300dd06cc06ca030906c8030806c506c3030404dc06c100d9001f06be001a02fc06c002fb06bf02fa02f904d704d504da04d904d800d50016001702ee00120010000d000a02eb02ea02e9000500030001) (by decide +kernel) (by decide +kernel))
def z406 : Cubes := (q133xInput.drop 250)
theorem z406Ok : Cover pMidSeven .post 262 z406 :=
  (q133xDone.slice (offset:=250) (m:=262) (by decide +kernel)).apply (z398Ok.routeTo (v:=(q133xLeft.drop 250)) (code:=0x01ea01e900b7065200b301e601e3048d01d9065101d400ab01bf0644047c063e047900a707c501b2047601b006350472047101ac01a2046f046e06310630019b019a0469046807be07bd0099045c0629018e045607b4062807b3062707b20626044f009107b0008f0185044d07af0622062007ac07ab061f044607a907a8044404430176044204410613061207a507a407a207a1079f079e043300860085060e079c01720432016d060d0431079b042f0797042d0796042b07940793042707910425078e04230422078c0420041e0789041c0151041b0788041a078507840414041304120411040e040d077f077e040a0409077b077a0779040504040401040003fe03fc03fb03f907760774006c03f603f103ef0772077103ec076f03ea03e7076d0141013903e403e303e2076a03dd03db076803d903d803d703d603d3076403d203d10760075f075e075c03cd006403cb03ca03c703c503c4075903c2075707540753075103be03bd03bb03b903b8074e03b6074c074a011f03b303b003aa03a903a803a70746074503a403a307420741073e073d073b0738039e039c039b073403990732073003970394072e0392072c072a0728038d072707260388038707230722071f071e071903830382038103800715071301040710070e070a07090379070807070704070306ff06f800f2036406f3003500340031003000ea00e800e500e200de00d6000e000b) (by decide +kernel) (by decide +kernel)) (z398Ok.routeTo (v:=(q133xRight.drop 250)) (code:=0x01ed01eb01e8048e00b501e701e501e401db01df01d501c801c101c201c0063f01bc01bb07c601b401b501b3063601ae00a201ad01a701a901a8019f019e01a401a3019d019c01990198009b009a045b0194018f018d045504540453045204510093009207b10090018c01860184044b07ae07ad04490448044707aa017f017e017b017a0175017407a7044007a6043e043d043c043807a0043400880087060f079d01730171016e016c016b0430079a07990798042e042c07950165015f042607920790078f0424078d0421078b078a0155015401530150014f0418041704150786078307820410040f07810780040c040b077d077c014d014c014904030402077803ff03fd03fa07770775006d0147077303f203f003ee03ed077003eb03e9076e0142013e013b013a013303e1076b03df03de03dc0769076703da0766076503d503d4076307620761075d03cf00670132012d03c9075b03c6075a03c30758075507560752012a0126075003bc03ba074f03b7074d074b0125012103b403af03ae03ac03ab0748074703a603a5074407430740073f073c07390119073707360735039a0733073101140396072f0393072d072b07290390038c038b038a03890725072407210720071a01090106071807170716071401050711070f070b00fb00fa0377037607060705070006f900f300ef0362035603550033003200eb00e900e600e300e000d702ed02ec) (by decide +kernel) (by decide +kernel))
def z407 : Cubes := (q134xInput.drop 0)
theorem z407Ok : Cover pMidSeven .post 81 z407 :=
  (q134xDone.slice (offset:=0) (m:=81) (by decide +kernel)).apply (z398Ok.routeTo (v:=(q134xLeft.drop 0)) (code:=0x02e606bc07f507f407f307f202d002ce04cf04ce04cd04cc04cb04ca04c904c804c702b804c604c506b606b506b407f104c402a704c304c206b106b006af06ae06ab06aa06a906a804c104c006a706a606a506a400d104bf02780277026f026e04bd026502630691025704b504b304b102520251068d068a0689024104a6067c067b00c900c80237067a02290675021907d801fa01f801f701f507d3065c00b801ec) (by decide +kernel) (by decide +kernel)) (z398Ok.routeTo (v:=(q134xRight.drop 0)) (code:=0x02e702db02d802d702d302d202d102cf02c702c602c502c402be02bd02bc02bb02ba02b902b002ae02ad02ac02ab02aa02a902a802a402a1029c029b029a02990296029302920291028f028d028c02890288028702860283027a02790273027200d00266026402600259025802560254025502530250024a02490242023b023a00cb023900ca02380236022a0228021b07d901fc01fb01f901f6065e00ba00b901ee) (by decide +kernel) (by decide +kernel))
def z408 : Cubes := (q147xInput.drop 80)
theorem z408Ok : Cover pMidSeven .post 432 z408 :=
  (q147xDone.slice (offset:=80) (m:=432) (by decide +kernel)).apply (z398Ok.routeTo (v:=(q147xLeft.drop 80)) (code:=0x029e029d00d300d20294028a06a106a0027c027b069d069c02750274026d026c04bc069404bb04ba00cd025d068f04b604b400cc024c024b04ad04ac024004ab04aa06840683067f067e067d04a504a304a1067807e80676049e00c70221049c067307e50671066f00c500c20218049904980210020f066c066b066a066907e107e0066707dd07dc07db00c007d700bc020001fe0663066207d607d507d4065d01f201f0065b07d0065806570655065301da048c01d3048b048a0488048704860485064c064b01ce01cd0649064807ce07cd01ca01c9048007cb00af00ae00ad047f00aa047e047d0642064001bd063d063c07c804780477063701af07c404730633063207c201a601a507c107c0062f07bf04630462009d009c062c062b045e045d07ba07b907b807b700960191045807b607b50625044e044c044a0621008c008b017d017c0179061d043f061606150614043907a30436043500890081060a060906070080007e0160042806050602007c0158041d0152041905fc0787041605f905f80078007700730072040605f505f405f203f8006e03f703f403f303e8006a006903e5076c03e005eb05e9006803ce006503cc006303c805e20060005e05e005dd05db05d803b5005b03b103ad074905d205d105ce05cd05c905c8073a03a10058005700550054011a039f039d05c505c305c005bf05bc0398005200510113039505b705b505b205b105af0391004e010b010a038e05ac05a905a805a505a4059f059e071d059d05990598071b05970594004c0385004a004905920590058d058c058a058905860585037e037d037c057f057d057a05790577070d0574070c0570056f056c056b05660565056405630560055f03740373055b055a0559055805550554003e003d00f700f60550036e054e054b036d054906fe0547053f053c053b053903690537053303650530052f052e052903610528052705240523035e035d0520051f06f2035a06f1035906eb035205190350034f034d034c06ea002d0514051303450344034103400511033c033b033a0338050b0337050a050903340333050605050330032f032e032d032a050204ff0327032404f804f70323032204f40320031e0021031c031904ef04ec0318031704e803150020031204e5031104e4030d030c04e304e1030a04de03060305030002fe02fd02f7001b02ef) (by decide +kernel) (by decide +kernel)) (z398Ok.routeTo (v:=(q147xRight.drop 80)) (code:=0x02a0029f06ad06ac0295028b06a306a2027e027d069f069e027604be02710270026906950267069304b7025e0690025a068e068c024e024d02450244024306880687068606850682068104a804a70233067904a204a0067707e7049f02230674049d049b067207e40670049a021a0216021502140213066e066d0497049604950494066807e207df07de049307da00bd0202020106640492049106610660065f01f401f30490048f065a06590656065401e001dc01d601d801d70489065001d201d1064f064e01d001cf064d07cf064a048201cc01cb07cc064700b100b00646064507ca07c901c50643064101be047b047a063b07c701b8063801b104750474063407c3047001ab01aa046d046c046b046a0467046604650464062e062d046107bc0460045f062a07bb045a019701900459045704500188018706240623008d0445018101800183061e061a06190618061706110610043b043a04370082060c060b0608042a0429016a016406060603041f015e015d015c060005ff05fe05fd05fb05fa0079040800740407014e05f705f605f305f1006f0148014303f505ee006b03e6013c013605ed05ec05ea03d005e805e705e6006605e303c103c003bf05e105de05dc05da05d905d7012005d603b205d405d305d005cf05cc05cb05ca05c7005903a2005603a0011c011b011805c605c405c205c105be05bd05bb0053011505ba05b805b605b405b305b005ae004f01100111010c038f05ab05aa05a705a605a305a205a105a0059c059b059a071c059603860595004b038405930591058f058e058b037f058805870584010300ff0580057e057c057b0578037b0576057505710378056e056d056a0569056805670562056103750702055e055d055c0372055705560370036f00f800f905520551054f054d054c054a036c05480540053e053d053a06f7053800f000f1053203630531052d052c052b052a05260360035f052505220521035c035b051e051d00ec051b051a035105180517034e034b0348034705150346051203430342033f033e033d050f00e7050e00e4050d050c03360335050805070332033105040503032c032b0500032800e104fa04f904f604f5032104f1031f031d00df031b031a04ee04ed04eb04e904e706ce00dc031300db0310030f06cd030e04e2030b04df04dd0307030102ff001d02f8001c02f0) (by decide +kernel) (by decide +kernel))
def z409 : Cubes := (q148xInput.drop 0)
theorem z409Ok : Cover pMidSeven .post 11 z409 :=
  (q148xDone.slice (offset:=0) (m:=11) (by decide +kernel)).apply (z398Ok.routeTo (v:=(q148xLeft.drop 0)) (code:=0x02e102de02dd02da02d404d002c906ba02c306b806b7) (by decide +kernel) (by decide +kernel)) (z398Ok.routeTo (v:=(q148xRight.drop 0)) (code:=0x02e202e002df04d102d502ca06bb02c806b902c002bf) (by decide +kernel) (by decide +kernel))
def z410 : Cubes := z399.append 50 z400
theorem z410Ok : Cover pMidSeven .post 130 z410 :=
  z399Ok.append z400Ok
def z411 : Cubes := z401.append 225 z402
theorem z411Ok : Cover pMidSeven .post 309 z411 :=
  z401Ok.append z402Ok
def z412 : Cubes := z403.append 6 z404
theorem z412Ok : Cover pMidSeven .post 12 z412 :=
  z403Ok.append z404Ok
def z413 : Cubes := z405.append 233 z406
theorem z413Ok : Cover pMidSeven .post 495 z413 :=
  z405Ok.append z406Ok
def z414 : Cubes := z407.append 81 z408
theorem z414Ok : Cover pMidSeven .post 513 z414 :=
  z407Ok.append z408Ok
def z415 : Cubes := z410.append 130 z411
theorem z415Ok : Cover pMidSeven .post 439 z415 :=
  z410Ok.append z411Ok
def z416 : Cubes := z412.append 12 z413
theorem z416Ok : Cover pMidSeven .post 507 z416 :=
  z412Ok.append z413Ok
def z417 : Cubes := z414.append 513 z409
theorem z417Ok : Cover pMidSeven .post 524 z417 :=
  z414Ok.append z409Ok
def z418 : Cubes := z415.append 439 z416
theorem z418Ok : Cover pMidSeven .post 946 z418 :=
  z415Ok.append z416Ok
def z419 : Cubes := z418.append 946 z417
theorem z419Ok : Cover pMidSeven .post 1470 z419 :=
  z418Ok.append z417Ok
def z420 : Cubes := (q69xInput.drop 80)
theorem z420Ok : Cover pMidSeven .post 66 z420 :=
  (q69xDone.slice (a:=80) (m:=66) (by decide +kernel)).cover
def z421 : Cubes := (q89xInput.drop 84)
theorem z421Ok : Cover pMidSeven .post 172 z421 :=
  (q89xDone.slice (a:=84) (m:=172) (by decide +kernel)).cover
def z422 : Cubes := q90xInput
theorem z422Ok : Cover pMidSeven .post 256 z422 :=
  q90xDone.cover
def z423 : Cubes := (q91xInput.drop 0)
theorem z423Ok : Cover pMidSeven .post 137 z423 :=
  (q91xDone.slice (a:=0) (m:=137) (by decide +kernel)).cover
def z424 : Cubes := (q96xInput.drop 6)
theorem z424Ok : Cover pMidSeven .post 6 z424 :=
  (q96xDone.slice (a:=6) (m:=6) (by decide +kernel)).cover
def z425 : Cubes := (q97xInput.drop 7)
theorem z425Ok : Cover pMidSeven .post 4 z425 :=
  (q97xDone.slice (a:=7) (m:=4) (by decide +kernel)).cover
def z426 : Cubes := (q100xInput.drop 0)
theorem z426Ok : Cover pMidSeven .post 5 z426 :=
  (q100xDone.slice (a:=0) (m:=5) (by decide +kernel)).cover
def z427 : Cubes := q101xInput
theorem z427Ok : Cover pMidSeven .post 5 z427 :=
  q101xDone.cover
def z428 : Cubes := (q119xInput.drop 407)
theorem z428Ok : Cover pMidSeven .post 105 z428 :=
  (q119xDone.slice (offset:=407) (m:=105) (by decide +kernel)).apply (z419Ok.routeTo (v:=(q119xLeft.drop 407)) (code:=0x04be02db04b002d904af02d804ae04ad04ac02d704ab04aa0028022d04a702d602d402d204a402d004a202ce04a0049e049c049a0499049704950488048704860485048202c3002300920091009002c1047e047c047a047804760474046e0020001e0463046204610460045f045e001a0019045a0457045504530451044f02b602b4001600870207008604410440043f0438020002b1043504330431042701f501f4001101bf02af041d041c04170416041501e3040901d501d40082000e01ca01c9000c0008000700060005000300020000) (by decide +kernel) (by decide +kernel)) (z419Ok.routeTo (v:=(q119xRight.drop 407)) (code:=0x04bf02e104ba02df04b902de04b804b704b604b504b404b3002a022e022c04a602d502d304a502d104a302cf04a1049f049d049b02cd049804960493049204910490048d048c00240093022302220220047f047d047b047904770475046f0021001f046904680467046604650464001d001c045b0458045604540452045002b702b5001702b3020802b2044904480447044200150437043604340432042800140013001202b0042601f304250420041f041e040b040a01dd0405001001ce02ad02ac000d000b000a000901c401c300040001) (by decide +kernel) (by decide +kernel))
def z429 : Cubes := (q120xInput.drop 0)
theorem z429Ok : Cover pMidSeven .post 205 z429 :=
  (q120xDone.slice (offset:=0) (m:=205) (by decide +kernel)).apply (z419Ok.routeTo (v:=(q120xLeft.drop 0)) (code:=0x01b501a7019f05bb040003ff019003fd02a701870184018105b605b50174017105b3016a0162015c0159015701c20150014905b103e503e3014205af0080013f013a03dc05ad03db03da03d9012e012905ab05a905a705a5012105a3011e007b01160115059c059b059a03c80599010a010803c6059505920590058e058c03c200fb03c0007500f503bc05840583058205810580057f057e05780576057405720570056e056c006c00d800d50562026b03b20560055f03b103b0055e055d03af055c055b03ae006803ad00cc05580556055405520550054e054c054a054805460544054205400061026105360535039b05340533039a0532039905310530039800c1052e038f038d05280526052405220520038b051e038a005a00b9051403780377037603750513037405120052005000b30508036805060367036503630361004b04fa034a004400a7033b04ef033704ed0040003e032404e3032204e2032104e10038031204dc030d04da030b04d804d7003300a002f904d102f704d002f604cf04ce04cd002f02ed04c802e904c602e704c404c302e504c0) (by decide +kernel) (by decide +kernel)) (z419Ok.routeTo (v:=(q120xRight.drop 0)) (code:=0x01b601a801a605bc040105ba019a03fe019201910186018505b805b70175017205b4017a016601650164016302a40151014a05b203e603e4015305b001520141014003e205ae03e103e003df013e012a05ac05aa05a805a6013205a4011f007c011c011b05a105a0059f03cf059e010b010903c7059605930591058f058d03c300fc03c1007600f903be058b058a0589058805870586058505790577057505730571056f03ba006d00dd00db056a056803b90567056603b803b70565056403b6056303b503b4006b03b300cd03a70557055505530551054f054d054b0549054705450543054100620263053d053c03a2053b053a03a1053903a00538039f00c400c5052f0390038e05290527052505230521038c051f051d005b00ba038503830382038105180380037f037e0056005500b70509036905070505036603640362004c050004ff004900ab033c04f0033804ee0041003f04e904e8032d04e7032c032b003d0313030f030e04db030c04d9030a003400a1030404d503020301030002ff04d404d3003202ee04c902ea04c702e804c502e604c204c1) (by decide +kernel) (by decide +kernel))
def z430 : Cubes := (q134xInput.drop 81)
theorem z430Ok : Cover pMidSeven .post 180 z430 :=
  (q134xDone.slice (offset:=81) (m:=180) (by decide +kernel)).apply (z419Ok.routeTo (v:=(q134xLeft.drop 81)) (code:=0x01b3040205bd01980195019305b9018b018902a8017f017d0176016f016702a203f003ef03ee03ed03ec03eb03ea02a003e803e7029f0147029d0144029b03de03dd0137029903d8029703d703d603d503d403d303d103d003ce03ca028c0079028a0289028803c505940287028500ff00fd00770284028202810280027f027e027d027c027b02780071057c00e5057b057a027602750274027302720270026f007000d9026d026c026a0069006600d103ab0269055a03a9055902620260052b052a005700bc0257051b051900b805170515051105100360024f024e04fd004604e400a304df023304ca009904bb0097048e048a048304710470008e046c008b021702160213021102100089045c02b902b8044c044b020b020a04450443043d043b020404390203042e042d042a042901fd01fb01fa04230421041a041801f001ee01ed0084041404110410040d040c01e701e501e401de0406008301dc01d901d701d601cc01cb) (by decide +kernel) (by decide +kernel)) (z419Ok.routeTo (v:=(q134xRight.drop 81)) (code:=0x01b401a3019d019901960194018d018c018a01880180017e0178017001690160015f015e015d015b015a01580156014e014d014c014b0148029e0146013c013b01390138029a0131012c012b0125012401230122011a01190111011003cb010e0107010601050104010301020101010000fe007800f800f400f300f200f100f000ef00ee00ed0074007200ec00ea027700e800e700e400e300e200e100e000df00de00da00d600d400d3006a006700d200d000cf00cb00ca026800c800c6052d052c005800be00bd051c051a00bb02550516025300b200b100af00ac04fe004704e5024004e0009e04cc009a04bc0098048f048b048404730472008f008d008c02190218021502140212008a008802ba045d044e044d020d020c04460444043e043c02060205043a0430042f042c042b01ff01fe01fc04240422041b041901f201f101ef008501ea04130412040f040e01e901e801e601df040702ae040401db01da01d801cf01cd) (by decide +kernel) (by decide +kernel))
def z431 : Cubes := (q148xInput.drop 11)
theorem z431Ok : Cover pMidSeven .post 245 z431 :=
  (q148xDone.slice (offset:=11) (m:=245) (by decide +kernel)).apply (z419Ok.routeTo (v:=(q148xLeft.drop 11)) (code:=0x01b101af01ad01ab01a901a401a201a002aa019b02a9018e03fb018203f903f7017b017702a603f5016d03f3016b03f1016802a30154008102a10143029c01350133012f007e029802960126029403d2011d007d05a20118059d028f011203cc028d010f007a0598059703c403bf00f703bd057d007300eb00e6056d006f006e0569056100ce03a80266006500640063053f053e03a30537025f039c0060005f005e005d00c000bf0394039303920391005c0059038903870384037d037b037900530051050f0252050e0251036f036e036d036c036b036a004e004d004a00ae035d035c035b0501035803570355024d03540353035104fb034e034d034b0048004504f9024704f804f70349034804f604f504f404f30340033f04f204f1033a033900430042033604ec024304eb04ea03310330032e04e602420241032703260323003b0039023f00a2031e031d031c0319031803170316031103100036003503090308030703060303023702fe02fc02fb02f800310030023402f5023204cb02f202f102ec02eb002d002b04bd02e302e002dd04b102da002904a904a800270025022a02cc02c9049402c70229048902c4022602240481048002be02bd021e0022046b02bc021b02bb001b04590018044a020101f801f601eb01e1040801d20403000f01c701c501bd) (by decide +kernel) (by decide +kernel)) (z419Ok.routeTo (v:=(q148xRight.drop 11)) (code:=0x01b201b001ae01ac01aa01a502ab01a1019e019c0197018f03fc018303fa03f8017c0179017303f6016e03f4016c03f202a50161015503e9014f0145013d013601340130007f012d0128012702950293012002920291029001170114011303cd028e03c9028b010d010c028600fa028300f6027a027903bb00e90271026e056b00dc00d703ac03aa0267026503a6026400c903a403a500c7039d039e025e025d025c025b00c300c2039603950397025a0259025802560388038600b6037c037a0054025400b500b40373037203710370050d050c050b050a004f0250050400b0035f035e05030502035a0359035600ad01bc024c04fc03520350034f034c024b024a01bb00aa00a900a80249024802460347034603450344034303420341033e033d0245024401ba01b900a60335033403330332032f01b800a5032a032903280325003c003a00a40320031f023e023d04de04dd031b031a03150314023c0037023b023a023904d60305009f023802fd04d202fa02360235009d009c009b02f4023102f302f002ef002e002c01c102e402e2023004b202dc022f009601c0022b00260095009402cb02ca02c802c6022802c502270225022102c202c002bf021f021d046d046a021c021a020f020e020901b7020201f901f701ec01e201e001d301d101d001c801c601be) (by decide +kernel) (by decide +kernel))
def z432 : Cubes := z420.append 66 z421
theorem z432Ok : Cover pMidSeven .post 238 z432 :=
  z420Ok.append z421Ok
def z433 : Cubes := z422.append 256 z423
theorem z433Ok : Cover pMidSeven .post 393 z433 :=
  z422Ok.append z423Ok
def z434 : Cubes := z424.append 6 z425
theorem z434Ok : Cover pMidSeven .post 10 z434 :=
  z424Ok.append z425Ok
def z435 : Cubes := z426.append 5 z427
theorem z435Ok : Cover pMidSeven .post 10 z435 :=
  z426Ok.append z427Ok
def z436 : Cubes := z428.append 105 z429
theorem z436Ok : Cover pMidSeven .post 310 z436 :=
  z428Ok.append z429Ok
def z437 : Cubes := z430.append 180 z431
theorem z437Ok : Cover pMidSeven .post 425 z437 :=
  z430Ok.append z431Ok
def z438 : Cubes := z432.append 238 z433
theorem z438Ok : Cover pMidSeven .post 631 z438 :=
  z432Ok.append z433Ok
def z439 : Cubes := z434.append 10 z435
theorem z439Ok : Cover pMidSeven .post 20 z439 :=
  z434Ok.append z435Ok
def z440 : Cubes := z436.append 310 z437
theorem z440Ok : Cover pMidSeven .post 735 z440 :=
  z436Ok.append z437Ok
def z441 : Cubes := z438.append 631 z439
theorem z441Ok : Cover pMidSeven .post 651 z441 :=
  z438Ok.append z439Ok
def z442 : Cubes := z441.append 651 z440
theorem z442Ok : Cover pMidSeven .post 1386 z442 :=
  z441Ok.append z440Ok
def z443 : Cubes := (q69xInput.drop 146)
theorem z443Ok : Cover pMidSeven .post 30 z443 :=
  (q69xDone.slice (a:=146) (m:=30) (by decide +kernel)).cover
def z444 : Cubes := (q91xInput.drop 137)
theorem z444Ok : Cover pMidSeven .post 119 z444 :=
  (q91xDone.slice (a:=137) (m:=119) (by decide +kernel)).cover
def z445 : Cubes := (q92xInput.drop 0)
theorem z445Ok : Cover pMidSeven .post 149 z445 :=
  (q92xDone.slice (a:=0) (m:=149) (by decide +kernel)).cover
def z446 : Cubes := (q96xInput.drop 12)
theorem z446Ok : Cover pMidSeven .post 11 z446 :=
  (q96xDone.slice (a:=12) (m:=11) (by decide +kernel)).cover
def z447 : Cubes := (q97xInput.drop 11)
theorem z447Ok : Cover pMidSeven .post 14 z447 :=
  (q97xDone.slice (a:=11) (m:=14) (by decide +kernel)).cover
def z448 : Cubes := (q100xInput.drop 5)
theorem z448Ok : Cover pMidSeven .post 2 z448 :=
  (q100xDone.slice (a:=5) (m:=2) (by decide +kernel)).cover
def z449 : Cubes := (q120xInput.drop 205)
theorem z449Ok : Cover pMidSeven .post 184 z449 :=
  (q120xDone.slice (offset:=205) (m:=184) (by decide +kernel)).apply (z442Ok.routeTo (v:=(q120xLeft.drop 205)) (code:=0x015e015301510136012c012105660565011301120110047203bd0560010100fe00f800f400f2046d00f103b9046c00f0055d004100de00d905530552055100d0054c03a3003c00a8044d044b0392054100a2054000a0053d044804470538053504420440009500350438052f008f042c028000890528041b041904180523002a0029008400810416051e051d051c007f051605140512041400230333040d050c040c050b050a0076040a050605040502050004fe001d0407040604f004ef04ee04ed04ec04eb04e804e504e304e104df04dd04db04d904cd04cc040404cb04ca04c9006e04c504c304c204c004be04bc04b404b304b204b104b0040104ab040004a804a60068006703fd04a0049f049e0007005b028403fa005703f802c3028a02890281005603f5005503ea048202b2028703e503e403df03dd047f047e02a203d703d6004b004a03cf03cd0299047c047b027f03c703c6004800030293047704760047004500440001028b0042027d) (by decide +kernel) (by decide +kernel)) (z442Ok.routeTo (v:=(q120xRight.drop 205)) (code:=0x0162015f0152013a013701270569056801160115011104730563056201030102010000f500fc047000fb03bc046f00fa03bb00f900ea00e5055903b3055800d1054f054e003e039a044e044c00ad054800ac054700a1053f044a0449053e053604430441009a0037043a05320093042d008c008b0529041c041a05260524002d002b00850083041705210520051f03400517051505130415008004120410050f040f050e050d0077040b050705050503050104ff001f040804f904f804f704f604f504f404f304f104e604e404e204e004de04dc04da04d404d304d204d104d004cf006f04c604c4040204c104bf04bd04b904b804b704b604b504ad04ac04aa04a904a7006b006d03ff03fe04a204a100630062028503fc005803f9000500040282028303f703f603ef03eb02bc02bb028803e703e603e003de048002aa028603d903d803d203d103d003ce029c047d029b004903c903c8029604780297047a0479029200460002028c028d00430000) (by decide +kernel) (by decide +kernel))
def z450 : Cubes := (q134xInput.drop 261)
theorem z450Ok : Cover pMidSeven .post 251 z450 :=
  (q134xDone.slice (offset:=261) (m:=251) (by decide +kernel)).apply (z442Ok.routeTo (v:=(q134xLeft.drop 261)) (code:=0x01e901e701e501e301e101df01dd01db01d901d701d501d301d101cf01cd01cb01c901c701c501c301c101bf01bd01bb01b901b701b501b301b101af01ac01ab01a901a701a501a301a1019f019d019b01990197019501930191018f018d018b01890187018501830181017f017d017b01790177017501730171016f016d016b01690167016501630160015c0159015801560154014f014d014b0149014701450143013d013b01340128047405670117056403be0561046b03b803b600e600e300e100df03b200da00d703ae00cc055003ac00c200be054d045904580457054b03a00453054a0452054900aa054603990544054303940542038f053b0539038a00980388038503820533037d0531037a03780376053003730371036f036e052a036c03660362041d0527035b035803570354052503510350034e034803450342051a0518033a0339033604110020007a00790328032504fb001e0074001904d70316001704d604d504ce031004c700160014030904bb030700120306030002fe04ae000f006902f702f502f304a404a3006402ed02eb02e9049d005e005d049b02e402e202dd02db02d902d7049904960494005903fb049102d502d302d1048f02cd02cc048c048b02ca02c802c602c50487048502c102bf02bd048302b902b702b500530481005102af02ae02ac004d004c02a802a6) (by decide +kernel) (by decide +kernel)) (z442Ok.routeTo (v:=(q134xRight.drop 261)) (code:=0x01ea01e801e601e401e201e001de01dc01da01d801d601d401d201d001ce01cc01ca01c801c601c401c201c001be01bc01ba01b801b601b401b201b001ad01ae01aa01a801a601a401a201a0019e019c019a01980196019401920190018e018c018a01880186018401820180017e017c017a01780176017401720170016e016c016a0168016601640161015d015b015a015701550150014e014c014a014801460144013e013c013501290126011e01180114010f010e00ef00ee00e900e800e400e200e000dd00dc00d800cf00ce00cd00c800c400c000bf00ba03a700b900b300b100b000af039e00ae00ab00a700a500a4039500a30393009e009d053a05370099009603860534009400920091037b037903770375037403720370052c052b0423036703630088008700860359035a0356035503530352034f034a03470343051b0519033c033b0338007e0021007c007b0078032704fc03200075001a04d803170018007200710070031204c8030f0015030b030804ba0013006c030202ff04af0010006a02f902f602f404a50066006502ef02ec02ea02e800610060005c02e602e502df02dc02da02d8049a04970495005a0493049202d602d402d2049002cf02ce048e048d02cb02c902c7048a0488048602c202c002be03ee02ba02b802b6005402b10052005002b002ad004f004e02a902a7) (by decide +kernel) (by decide +kernel))
def z451 : Cubes := (q135xInput.drop 0)
theorem z451Ok : Cover pMidSeven .post 70 z451 :=
  (q135xDone.slice (offset:=0) (m:=70) (by decide +kernel)).apply (z442Ok.routeTo (v:=(q135xLeft.drop 0)) (code:=0x027502730271026f026d026b02690267026502630261025f025d025b02590257025502530251024f024d024b02490247024502430241023f023d023b02390237023502330231022f022d022b02290227022502230221021f021d021b02190217021502130211020f020d020b0209020702050203020101ff01fd01fb01f901f701f501f301f101ef01ed01eb) (by decide +kernel) (by decide +kernel)) (z442Ok.routeTo (v:=(q135xRight.drop 0)) (code:=0x0276027402720270026e026c026a02680266026402620260025e025c025a02580256025402520250024e024c024a02480246024402420240023e023c023a02380236023402320230022e022c022a02280226022402220220021e021c021a02180216021402120210020e020c020a0208020602040202020001fe01fc01fa01f801f601f401f201f001ee01ec) (by decide +kernel) (by decide +kernel))
def z452 : Cubes := (q148xInput.drop 256)
theorem z452Ok : Cover pMidSeven .post 188 z452 :=
  (q148xDone.slice (offset:=256) (m:=188) (by decide +kernel)).apply (z442Ok.routeTo (v:=(q148xLeft.drop 256)) (code:=0x0141013f013801320130012f012d012a01240122011f011c011a0119010c010a01080105010400fd055f03ba00f3046e00ec00eb03b503b40469055a004003b103b0055500d5055400d300d2003f046400c903ad04620460045e00c700c500c303a9045c00bb03a8045a03a500b700b6003d03a100b20455039f039c0451003a00a6044f0397039600390390038d038c038b009b0038038903870383043e043c037f0036037e037c043604340432043000900032042f052e052d042e042a0428042604240030002f036b0421036903650361035f041f035c002e002c034d034c0349034400270025033f033d0511051000240022040e0331032e032d032b032a03290324032104fd04fa04f204ea04e9001c001b031c04e7031a0318031403110403030d030a03040301001102fb02f8000d02f102ee000c000a049c02e102de00080498000602c403f303f1048403ec03e802b303e202ab03db02a502a3029f029e03d4029d03cb029a03c4029803c20294027e0290028e) (by decide +kernel) (by decide +kernel)) (z442Ok.routeTo (v:=(q148xRight.drop 256)) (code:=0x014201400139013303c00131012e012b012501230120011d011b03bf010d010b01090107010600ff047100f700f6055e00ed03b700e7055c046a055b046800db0557046700d6055600d403af0466046500cb00ca04630461045f03ab00c603aa00c1045d00bd00bc045b03a600b803a403a200b500b404560454039d039b003b00a90450054503980391009f053c038e0446009c0445009704440384043f043d03810380043b0439043704350433043100340033027c027b008e008d042b0429042704250031036d008a0422036a0368036403600420035e035d041e05220082034b0346002800260341033e0337033503340413007d03320330032f032c050905080326032303220409027a031f031e0405031d00730279031b0319031503130278030e030c0305030302fd02fc02fa000e02f202f002e7000b005f02e302e00009027702d0048903f403f203f003ed03e902b403e303e103dc03da02a402a102a003d503d303cc03ca03c503c3029503c104750291028f) (by decide +kernel) (by decide +kernel))
def z453 : Cubes := z443.append 30 z444
theorem z453Ok : Cover pMidSeven .post 149 z453 :=
  z443Ok.append z444Ok
def z454 : Cubes := z445.append 149 z446
theorem z454Ok : Cover pMidSeven .post 160 z454 :=
  z445Ok.append z446Ok
def z455 : Cubes := z447.append 14 z448
theorem z455Ok : Cover pMidSeven .post 16 z455 :=
  z447Ok.append z448Ok
def z456 : Cubes := z449.append 184 z450
theorem z456Ok : Cover pMidSeven .post 435 z456 :=
  z449Ok.append z450Ok
def z457 : Cubes := z451.append 70 z452
theorem z457Ok : Cover pMidSeven .post 258 z457 :=
  z451Ok.append z452Ok
def z458 : Cubes := z453.append 149 z454
theorem z458Ok : Cover pMidSeven .post 309 z458 :=
  z453Ok.append z454Ok
def z459 : Cubes := z455.append 16 z456
theorem z459Ok : Cover pMidSeven .post 451 z459 :=
  z455Ok.append z456Ok
def z460 : Cubes := z458.append 309 z459
theorem z460Ok : Cover pMidSeven .post 760 z460 :=
  z458Ok.append z459Ok
def z461 : Cubes := z460.append 760 z457
theorem z461Ok : Cover pMidSeven .post 1018 z461 :=
  z460Ok.append z457Ok
def z462 : Cubes := (q69xInput.drop 176)
theorem z462Ok : Cover pMidSeven .post 12 z462 :=
  (q69xDone.slice (a:=176) (m:=12) (by decide +kernel)).cover
def z463 : Cubes := (q92xInput.drop 149)
theorem z463Ok : Cover pMidSeven .post 107 z463 :=
  (q92xDone.slice (a:=149) (m:=107) (by decide +kernel)).cover
def z464 : Cubes := (q93xInput.drop 0)
theorem z464Ok : Cover pMidSeven .post 205 z464 :=
  (q93xDone.slice (a:=0) (m:=205) (by decide +kernel)).cover
def z465 : Cubes := (q96xInput.drop 23)
theorem z465Ok : Cover pMidSeven .post 8 z465 :=
  (q96xDone.slice (a:=23) (m:=8) (by decide +kernel)).cover
def z466 : Cubes := (q97xInput.drop 25)
theorem z466Ok : Cover pMidSeven .post 14 z466 :=
  (q97xDone.slice (a:=25) (m:=14) (by decide +kernel)).cover
def z467 : Cubes := (q100xInput.drop 7)
theorem z467Ok : Cover pMidSeven .post 1 z467 :=
  (q100xDone.slice (a:=7) (m:=1) (by decide +kernel)).cover
def z468 : Cubes := (q120xInput.drop 389)
theorem z468Ok : Cover pMidSeven .post 123 z468 :=
  (q120xDone.slice (offset:=389) (m:=123) (by decide +kernel)).apply (z461Ok.routeTo (v:=(q120xLeft.drop 389)) (code:=0x00cf02b702b602b502b400c800bd01fa02ad02a9009d009c01f9009a03f4008b008602a103ee03ec029d006803e303e2005a029503da03d9029303d803d703d603d5005303d3028e028c03c803c703c603c5028b028a03c4028903c301d8027e01d7027c03b50044004103aa03a903a803a7003b039c039902690398026803970396026201be038b000e003603810380000b0031037f024f01a9024b0008036e0246002f0244023c023b000300240361017a022f0229022802210359021d021c0020021402100356016c020e020a0351035002040203012a01ff034d034c034b0346034503420341014c014a014901480137001e0145) (by decide +kernel) (by decide +kernel)) (z461Ok.routeTo (v:=(q120xRight.drop 389)) (code:=0x00d702bb02ba02b902b800d000c601fc02b201fb009f00b100b0009e03f7008d008c02a203f103f0029f006903e603e5005b029a03df03de029803dd029703dc0296005d03db0051029003d203d103d003cf028f03ce03cd03cc03cb028503bc028303bb03ba0049004301ce027803b003af01c6039d03a3026d01c703a203a103a00263038d038c001101bb03870386000d003202520250024e0251000a01990249003002450240023f00290025023601430230022a035c035e035d0220021f01700215021803570172020f03520354035302060205001f0200034f034e016403480347034403430154014b033f033e000001460147) (by decide +kernel) (by decide +kernel))
def z469 : Cubes := (q121xInput.drop 0)
theorem z469Ok : Cover pMidSeven .post 65 z469 :=
  (q121xDone.slice (offset:=0) (m:=65) (by decide +kernel)).apply (z461Ok.routeTo (v:=(q121xLeft.drop 0)) (code:=0x033903380337033603310330032f032e032903280327032603210320031f031e031903180317031603110310030f030e03090308030703060301030002ff02fe02f902f802f702f602f102f002ef02ee02e902e802e702e602e102e002df02de02d702d602d502d402cf02ce02cd02cc02c702c602c502c400e202bf02be02bd02bc) (by decide +kernel) (by decide +kernel)) (z461Ok.routeTo (v:=(q121xRight.drop 0)) (code:=0x033d033c033b033a0335033403330332032d032c032b032a0325032403230322031d031c031b031a0315031403130312030d030c030b030a030503040303030202fd02fc02fb02fa02f502f402f302f202ed02ec02eb02ea02e502e402e302e202dc02db02da02d902d302d202d102d002cb02ca02c902c800e302c302c202c102c0) (by decide +kernel) (by decide +kernel))
def z470 : Cubes := (q135xInput.drop 70)
theorem z470Ok : Cover pMidSeven .post 184 z470 :=
  (q135xDone.slice (offset:=70) (m:=184) (by decide +kernel)).apply (z461Ok.routeTo (v:=(q135xLeft.drop 70)) (code:=0x01280126012401220120011e011c011a01180116011401120110010e010c010a0108010601040102010000fe00fc00fa00f600f400f200f000ee00ec00ea00e800e600e400e000de00dc00da00d800d500d300d100cd00cb00c902b000c102af02ae00be00bb00b802ac00b502ab02aa00b200ac00a900a600a300a00097009500930091008e008901f703ef008400820080007e001d01f401f3029e00730071006f006d01ee01ec03e401ea01e801e701e501e403e0005e001a01e201e103c901db03c1004a03c001d903b601d3001603b2003f003d026f026e039f039e026b026a01c40267039503930266026502640261025f01ba01b802590258025600330385025502530382000c01aa037d037b037901a4024d0377024c024a019e019c019a03720370019601940192036c0006002d002b02430190018e018c036a018b018901870185036700260184018201800365017f017d017b03620175035f035a0358021e01690168034901590153014f) (by decide +kernel) (by decide +kernel)) (z461Ok.routeTo (v:=(q135xRight.drop 70)) (code:=0x01290127012501230121011f011d011b01190117011501130111010f010d010b0109010701050103010100ff00fd00fb00f700f500f300f100ef00ed00eb00e900e700e500e100df00dd00db00d900d600d400d200ce00cc00ca00c400c300c200bf00c000bc00ba00b900b700b600b300b400ae00ab00a800a500a10099009600940092008f008a00880087008500830081007f007d007800770075007400720070006e006b006700660064006301e9006201e603e1005f005c00580056004f01dc03c2004b0047028203b701d5004503b30040003e03a503a4003a0039039b039a0132014101c301c203940392013101c002600035038a025a03880257003401b503840254038301b001ab037e037c037a01a501a303780376012e019f019d019b03730371019701950193036d0007002e002c002a0191018f018d036b0028018a0188018603680027023a0183018103660235017e017c036301760360035b0021013d016a013b034a015a01390150) (by decide +kernel) (by decide +kernel))
def z471 : Cubes := (q148xInput.drop 444)
theorem z471Ok : Cover pMidSeven .post 68 z471 :=
  (q148xDone.slice (offset:=444) (m:=68) (by decide +kernel)).apply (z461Ok.routeTo (v:=(q148xLeft.drop 444)) (code:=0x00380037038f038e01bf025c025b0010000f01b6038901b201b101ad01ac01a701a600090375037401a0036f01980247013f02410369023d0004023803640233023100010022013e0177022d022b0226022402220173021a021902160212016f016d013c020c03550208016701650201016201fd0160015e013a015b015701550151014d01380135) (by decide +kernel) (by decide +kernel)) (z461Ok.routeTo (v:=(q148xRight.drop 444)) (code:=0x001300120391039001c1025e025d01bd01bc01b901b701b401b301af01ae013001a801a2012f012d01a1012c0140024801440242012b023e000502390237023402320002002301790178022e022c0227022502230174021b0171021702130211016e016b020d020b0209020701660202016301fe0161015f015d015c015801560152014e03400136) (by decide +kernel) (by decide +kernel))
def z472 : Cubes := (q149xInput.drop 0)
theorem z472Ok : Cover pMidSeven .post 69 z472 :=
  (q149xDone.slice (offset:=0) (m:=69) (by decide +kernel)).apply (z461Ok.routeTo (v:=(q149xLeft.drop 0)) (code:=0x02dd02d802b302b100ad02a700a703f800a202a5009803f603f3009002a301f502a0007b007901f203ea01f003e803e7006c01ed01eb029b0060001b0299029403d401de005400520292029103ca028d004c001803bf03be0286028403b903b8027f01d6001703b401d1027a01cf03b103ae01cd01cc027503ab0274001500140273027101c80270026c) (by decide +kernel) (by decide +kernel)) (z461Ok.routeTo (v:=(q149xRight.drop 0)) (code:=0x00f900f800c700c500af02a800aa03f900a402a6009b02a403f501f803f201f603ed007c007a007603eb01f103e901ef001c006a0065029c006101e30059005701e001df0055001901dd00500134004e004d01da00480288028703bd004602810280027d01d4004201d2027b01d0027901330277027603ad01cb03ac01ca01c9003c0142027203a601c5) (by decide +kernel) (by decide +kernel))
def z473 : Cubes := z462.append 12 z463
theorem z473Ok : Cover pMidSeven .post 119 z473 :=
  z462Ok.append z463Ok
def z474 : Cubes := z464.append 205 z465
theorem z474Ok : Cover pMidSeven .post 213 z474 :=
  z464Ok.append z465Ok
def z475 : Cubes := z466.append 14 z467
theorem z475Ok : Cover pMidSeven .post 15 z475 :=
  z466Ok.append z467Ok
def z476 : Cubes := z468.append 123 z469
theorem z476Ok : Cover pMidSeven .post 188 z476 :=
  z468Ok.append z469Ok
def z477 : Cubes := z470.append 184 z471
theorem z477Ok : Cover pMidSeven .post 252 z477 :=
  z470Ok.append z471Ok
def z478 : Cubes := z473.append 119 z474
theorem z478Ok : Cover pMidSeven .post 332 z478 :=
  z473Ok.append z474Ok
def z479 : Cubes := z475.append 15 z476
theorem z479Ok : Cover pMidSeven .post 203 z479 :=
  z475Ok.append z476Ok
def z480 : Cubes := z477.append 252 z472
theorem z480Ok : Cover pMidSeven .post 321 z480 :=
  z477Ok.append z472Ok
def z481 : Cubes := z478.append 332 z479
theorem z481Ok : Cover pMidSeven .post 535 z481 :=
  z478Ok.append z479Ok
def z482 : Cubes := z481.append 535 z480
theorem z482Ok : Cover pMidSeven .post 856 z482 :=
  z481Ok.append z480Ok
def z483 : Cubes := (q69xInput.drop 188)
theorem z483Ok : Cover pMidSeven .post 5 z483 :=
  (q69xDone.slice (a:=188) (m:=5) (by decide +kernel)).cover
def z484 : Cubes := (q93xInput.drop 205)
theorem z484Ok : Cover pMidSeven .post 51 z484 :=
  (q93xDone.slice (a:=205) (m:=51) (by decide +kernel)).cover
def z485 : Cubes := (q94xInput.drop 0)
theorem z485Ok : Cover pMidSeven .post 172 z485 :=
  (q94xDone.slice (a:=0) (m:=172) (by decide +kernel)).cover
def z486 : Cubes := (q96xInput.drop 31)
theorem z486Ok : Cover pMidSeven .post 4 z486 :=
  (q96xDone.slice (a:=31) (m:=4) (by decide +kernel)).cover
def z487 : Cubes := (q97xInput.drop 39)
theorem z487Ok : Cover pMidSeven .post 4 z487 :=
  (q97xDone.slice (a:=39) (m:=4) (by decide +kernel)).cover
def z488 : Cubes := (q121xInput.drop 65)
theorem z488Ok : Cover pMidSeven .post 108 z488 :=
  (q121xDone.slice (offset:=65) (m:=108) (by decide +kernel)).apply (z482Ok.routeTo (v:=(q121xLeft.drop 65)) (code:=0x02cd02cb02c902c702c502c302c102bf02bd02bb02b90356008a000b02aa00090073006703540060005b029a02980297004b034d034c01c7034b034a0349003b03440343034203410340033f000801c0033d002e0338033501b30334026f0330026a0328032702690267000602650022031f031e031d031c031b031a03160260025f025e0004014e025702560255030d030c024d024c024b001a024302420239023802fb02350234001002f802f702f302f202f002ea02e9021d02e402e302e202de02dd02d902d802d70145021902d40144021702d1015c) (by decide +kernel) (by decide +kernel)) (z482Ok.routeTo (v:=(q121xRight.drop 65)) (code:=0x02ce02cc02ca02c802c602c402c202c002be02bc02ba03570092009101da000a0076007403550062006102a1029f029e00510353035203510350034f034e0041034601c3034801c203470284003c027c033e01bd03390273033a027203330332026b032c032b032a026c0027002301a103240323032202660321032003170261026302620021025d025c025902580310030f025202510250001e02470246023e023d023c023601830011022f02f902f502f4022a02ed02ec021e02e702e602e802e002df02db02da02dc000e021a02d5021802d202d3015e) (by decide +kernel) (by decide +kernel))
def z489 : Cubes := (q135xInput.drop 254)
theorem z489Ok : Cover pMidSeven .post 175 z489 :=
  (q135xDone.slice (offset:=254) (m:=175) (by decide +kernel)).apply (z482Ok.routeTo (v:=(q135xLeft.drop 254)) (code:=0x01400216021502140213013a01380134021202110210020f012e012c0127020e020d020c020b0121011f011b020a02090208020701150113010e020602050204020301080106010202020201020001ff00fc00fa00f501fe01fd01fc01fb00ef00ed00e901fa01f901f801f700e300e100dc01f601f501f401f300d600d400d001f201f101f001ef00ca00c800c301ee01ed01ec01eb00bd00bb00b601ea01e901e801e700af00ad00a801e601e501e401e300a200a0009c01e201e101e001df00960094008d01de01dd01dc01db00860084008001d901d801d701d6007a00780071006f01d501d401d301d201d101d000650063005e01cf01ce01cd01cc0055005301cb01ca01c9004201c6003e0345003801be0277027501ba01b6033601ae01aa026e032d032901a20318001f0314031301950311025a030e0192030a02530308024e0306018e030302ff001502fc017f02ee017a0175016b0169000c) (by decide +kernel) (by decide +kernel)) (z482Ok.routeTo (v:=(q135xRight.drop 254)) (code:=0x0141013f013e013d013c013b013901350133013201310130012f012d0128012601250124012301220120011c011a01190118011701160114010f010d010c010b010a0109010701030101010000ff00fe00fd00fb00f600f400f300f200f100f000ee00ea00e800e700e600e500e400e200dd00db00da00d900d800d700d500d100cf00ce00cd00cc00cb00c900c400c200c100c000bf00be00bc00b700b500b400b300b100b000ae00a900a700a600a500a400a300a1009d009b009a0099009800970095008e008c008b00890088008700850081007f007e007d007c007b007900720070006e006d006b006a0069006800660064005f005d005c005a005800560054004a0049004800430040003f003a003901bf0279027801bb01b8033701af01ac01a9002600250007031900200315019b01960312025b01940193030b02540309024f0307018f0189001700160186000f017c017b0146016c016a000d) (by decide +kernel) (by decide +kernel))
def z490 : Cubes := (q149xInput.drop 69)
theorem z490Ok : Cover pMidSeven .post 145 z490 :=
  (q149xDone.slice (offset:=69) (m:=145) (by decide +kernel)).apply (z482Ok.routeTo (v:=(q149xLeft.drop 69)) (code:=0x0142013601590129011d015801100104015700f700eb015600de00d2015500c502b800b802b7015400aa02b502b3009e02b1015302af008f02ad02ab008202a8015202a702a502a402a2029d029b029600570151004f004d02940292004c01c8028f028d00450044028a01c501c402870285028201c1027f027d0036003400320150002f027a033b027401bc01b901b5002d002b0029033101b201b001ab032f032e01a501a4032501a3014f019e019d0005019c019801970003001c0190018d001b014d03050304024803020244030100010018030002fe023f02fd023a02370014001202fa02320230022d022b01810180022802260224022202f102ef0220021f017801760174017202e10170016f016d016702d60164016202d0015f015d02cf) (by decide +kernel) (by decide +kernel)) (z482Ok.routeTo (v:=(q149xRight.drop 69)) (code:=0x01430137012b012a011e01120111010500f900f800ec00e000df00d300c700c600ba00b900b200ac00ab02b602b4009f02b2009302b0009002ae02ac008302a90077007502a6006c02a302a0029c0299005900520050004e02950293029100470290028e0046028c028b003d028902880286028302810280027e00370035003300310030027b0276033c0271027001b701b4002c002a014b002801b101ad01a8026d01a701a603260268002401a0019f0264014a019a01990191001d0149024a0002015a018c018b0249018a02450188018700190148024102400147023b018500000013018402330231022e022c018202f60229022702250223017e017d022102eb0179017702e501730171021c021b016e016801660165016301610160014c015b) (by decide +kernel) (by decide +kernel))
def z491 : Cubes := z483.append 5 z484
theorem z491Ok : Cover pMidSeven .post 56 z491 :=
  z483Ok.append z484Ok
def z492 : Cubes := z485.append 172 z486
theorem z492Ok : Cover pMidSeven .post 176 z492 :=
  z485Ok.append z486Ok
def z493 : Cubes := z487.append 4 z488
theorem z493Ok : Cover pMidSeven .post 112 z493 :=
  z487Ok.append z488Ok
def z494 : Cubes := z489.append 175 z490
theorem z494Ok : Cover pMidSeven .post 320 z494 :=
  z489Ok.append z490Ok
def z495 : Cubes := z491.append 56 z492
theorem z495Ok : Cover pMidSeven .post 232 z495 :=
  z491Ok.append z492Ok
def z496 : Cubes := z493.append 112 z494
theorem z496Ok : Cover pMidSeven .post 432 z496 :=
  z493Ok.append z494Ok
def z497 : Cubes := z495.append 232 z496
theorem z497Ok : Cover pMidSeven .post 664 z497 :=
  z495Ok.append z496Ok
def z498 : Cubes := (q94xInput.drop 172)
theorem z498Ok : Cover pMidSeven .post 84 z498 :=
  (q94xDone.slice (a:=172) (m:=84) (by decide +kernel)).cover
def z499 : Cubes := (q95xInput.drop 0)
theorem z499Ok : Cover pMidSeven .post 141 z499 :=
  (q95xDone.slice (a:=0) (m:=141) (by decide +kernel)).cover
def z500 : Cubes := (q96xInput.drop 35)
theorem z500Ok : Cover pMidSeven .post 8 z500 :=
  (q96xDone.slice (a:=35) (m:=8) (by decide +kernel)).cover
def z501 : Cubes := (q97xInput.drop 43)
theorem z501Ok : Cover pMidSeven .post 3 z501 :=
  (q97xDone.slice (a:=43) (m:=3) (by decide +kernel)).cover
def z502 : Cubes := (q121xInput.drop 173)
theorem z502Ok : Cover pMidSeven .post 63 z502 :=
  (q121xDone.slice (offset:=173) (m:=63) (by decide +kernel)).apply (z497Ok.routeTo (v:=(q121xLeft.drop 173)) (code:=0x02850282027f0045027b02780148002f027402730271027001850268026702660264017f017e025e0137025d025c025b001402500178017302440243023e0118016e016d016c016a0238023701620232023101610160015f022902270222022100eb021c021b021a015c0217015b0214021302100159020e020b00ea0208) (by decide +kernel) (by decide +kernel)) (z497Ok.routeTo (v:=(q121xRight.drop 173)) (code:=0x0287014c02810050027d027a014a00300276027501450272026d026c026b026a0269018101800263026202610260025f00170254025301740248024701700119016f0171023f016b023b023a023502340233022d022a022c022b022e022402230005021e021d021f015d021800fb021502160211015a020f020c01580209) (by decide +kernel) (by decide +kernel))
def z503 : Cubes := (q135xInput.drop 429)
theorem z503Ok : Cover pMidSeven .post 83 z503 :=
  (q135xDone.slice (offset:=429) (m:=83) (by decide +kernel)).apply (z497Ok.routeTo (v:=(q135xLeft.drop 429)) (code:=0x01e701e601e501e400a8029001e101e001df01de01dd009c028e01d60091028d01cf0085028b01cc01cb01ca01c901c8007a028a01c501c401c301c201c1006e028801ba0063028601b30058028301b001af01ac004d028001a901a801a50041027c019e0038027901970147002700250144013f013d013b01390018013801350133013101300179000f024900010120011e011c011a0240023c010f023901040102015e00f2) (by decide +kernel) (by decide +kernel)) (z497Ok.routeTo (v:=(q135xRight.drop 429)) (code:=0x00ad00ac015300ab00aa00a600a300a200a1015200a0009e009a00940093008f0089008700830080007f007e014f007d007c0078007500740073014e00720070006c006600650061005c005a0056005300520051004f004b0048004700460043003f003b003a00360032002e002800260024001c013e013c013a00190016013601340015001202510010017700020121011f011d011b0241023d011000e60105010300e500e4) (by decide +kernel) (by decide +kernel))
def z504 : Cubes := (q136xInput.drop 0)
theorem z504Ok : Cover pMidSeven .post 15 z504 :=
  (q136xDone.slice (offset:=0) (m:=15) (by decide +kernel)).apply (z497Ok.routeTo (v:=(q136xLeft.drop 0)) (code:=0x00e10297020000d6029601f900ca029401f200bf029301eb00b3029101e8) (by decide +kernel) (by decide +kernel)) (z497Ok.routeTo (v:=(q136xRight.drop 0)) (code:=0x00e300df00d900d800d400ce00cc00c800c200c100bd00b700b500b100ae) (by decide +kernel) (by decide +kernel))
def z505 : Cubes := (q149xInput.drop 214)
theorem z505Ok : Cover pMidSeven .post 171 z505 :=
  (q149xDone.slice (offset:=214) (m:=171) (by decide +kernel)).apply (z497Ok.routeTo (v:=(q149xLeft.drop 214)) (code:=0x00e000dd020500db02030157020100d500d201fe00d001fc015601fa029500c900c601f700c401f5015501f300be00bb01f000b901ee015401ec029200b200af01e900a700a401e2028f009b009801db009601d9015101d70090008d01d4008b01d2015001d0028c0084008101cd0079007601c60289006d006a01bf006801bd014d01bb0062005f01b8005d01b601b402840057005401b101ad004c004901aa01a6027e0040003d01a3014b01a1019f00370034019c0149019a01980277002c0195002a01930191018f0029018d0022018b014301890141018800200186026e001d001a01830182025902580257012f017d017b012d017a024f012a00110004024c0128024a017501260246024501720003024201160000000c000a01130111016801660164010d01630008000602360109022f010702280225022000ff021900fc00f9021200f600f4020d00f000ee020a020700e8) (by decide +kernel) (by decide +kernel)) (z497Ok.routeTo (v:=(q149xRight.drop 214)) (code:=0x00e200de020600dc020400da020200d700d301ff00d101fd00cf01fb00cd00cb00c701f800c501f600c301f400c000bc01f100ba01ef00b801ed00b600b400b001ea00a900a501e3009f009d009901dc009701da009501d80092008e01d5008c01d3008a01d100880086008201ce007b007701c70071006f006b01c0006901be006701bc0064006001b9005e01b701b5005b0059005501b201ae004e004a01ab01a700440042003e01a4003c01a201a000390035019d0033019b01990031002d0196002b0194019201900146018e0023018c0021018a01420140026f0187001f001e001b01840265025a0132001302560255017c012e0252012c012b024e024d00e7024b0129017601270125012401230122000e01170115000d000b01140112016901670165010e010c00090007010b010a02300108010602260101010000fe00fd00fa00f800f700f500f300f100ef00ed00ec00e9) (by decide +kernel) (by decide +kernel))
def z506 : Cubes := z498.append 84 z499
theorem z506Ok : Cover pMidSeven .post 225 z506 :=
  z498Ok.append z499Ok
def z507 : Cubes := z500.append 8 z501
theorem z507Ok : Cover pMidSeven .post 11 z507 :=
  z500Ok.append z501Ok
def z508 : Cubes := z502.append 63 z503
theorem z508Ok : Cover pMidSeven .post 146 z508 :=
  z502Ok.append z503Ok
def z509 : Cubes := z504.append 15 z505
theorem z509Ok : Cover pMidSeven .post 186 z509 :=
  z504Ok.append z505Ok
def z510 : Cubes := z506.append 225 z507
theorem z510Ok : Cover pMidSeven .post 236 z510 :=
  z506Ok.append z507Ok
def z511 : Cubes := z508.append 146 z509
theorem z511Ok : Cover pMidSeven .post 332 z511 :=
  z508Ok.append z509Ok
def z512 : Cubes := z510.append 236 z511
theorem z512Ok : Cover pMidSeven .post 568 z512 :=
  z510Ok.append z511Ok
def z513 : Cubes := (q95xInput.drop 141)
theorem z513Ok : Cover pMidSeven .post 26 z513 :=
  (q95xDone.slice (a:=141) (m:=26) (by decide +kernel)).cover
def z514 : Cubes := (q96xInput.drop 43)
theorem z514Ok : Cover pMidSeven .post 5 z514 :=
  (q96xDone.slice (a:=43) (m:=5) (by decide +kernel)).cover
def z515 : Cubes := (q97xInput.drop 46)
theorem z515Ok : Cover pMidSeven .post 1 z515 :=
  (q97xDone.slice (a:=46) (m:=1) (by decide +kernel)).cover
def z516 : Cubes := (q121xInput.drop 236)
theorem z516Ok : Cover pMidSeven .post 37 z516 :=
  (q121xDone.slice (offset:=236) (m:=37) (by decide +kernel)).apply (z512Ok.routeTo (v:=(q121xLeft.drop 236)) (code:=0x018701810173016d015f0159014f0149002401ca01c900e801c301c2013c000701bd01bc013a00e60137013100eb01a501a401a301a20100019c012d00fa01990196019300e2019000e1) (by decide +kernel) (by decide +kernel)) (z512Ok.routeTo (v:=(q121xRight.drop 236)) (code:=0x018a0184017a01700166015c0154014c014701d201d10011011a01c40140000801c001bf01be000501390132012f01a6013001a701aa0101019e012e012c019a01970194012b019100ed) (by decide +kernel) (by decide +kernel))
def z517 : Cubes := (q136xInput.drop 15)
theorem z517Ok : Cover pMidSeven .post 90 z517 :=
  (q136xDone.slice (offset:=15) (m:=90) (by decide +kernel)).apply (z512Ok.routeTo (v:=(q136xLeft.drop 15)) (code:=0x00de00d900d500d300d100cf00cd00cb00c700c200be00bc00ba00b800b600b400b000ab00a700a500a300a1009f009d009900940090008e008c008a008800860082007d00790077007500730071006f006b006600620060005e005c005a0058005401eb004f01e70127004a0048004600440042003e00390124003400320030002e002c002900260021001e001c001a0018001600120112000e000c000a011001ba01b801b701b501b301b1010d0135010b0103) (by decide +kernel) (by decide +kernel)) (z512Ok.routeTo (v:=(q136xRight.drop 15)) (code:=0x00e000db00d600d400d200d000ce00cc00c900c400bf00bd00bb00b900b700b500b200ad00a800a600a400a200a0009e009b00960091008f008d008b008900870084007f007a00780076007400720070006d006800630061005f005d005b00590056012900510128004c004b00490047004500430040003b0036003500330031002f002d002a00280023001f001d001b0019001700130010000f000d000b011101bb01b9000601b6010f01b2010e0136010c0104) (by decide +kernel) (by decide +kernel))
def z518 : Cubes := (q149xInput.drop 385)
theorem z518Ok : Cover pMidSeven .post 127 z518 :=
  (q149xDone.slice (offset:=385) (m:=127) (by decide +kernel)).apply (z512Ok.routeTo (v:=(q149xLeft.drop 385)) (code:=0x017d017b00a90179021502140176017402130097017202110210020d020c0092016f020a02090206020502040080016c0202020101690167007b016501ff01fe0162016001fd0069015e01fb01fa01f701f60064015b01f401f3012a01f001ef0052015801ed01ec0155004d015301e901e8015001e6003c014e01e401e3012601e00037014b01de01dd012501da01d90025014801d601d5012101d30020014501ce01cd011f01cb01c801c7011e011d0143011b01410119011601150113013d01c1013b01b401af0003000101ae013301ad010801ab01a901a8010501a0019f00ff019d019b00fb00f8019800f500f3019500f100f00192018f018e018d) (by decide +kernel) (by decide +kernel)) (z512Ok.routeTo (v:=(q149xRight.drop 385)) (code:=0x017e017c00ac00aa0216017801770175009c009a009802120171020f020e00950093020b016e020802070085008300810203016b016a0168007e007c0200016401630161006e006c006a01fc015d01f901f80067006501f5015a01f201f100570055005301ee015701560050004e01ea015201510041003f003d01e5014d01e201e1003a003801df014a01dc01db002b0027012301d801d7012201d40022014601d001cf012001cc00150014014401c601c5011c0142013f011801170114013e000900e7013801b00004000200000134010a010901ac00e50107010601a1010200e400fe00fd00fc00f900f700f600f400f200ea00e300ef00ee00ec00e9) (by decide +kernel) (by decide +kernel))
def z519 : Cubes := (q150xInput.drop 0)
theorem z519Ok : Cover pMidSeven .post 30 z519 :=
  (q150xDone.slice (offset:=0) (m:=30) (by decide +kernel)).apply (z512Ok.routeTo (v:=(q150xLeft.drop 0)) (code:=0x00dc018c023602350232023100d70189022f022e022b022a022900c50186022702260223022200c001830220021f021c021b021a00ae018002180217) (by decide +kernel) (by decide +kernel)) (z512Ok.routeTo (v:=(q150xRight.drop 0)) (code:=0x00df00dd0237018b0234023300da00d802300188022d022c00ca00c800c6022801850225022400c300c102210182021e021d00b300b100af0219017f) (by decide +kernel) (by decide +kernel))
def z520 : Cubes := z513.append 26 z514
theorem z520Ok : Cover pMidSeven .post 31 z520 :=
  z513Ok.append z514Ok
def z521 : Cubes := z515.append 1 z516
theorem z521Ok : Cover pMidSeven .post 38 z521 :=
  z515Ok.append z516Ok
def z522 : Cubes := z517.append 90 z518
theorem z522Ok : Cover pMidSeven .post 217 z522 :=
  z517Ok.append z518Ok
def z523 : Cubes := z520.append 31 z521
theorem z523Ok : Cover pMidSeven .post 69 z523 :=
  z520Ok.append z521Ok
def z524 : Cubes := z522.append 217 z519
theorem z524Ok : Cover pMidSeven .post 247 z524 :=
  z522Ok.append z519Ok
def z525 : Cubes := z523.append 69 z524
theorem z525Ok : Cover pMidSeven .post 316 z525 :=
  z523Ok.append z524Ok
def z526 : Cubes := (q95xInput.drop 167)
theorem z526Ok : Cover pMidSeven .post 18 z526 :=
  (q95xDone.slice (a:=167) (m:=18) (by decide +kernel)).cover
def z527 : Cubes := (q96xInput.drop 48)
theorem z527Ok : Cover pMidSeven .post 5 z527 :=
  (q96xDone.slice (a:=48) (m:=5) (by decide +kernel)).cover
def z528 : Cubes := (q97xInput.drop 47)
theorem z528Ok : Cover pMidSeven .post 1 z528 :=
  (q97xDone.slice (a:=47) (m:=1) (by decide +kernel)).cover
def z529 : Cubes := (q121xInput.drop 273)
theorem z529Ok : Cover pMidSeven .post 55 z529 :=
  (q121xDone.slice (offset:=273) (m:=55) (by decide +kernel)).apply (z525Ok.routeTo (v:=(q121xLeft.drop 273)) (code:=0x013301320131013001260125012401230119011801170116010c010b010a010900ff00fe00fd00fc00f200f100f000ef00e600e500e4006b00da00d900d800d700cd00cc00cb00ca000500bf00be0031004a0049004800ba004600b500b000ac002600a9002500a800a600a3001a) (by decide +kernel) (by decide +kernel)) (z525Ok.routeTo (v:=(q121xRight.drop 273)) (code:=0x0139013801370136012c012b012a0129011f011e011d011c011201110110010f010501040103010200f800f700f600f500eb00ea00e9006d00e000df00de00dd00d300d200d100d0000600c400c3004c004b00bb004e004d004700b600b300ae002700aa002800ab00a700a40022) (by decide +kernel) (by decide +kernel))
def z530 : Cubes := (q136xInput.drop 105)
theorem z530Ok : Cover pMidSeven .post 39 z530 :=
  (q136xDone.slice (offset:=105) (m:=39) (by decide +kernel)).apply (z525Ok.routeTo (v:=(q136xLeft.drop 105)) (code:=0x009e013a009d01340096012d00950127008e0120008d011a008601130085010d007e0106007d0100007600f9007500f3006e00ec006c00e7005c003a000700c5000300c0003700010035003300ad) (by decide +kernel) (by decide +kernel)) (z525Ok.routeTo (v:=(q136xRight.drop 105)) (code:=0x0019013b001801350017012e00160128001501210014011b001301140012010e0011010700100101000f00fa000e00f4000d00ed000c00e8001e003b000800c6000400c100380002000000340029) (by decide +kernel) (by decide +kernel))
def z531 : Cubes := (q150xInput.drop 30)
theorem z531Ok : Cover pMidSeven .post 64 z531 :=
  (q150xDone.slice (offset:=30) (m:=64) (by decide +kernel)).apply (z525Ok.routeTo (v:=(q150xLeft.drop 30)) (code:=0x009c009a0098012f0094009200900122008c008a008801150084008200800108007c007a007800fb00740072007000ee006a0068006600e300e200e100dc00db00620060005e00d600d500d400cf00ce0058005600c900c800c700c20053005100bd00bc004f00b900b700b400b1002d002b00af004500a500a200a100a0009f) (by decide +kernel) (by decide +kernel)) (z525Ok.routeTo (v:=(q150xRight.drop 30)) (code:=0x0044009b00990097004300930091008f0042008b00890087004100830081007f0040007b00790077003f00730071006f003e006900670065000b0064000a0063003d0061005f005d0009005b003c005a005900570055001d00540039003600520050001c0032003000b8002f00b2002e002c002a001b0024002300210020001f) (by decide +kernel) (by decide +kernel))
def z532 : Cubes := z526.append 18 z527
theorem z532Ok : Cover pMidSeven .post 23 z532 :=
  z526Ok.append z527Ok
def z533 : Cubes := z528.append 1 z529
theorem z533Ok : Cover pMidSeven .post 56 z533 :=
  z528Ok.append z529Ok
def z534 : Cubes := z530.append 39 z531
theorem z534Ok : Cover pMidSeven .post 103 z534 :=
  z530Ok.append z531Ok
def z535 : Cubes := z532.append 23 z533
theorem z535Ok : Cover pMidSeven .post 79 z535 :=
  z532Ok.append z533Ok
def z536 : Cubes := z535.append 79 z534
theorem z536Ok : Cover pMidSeven .post 182 z536 :=
  z535Ok.append z534Ok
def z537 : Cubes := (q95xInput.drop 185)
theorem z537Ok : Cover pMidSeven .post 3 z537 :=
  (q95xDone.slice (a:=185) (m:=3) (by decide +kernel)).cover
def z538 : Cubes := (q96xInput.drop 53)
theorem z538Ok : Cover pMidSeven .post 6 z538 :=
  (q96xDone.slice (a:=53) (m:=6) (by decide +kernel)).cover
def z539 : Cubes := (q99xInput.drop 0)
theorem z539Ok : Cover pMidSeven .post 12 z539 :=
  (q99xDone.slice (a:=0) (m:=12) (by decide +kernel)).cover
def z540 : Cubes := (q121xInput.drop 328)
theorem z540Ok : Cover pMidSeven .post 28 z540 :=
  (q121xDone.slice (offset:=328) (m:=28) (by decide +kernel)).apply (z536Ok.routeTo (v:=(q121xLeft.drop 328)) (code:=0x00730072006f006e006b006a0067006600630062005f005e005b005a009700960001008f008e00570055005400000051007e007d004f001d) (by decide +kernel) (by decide +kernel)) (z536Ok.routeTo (v:=(q121xRight.drop 328)) (code:=0x0075007400710070006d006c006900680065006400610060005d005c00990098005900910090008a002a005600520084007f0080007b001f) (by decide +kernel) (by decide +kernel))
def z541 : Cubes := (q136xInput.drop 144)
theorem z541Ok : Cover pMidSeven .post 23 z541 :=
  (q136xDone.slice (offset:=144) (m:=23) (by decide +kernel)).apply (z536Ok.routeTo (v:=(q136xLeft.drop 144)) (code:=0x0010004d004b000e00490047000c0045000a0041003f0008003d000600390037003500020031002f002d002b0028) (by decide +kernel) (by decide +kernel)) (z536Ok.routeTo (v:=(q136xRight.drop 144)) (code:=0x0011004e004c000f004a0048000d0046000b004200400009003e0007003a00380036000300320030002e002c0029) (by decide +kernel) (by decide +kernel))
def z542 : Cubes := (q150xInput.drop 94)
theorem z542Ok : Cover pMidSeven .post 40 z542 :=
  (q150xDone.slice (offset:=94) (m:=40) (by decide +kernel)).apply (z536Ok.routeTo (v:=(q150xLeft.drop 94)) (code:=0x00b400b200b000ae004300ac00aa00a800a6003b00a400a200a0009e00040033009c009a00940092008d008b0089008800870085008300270025002300810021007c001e001b007a0079007800770076) (by decide +kernel) (by decide +kernel)) (z536Ok.routeTo (v:=(q150xRight.drop 94)) (code:=0x00b500b300b100af004400ad00ab00a900a7003c00a500a300a1009f00050034009d009b009500930058008c001600150053008600500014002600240082002200200013001c001a0019001800120017) (by decide +kernel) (by decide +kernel))
def z543 : Cubes := z537.append 3 z538
theorem z543Ok : Cover pMidSeven .post 9 z543 :=
  z537Ok.append z538Ok
def z544 : Cubes := z539.append 12 z540
theorem z544Ok : Cover pMidSeven .post 40 z544 :=
  z539Ok.append z540Ok
def z545 : Cubes := z541.append 23 z542
theorem z545Ok : Cover pMidSeven .post 63 z545 :=
  z541Ok.append z542Ok
def z546 : Cubes := z543.append 9 z544
theorem z546Ok : Cover pMidSeven .post 49 z546 :=
  z543Ok.append z544Ok
def z547 : Cubes := z546.append 49 z545
theorem z547Ok : Cover pMidSeven .post 112 z547 :=
  z546Ok.append z545Ok
def z548 : Cubes := (q96xInput.drop 59)
theorem z548Ok : Cover pMidSeven .post 1 z548 :=
  (q96xDone.slice (a:=59) (m:=1) (by decide +kernel)).cover
def z549 : Cubes := (q99xInput.drop 12)
theorem z549Ok : Cover pMidSeven .post 3 z549 :=
  (q99xDone.slice (a:=12) (m:=3) (by decide +kernel)).cover
def z550 : Cubes := (q121xInput.drop 356)
theorem z550Ok : Cover pMidSeven .post 6 z550 :=
  (q121xDone.slice (offset:=356) (m:=6) (by decide +kernel)).apply (z547Ok.routeTo (v:=(q121xLeft.drop 356)) (code:=0x0000001c005800530018004e) (by decide +kernel) (by decide +kernel)) (z547Ok.routeTo (v:=(q121xRight.drop 356)) (code:=0x0020001d0059005500500016) (by decide +kernel) (by decide +kernel))
def z551 : Cubes := (q136xInput.drop 167)
theorem z551Ok : Cover pMidSeven .post 8 z551 :=
  (q136xDone.slice (offset:=167) (m:=8) (by decide +kernel)).apply (z547Ok.routeTo (v:=(q136xLeft.drop 167)) (code:=0x00130010000d00610021001e00190054) (by decide +kernel) (by decide +kernel)) (z547Ok.routeTo (v:=(q136xRight.drop 167)) (code:=0x00140011000e00020022001f001a0008) (by decide +kernel) (by decide +kernel))
def z552 : Cubes := (q150xInput.drop 134)
theorem z552Ok : Cover pMidSeven .post 42 z552 :=
  (q150xDone.slice (offset:=134) (m:=42) (by decide +kernel)).apply (z547Ok.routeTo (v:=(q150xLeft.drop 134)) (code:=0x0047002f0045006e0044002d0042006c0041002b006b0069003f0029003d0067003c002700660064003a00250038006200230060005e00360034005c0032005a003100560051004f004d004c004b004a00490048) (by decide +kernel) (by decide +kernel)) (z547Ok.routeTo (v:=(q150xRight.drop 134)) (code:=0x001200300046006f000f002e0043006d000c002c0040006a000b002a003e0068000a0028003b0065000900260039006300240037005f00010035005d0033005b001b005700520017001500070006000500040003) (by decide +kernel) (by decide +kernel))
def z553 : Cubes := z548.append 1 z549
theorem z553Ok : Cover pMidSeven .post 4 z553 :=
  z548Ok.append z549Ok
def z554 : Cubes := z550.append 6 z551
theorem z554Ok : Cover pMidSeven .post 14 z554 :=
  z550Ok.append z551Ok
def z555 : Cubes := z553.append 4 z554
theorem z555Ok : Cover pMidSeven .post 18 z555 :=
  z553Ok.append z554Ok
def z556 : Cubes := z555.append 18 z552
theorem z556Ok : Cover pMidSeven .post 60 z556 :=
  z555Ok.append z552Ok
def z557 : Cubes := (q96xInput.drop 60)
theorem z557Ok : Cover pMidSeven .post 5 z557 :=
  (q96xDone.slice (a:=60) (m:=5) (by decide +kernel)).cover
def z558 : Cubes := (q99xInput.drop 15)
theorem z558Ok : Cover pMidSeven .post 9 z558 :=
  (q99xDone.slice (a:=15) (m:=9) (by decide +kernel)).cover
def z559 : Cubes := (q121xInput.drop 362)
theorem z559Ok : Cover pMidSeven .post 3 z559 :=
  (q121xDone.slice (offset:=362) (m:=3) (by decide +kernel)).apply (z556Ok.routeTo (v:=(q121xLeft.drop 362)) (code:=0x000a00150013) (by decide +kernel) (by decide +kernel)) (z556Ok.routeTo (v:=(q121xRight.drop 362)) (code:=0x000b00160014) (by decide +kernel) (by decide +kernel))
def z560 : Cubes := (q136xInput.drop 175)
theorem z560Ok : Cover pMidSeven .post 1 z560 :=
  (q136xDone.slice (offset:=175) (m:=1) (by decide +kernel)).apply (z556Ok.routeTo (v:=(q136xLeft.drop 175)) (code:=0x0007) (by decide +kernel) (by decide +kernel)) (z556Ok.routeTo (v:=(q136xRight.drop 175)) (code:=0x0008) (by decide +kernel) (by decide +kernel))
def z561 : Cubes := (q150xInput.drop 176)
theorem z561Ok : Cover pMidSeven .post 26 z561 :=
  (q150xDone.slice (offset:=176) (m:=26) (by decide +kernel)).apply (z556Ok.routeTo (v:=(q150xLeft.drop 176)) (code:=0x0011003a0038001000360034000f00320030002e002c002a00280026002400230021000d001e000c001c001a0019001800170012) (by decide +kernel) (by decide +kernel)) (z556Ok.routeTo (v:=(q150xRight.drop 176)) (code:=0x0003003b0039000200370035000100330031002f002d002b002900270025000e00220020001f0009001d001b0006000500040000) (by decide +kernel) (by decide +kernel))
def z562 : Cubes := z557.append 5 z558
theorem z562Ok : Cover pMidSeven .post 14 z562 :=
  z557Ok.append z558Ok
def z563 : Cubes := z559.append 3 z560
theorem z563Ok : Cover pMidSeven .post 4 z563 :=
  z559Ok.append z560Ok
def z564 : Cubes := z562.append 14 z563
theorem z564Ok : Cover pMidSeven .post 18 z564 :=
  z562Ok.append z563Ok
def z565 : Cubes := z564.append 18 z561
theorem z565Ok : Cover pMidSeven .post 44 z565 :=
  z564Ok.append z561Ok
def z566 : Cubes := (q95xInput.drop 188)
theorem z566Ok : Cover pMidSeven .post 1 z566 :=
  (q95xDone.slice (a:=188) (m:=1) (by decide +kernel)).cover
def z567 : Cubes := (q96xInput.drop 65)
theorem z567Ok : Cover pMidSeven .post 9 z567 :=
  (q96xDone.slice (a:=65) (m:=9) (by decide +kernel)).cover
def z568 : Cubes := (q136xInput.drop 176)
theorem z568Ok : Cover pMidSeven .post 3 z568 :=
  (q136xDone.slice (offset:=176) (m:=3) (by decide +kernel)).apply (z565Ok.routeTo (v:=(q136xLeft.drop 176)) (code:=0x000900070005) (by decide +kernel) (by decide +kernel)) (z565Ok.routeTo (v:=(q136xRight.drop 176)) (code:=0x000a00080006) (by decide +kernel) (by decide +kernel))
def z569 : Cubes := (q150xInput.drop 202)
theorem z569Ok : Cover pMidSeven .post 19 z569 :=
  (q150xDone.slice (offset:=202) (m:=19) (by decide +kernel)).apply (z565Ok.routeTo (v:=(q150xLeft.drop 202)) (code:=0x002b002900280026002500230021001f001d001b001900170016001500140013000f000e0012) (by decide +kernel) (by decide +kernel)) (z565Ok.routeTo (v:=(q150xRight.drop 202)) (code:=0x000d002a000c0027000b002400220020001e001c001a00180011001000040003000200010000) (by decide +kernel) (by decide +kernel))
def z570 : Cubes := z566.append 1 z567
theorem z570Ok : Cover pMidSeven .post 10 z570 :=
  z566Ok.append z567Ok
def z571 : Cubes := z568.append 3 z569
theorem z571Ok : Cover pMidSeven .post 22 z571 :=
  z568Ok.append z569Ok
def z572 : Cubes := z570.append 10 z571
theorem z572Ok : Cover pMidSeven .post 32 z572 :=
  z570Ok.append z571Ok
def z573 : Cubes := (q96xInput.drop 74)
theorem z573Ok : Cover pMidSeven .post 10 z573 :=
  (q96xDone.slice (a:=74) (m:=10) (by decide +kernel)).cover
def z574 : Cubes := (q98xInput.drop 0)
theorem z574Ok : Cover pMidSeven .post 6 z574 :=
  (q98xDone.slice (a:=0) (m:=6) (by decide +kernel)).cover
def z575 : Cubes := (q150xInput.drop 221)
theorem z575Ok : Cover pMidSeven .post 16 z575 :=
  (q150xDone.slice (offset:=221) (m:=16) (by decide +kernel)).apply (z572Ok.routeTo (v:=(q150xLeft.drop 221)) (code:=0x001e001c001a0019001800170016001500140013001200110010000f000e000d) (by decide +kernel) (by decide +kernel)) (z572Ok.routeTo (v:=(q150xRight.drop 221)) (code:=0x001f001d001b000c000b000a0000000900080007000600050004000300020001) (by decide +kernel) (by decide +kernel))
def z576 : Cubes := z573.append 10 z574
theorem z576Ok : Cover pMidSeven .post 16 z576 :=
  z573Ok.append z574Ok
def z577 : Cubes := z576.append 16 z575
theorem z577Ok : Cover pMidSeven .post 32 z577 :=
  z576Ok.append z575Ok
def z578 : Cubes := (q96xInput.drop 84)
theorem z578Ok : Cover pMidSeven .post 10 z578 :=
  (q96xDone.slice (a:=84) (m:=10) (by decide +kernel)).cover
def z579 : Cubes := (q98xInput.drop 6)
theorem z579Ok : Cover pMidSeven .post 6 z579 :=
  (q98xDone.slice (a:=6) (m:=6) (by decide +kernel)).cover
def z580 : Cubes := (q150xInput.drop 237)
theorem z580Ok : Cover pMidSeven .post 16 z580 :=
  (q150xDone.slice (offset:=237) (m:=16) (by decide +kernel)).apply (z577Ok.routeTo (v:=(q150xLeft.drop 237)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z577Ok.routeTo (v:=(q150xRight.drop 237)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z581 : Cubes := z578.append 10 z579
theorem z581Ok : Cover pMidSeven .post 16 z581 :=
  z578Ok.append z579Ok
def z582 : Cubes := z581.append 16 z580
theorem z582Ok : Cover pMidSeven .post 32 z582 :=
  z581Ok.append z580Ok
def z583 : Cubes := (q96xInput.drop 94)
theorem z583Ok : Cover pMidSeven .post 10 z583 :=
  (q96xDone.slice (a:=94) (m:=10) (by decide +kernel)).cover
def z584 : Cubes := (q98xInput.drop 12)
theorem z584Ok : Cover pMidSeven .post 6 z584 :=
  (q98xDone.slice (a:=12) (m:=6) (by decide +kernel)).cover
def z585 : Cubes := (q150xInput.drop 253)
theorem z585Ok : Cover pMidSeven .post 16 z585 :=
  (q150xDone.slice (offset:=253) (m:=16) (by decide +kernel)).apply (z582Ok.routeTo (v:=(q150xLeft.drop 253)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z582Ok.routeTo (v:=(q150xRight.drop 253)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z586 : Cubes := z583.append 10 z584
theorem z586Ok : Cover pMidSeven .post 16 z586 :=
  z583Ok.append z584Ok
def z587 : Cubes := z586.append 16 z585
theorem z587Ok : Cover pMidSeven .post 32 z587 :=
  z586Ok.append z585Ok
def z588 : Cubes := (q96xInput.drop 104)
theorem z588Ok : Cover pMidSeven .post 10 z588 :=
  (q96xDone.slice (a:=104) (m:=10) (by decide +kernel)).cover
def z589 : Cubes := (q98xInput.drop 18)
theorem z589Ok : Cover pMidSeven .post 6 z589 :=
  (q98xDone.slice (a:=18) (m:=6) (by decide +kernel)).cover
def z590 : Cubes := (q150xInput.drop 269)
theorem z590Ok : Cover pMidSeven .post 16 z590 :=
  (q150xDone.slice (offset:=269) (m:=16) (by decide +kernel)).apply (z587Ok.routeTo (v:=(q150xLeft.drop 269)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z587Ok.routeTo (v:=(q150xRight.drop 269)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z591 : Cubes := z588.append 10 z589
theorem z591Ok : Cover pMidSeven .post 16 z591 :=
  z588Ok.append z589Ok
def z592 : Cubes := z591.append 16 z590
theorem z592Ok : Cover pMidSeven .post 32 z592 :=
  z591Ok.append z590Ok
def z593 : Cubes := (q96xInput.drop 114)
theorem z593Ok : Cover pMidSeven .post 10 z593 :=
  (q96xDone.slice (a:=114) (m:=10) (by decide +kernel)).cover
def z594 : Cubes := (q98xInput.drop 24)
theorem z594Ok : Cover pMidSeven .post 6 z594 :=
  (q98xDone.slice (a:=24) (m:=6) (by decide +kernel)).cover
def z595 : Cubes := (q150xInput.drop 285)
theorem z595Ok : Cover pMidSeven .post 16 z595 :=
  (q150xDone.slice (offset:=285) (m:=16) (by decide +kernel)).apply (z592Ok.routeTo (v:=(q150xLeft.drop 285)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z592Ok.routeTo (v:=(q150xRight.drop 285)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z596 : Cubes := z593.append 10 z594
theorem z596Ok : Cover pMidSeven .post 16 z596 :=
  z593Ok.append z594Ok
def z597 : Cubes := z596.append 16 z595
theorem z597Ok : Cover pMidSeven .post 32 z597 :=
  z596Ok.append z595Ok
def z598 : Cubes := (q150xInput.drop 301)
theorem z598Ok : Cover pMidSeven .post 16 z598 :=
  (q150xDone.slice (offset:=301) (m:=16) (by decide +kernel)).apply (z597Ok.routeTo (v:=(q150xLeft.drop 301)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z597Ok.routeTo (v:=(q150xRight.drop 301)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z599 : Cubes := (q121xInput.drop 365)
theorem z599Ok : Cover pMidSeven .post 8 z599 :=
  (q121xDone.slice (offset:=365) (m:=8) (by decide +kernel)).apply (z598Ok.routeTo (v:=(q121xLeft.drop 365)) (code:=0x000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z598Ok.routeTo (v:=(q121xRight.drop 365)) (code:=0x000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z600 : Cubes := (q121xInput.drop 373)
theorem z600Ok : Cover pMidSeven .post 4 z600 :=
  (q121xDone.slice (offset:=373) (m:=4) (by decide +kernel)).apply (z599Ok.routeTo (v:=(q121xLeft.drop 373)) (code:=0x0006000400020000) (by decide +kernel) (by decide +kernel)) (z599Ok.routeTo (v:=(q121xRight.drop 373)) (code:=0x0007000500030001) (by decide +kernel) (by decide +kernel))
def z601 : Cubes := (q121xInput.drop 377)
theorem z601Ok : Cover pMidSeven .post 2 z601 :=
  (q121xDone.slice (offset:=377) (m:=2) (by decide +kernel)).apply (z600Ok.routeTo (v:=(q121xLeft.drop 377)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z600Ok.routeTo (v:=(q121xRight.drop 377)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z602 : Cubes := (q121xInput.drop 379)
theorem z602Ok : Cover pMidSeven .post 1 z602 :=
  (q121xDone.slice (offset:=379) (m:=1) (by decide +kernel)).apply (z601Ok.routeTo (v:=(q121xLeft.drop 379)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z601Ok.routeTo (v:=(q121xRight.drop 379)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
theorem complete : Certified pMidSeven .post (start pMidSeven .post) :=
  z602Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenSevenPost
