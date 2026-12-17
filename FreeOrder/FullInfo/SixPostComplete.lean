import FreeOrder.FullInfo.SixPost.B0001
import FreeOrder.FullInfo.SixPost.B0002
import FreeOrder.FullInfo.SixPost.B0003
import FreeOrder.FullInfo.SixPost.B0004
import FreeOrder.FullInfo.SixPost.B0005
import FreeOrder.FullInfo.SixPost.B0006
import FreeOrder.FullInfo.SixPost.B0007
import FreeOrder.FullInfo.SixPost.B0008
import FreeOrder.FullInfo.SixPost.B0009
import FreeOrder.FullInfo.SixPost.B0010
import FreeOrder.FullInfo.SixPost.B0011
import FreeOrder.FullInfo.SixPost.B0012
import FreeOrder.FullInfo.SixPost.B0013
import FreeOrder.FullInfo.SixPost.B0014
import FreeOrder.FullInfo.SixPost.B0015
import FreeOrder.FullInfo.SixPost.B0016
import FreeOrder.FullInfo.SixPost.B0017
import FreeOrder.FullInfo.SixPost.B0018
import FreeOrder.FullInfo.SixPost.B0019
import FreeOrder.FullInfo.SixPost.B0020
import FreeOrder.FullInfo.SixPost.B0021
import FreeOrder.FullInfo.SixPost.B0022
import FreeOrder.FullInfo.SixPost.B0023
import FreeOrder.FullInfo.SixPost.B0024
import FreeOrder.FullInfo.SixPost.B0025
import FreeOrder.FullInfo.SixPost.B0026
import FreeOrder.FullInfo.SixPost.B0027
import FreeOrder.FullInfo.SixPost.B0028
import FreeOrder.FullInfo.SixPost.B0029
import FreeOrder.FullInfo.SixPost.B0030
import FreeOrder.FullInfo.SixPost.B0031
import FreeOrder.FullInfo.SixPost.B0032
import FreeOrder.FullInfo.SixPost.B0033
import FreeOrder.FullInfo.SixPost.B0034
import FreeOrder.FullInfo.SixPost.B0035
import FreeOrder.FullInfo.SixPost.B0036
import FreeOrder.FullInfo.SixPost.B0037
import FreeOrder.FullInfo.SixPost.B0038
import FreeOrder.FullInfo.SixPost.B0039
import FreeOrder.FullInfo.SixPost.B0040
import FreeOrder.FullInfo.SixPost.B0041
import FreeOrder.FullInfo.SixPost.B0042
import FreeOrder.FullInfo.SixPost.B0043
import FreeOrder.FullInfo.SixPost.B0044
import FreeOrder.FullInfo.SixPost.B0045
import FreeOrder.FullInfo.SixPost.B0046
import FreeOrder.FullInfo.SixPost.B0047
import FreeOrder.FullInfo.SixPost.B0048
import FreeOrder.FullInfo.SixPost.B0049
import FreeOrder.FullInfo.SixPost.B0050
import FreeOrder.FullInfo.SixPost.B0051
import FreeOrder.FullInfo.SixPost.B0052
import FreeOrder.FullInfo.SixPost.B0053
import FreeOrder.FullInfo.SixPost.B0054
import FreeOrder.FullInfo.SixPost.B0055
import FreeOrder.FullInfo.SixPost.B0056
import FreeOrder.FullInfo.SixPost.B0057
import FreeOrder.FullInfo.SixPost.B0058
import FreeOrder.FullInfo.SixPost.B0059
import FreeOrder.FullInfo.SixPost.B0060
import FreeOrder.FullInfo.SixPost.B0061
import FreeOrder.FullInfo.SixPost.B0062
import FreeOrder.FullInfo.SixPost.B0063
import FreeOrder.FullInfo.SixPost.B0064
import FreeOrder.FullInfo.SixPost.B0065
import FreeOrder.FullInfo.SixPost.B0066
import FreeOrder.FullInfo.SixPost.B0067
import FreeOrder.FullInfo.SixPost.B0068
import FreeOrder.FullInfo.SixPost.B0069
import FreeOrder.FullInfo.SixPost.Raw000
import FreeOrder.FullInfo.SixPost.Raw001
import FreeOrder.FullInfo.SixPost.Raw002
import FreeOrder.FullInfo.MidSixPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSixPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q1xInput.drop 0)
theorem z1Ok : Cover pMidSix .post 3 z1 :=
  (q1xDone.slice (a:=0) (m:=3) (by decide +kernel)).cover
def z2 : Cubes := (q48xInput.drop 0)
theorem z2Ok : Cover pMidSix .post 3 z2 :=
  (q48xDone.slice (a:=0) (m:=3) (by decide +kernel)).cover
def z3 : Cubes := z1.append 3 z2
theorem z3Ok : Cover pMidSix .post 6 z3 :=
  z1Ok.append z2Ok
def z4 : Cubes := (q1xInput.drop 3)
theorem z4Ok : Cover pMidSix .post 13 z4 :=
  (q1xDone.slice (a:=3) (m:=13) (by decide +kernel)).cover
def z5 : Cubes := (q48xInput.drop 3)
theorem z5Ok : Cover pMidSix .post 12 z5 :=
  (q48xDone.slice (a:=3) (m:=12) (by decide +kernel)).cover
def z6 : Cubes := (q84xInput.drop 0)
theorem z6Ok : Cover pMidSix .post 3 z6 :=
  (q84xDone.slice (offset:=0) (m:=3) (by decide +kernel)).apply (z3Ok.routeTo (v:=(q84xLeft.drop 0)) (code:=0x000200010000) (by decide +kernel) (by decide +kernel)) (z3Ok.routeTo (v:=(q84xRight.drop 0)) (code:=0x000500040003) (by decide +kernel) (by decide +kernel))
def z7 : Cubes := z4.append 13 z5
theorem z7Ok : Cover pMidSix .post 25 z7 :=
  z4Ok.append z5Ok
def z8 : Cubes := z7.append 25 z6
theorem z8Ok : Cover pMidSix .post 28 z8 :=
  z7Ok.append z6Ok
def z9 : Cubes := (q1xInput.drop 16)
theorem z9Ok : Cover pMidSix .post 67 z9 :=
  (q1xDone.slice (a:=16) (m:=67) (by decide +kernel)).cover
def z10 : Cubes := (q48xInput.drop 15)
theorem z10Ok : Cover pMidSix .post 47 z10 :=
  (q48xDone.slice (a:=15) (m:=47) (by decide +kernel)).cover
def z11 : Cubes := (q70xInput.drop 0)
theorem z11Ok : Cover pMidSix .post 13 z11 :=
  (q70xDone.slice (offset:=0) (m:=13) (by decide +kernel)).apply (z8Ok.routeTo (v:=(q70xLeft.drop 0)) (code:=0x001b0017001a0016001500140013001100190010000f000e000d) (by decide +kernel) (by decide +kernel)) (z8Ok.routeTo (v:=(q70xRight.drop 0)) (code:=0x000c000b000a0009000800070006001200050004000300020001) (by decide +kernel) (by decide +kernel))
def z12 : Cubes := (q94xInput.drop 0)
theorem z12Ok : Cover pMidSix .post 1 z12 :=
  (q94xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z8Ok.routeTo (v:=(q94xLeft.drop 0)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z8Ok.routeTo (v:=(q94xRight.drop 0)) (code:=0x0018) (by decide +kernel) (by decide +kernel))
def z13 : Cubes := z9.append 67 z10
theorem z13Ok : Cover pMidSix .post 114 z13 :=
  z9Ok.append z10Ok
def z14 : Cubes := z11.append 13 z12
theorem z14Ok : Cover pMidSix .post 14 z14 :=
  z11Ok.append z12Ok
def z15 : Cubes := z13.append 114 z14
theorem z15Ok : Cover pMidSix .post 128 z15 :=
  z13Ok.append z14Ok
def z16 : Cubes := (q1xInput.drop 83)
theorem z16Ok : Cover pMidSix .post 95 z16 :=
  (q1xDone.slice (a:=83) (m:=95) (by decide +kernel)).cover
def z17 : Cubes := (q48xInput.drop 62)
theorem z17Ok : Cover pMidSix .post 47 z17 :=
  (q48xDone.slice (a:=62) (m:=47) (by decide +kernel)).cover
def z18 : Cubes := (q70xInput.drop 13)
theorem z18Ok : Cover pMidSix .post 9 z18 :=
  (q70xDone.slice (offset:=13) (m:=9) (by decide +kernel)).apply (z15Ok.routeTo (v:=(q70xLeft.drop 13)) (code:=0x006c0066007a0062005b0054004e004c0045) (by decide +kernel) (by decide +kernel)) (z15Ok.routeTo (v:=(q70xRight.drop 13)) (code:=0x003f007d003a00380075002f002c007f0005) (by decide +kernel) (by decide +kernel))
def z19 : Cubes := (q84xInput.drop 3)
theorem z19Ok : Cover pMidSix .post 19 z19 :=
  (q84xDone.slice (offset:=3) (m:=19) (by decide +kernel)).apply (z15Ok.routeTo (v:=(q84xLeft.drop 3)) (code:=0x00420040003c003900360077003300320030005200290025001d001c0017000f000600040000) (by decide +kernel) (by decide +kernel)) (z15Ok.routeTo (v:=(q84xRight.drop 3)) (code:=0x0071006d00690065006100600034007400550053004d004b004a004900480047004600440043) (by decide +kernel) (by decide +kernel))
def z20 : Cubes := (q94xInput.drop 1)
theorem z20Ok : Cover pMidSix .post 36 z20 :=
  (q94xDone.slice (offset:=1) (m:=36) (by decide +kernel)).apply (z15Ok.routeTo (v:=(q94xLeft.drop 1)) (code:=0x002e002d002b002a00280027002600240023002200210020001f001e001b001a001900180016001500140013001200110010000e000d000c000b000a000900080007000300020001) (by decide +kernel) (by decide +kernel)) (z15Ok.routeTo (v:=(q94xRight.drop 1)) (code:=0x0070006f006e0041003e006b003d006a007e0068003b0067007c007b00640079006300780037005f005e0076005d0035005c005a005900580073005700310056007200510050004f) (by decide +kernel) (by decide +kernel))
def z21 : Cubes := z16.append 95 z17
theorem z21Ok : Cover pMidSix .post 142 z21 :=
  z16Ok.append z17Ok
def z22 : Cubes := z18.append 9 z19
theorem z22Ok : Cover pMidSix .post 28 z22 :=
  z18Ok.append z19Ok
def z23 : Cubes := z21.append 142 z22
theorem z23Ok : Cover pMidSix .post 170 z23 :=
  z21Ok.append z22Ok
def z24 : Cubes := z23.append 170 z20
theorem z24Ok : Cover pMidSix .post 206 z24 :=
  z23Ok.append z20Ok
def z25 : Cubes := (q1xInput.drop 178)
theorem z25Ok : Cover pMidSix .post 66 z25 :=
  (q1xDone.slice (a:=178) (m:=66) (by decide +kernel)).cover
def z26 : Cubes := (q48xInput.drop 109)
theorem z26Ok : Cover pMidSix .post 57 z26 :=
  (q48xDone.slice (a:=109) (m:=57) (by decide +kernel)).cover
def z27 : Cubes := (q70xInput.drop 22)
theorem z27Ok : Cover pMidSix .post 30 z27 :=
  (q70xDone.slice (offset:=22) (m:=30) (by decide +kernel)).apply (z24Ok.routeTo (v:=(q70xLeft.drop 22)) (code:=0x00a900a80083007f00a400a200a100740072007100cc007000ca00c8004400c200c0006f00bd00bc00b700b5009a00b200b000ae0098006b00ab0097) (by decide +kernel) (by decide +kernel)) (z24Ok.routeTo (v:=(q70xRight.drop 22)) (code:=0x005c005b00a700a600a500a3005800a0005400cd005100cb004f004a004500c3003a009c00be002d00b800b60025002300b100af001600ac00100007) (by decide +kernel) (by decide +kernel))
def z28 : Cubes := (q84xInput.drop 22)
theorem z28Ok : Cover pMidSix .post 48 z28 :=
  (q84xDone.slice (offset:=22) (m:=48) (by decide +kernel)).apply (z24Ok.routeTo (v:=(q84xLeft.drop 22)) (code:=0x005e0096005a00590056005500520050004c004b0047004300420041003d003c0038003600350031002f002c00ba002a002900b400240021001d001c0018001700140013001100aa000f000e000d000c000b000a000900080005000300010000) (by decide +kernel) (by decide +kernel)) (z24Ok.routeTo (v:=(q84xRight.drop 22)) (code:=0x008c008800940079005700730053009000c9008f00c700c600c500c4003e00c10039003700bf0032003000bb006e002b00b9006d00b30022001e00ad0019008e0015006c0012006a00690068006700660065006400630062000600040060005f) (by decide +kernel) (by decide +kernel))
def z29 : Cubes := (q94xInput.drop 37)
theorem z29Ok : Cover pMidSix .post 25 z29 :=
  (q94xDone.slice (offset:=37) (m:=25) (by decide +kernel)).apply (z24Ok.routeTo (v:=(q94xLeft.drop 37)) (code:=0x005d009f004e004d004900480046009e0040003f003b009d00340033002e009b0028002700260020001f001b0099001a0002) (by decide +kernel) (by decide +kernel)) (z24Ok.routeTo (v:=(q94xRight.drop 37)) (code:=0x008d008b008a0089008700860085008400950082008100800093007e007d007c0092007b007a007800770076007500910061) (by decide +kernel) (by decide +kernel))
def z30 : Cubes := z25.append 66 z26
theorem z30Ok : Cover pMidSix .post 123 z30 :=
  z25Ok.append z26Ok
def z31 : Cubes := z27.append 30 z28
theorem z31Ok : Cover pMidSix .post 78 z31 :=
  z27Ok.append z28Ok
def z32 : Cubes := z30.append 123 z31
theorem z32Ok : Cover pMidSix .post 201 z32 :=
  z30Ok.append z31Ok
def z33 : Cubes := z32.append 201 z29
theorem z33Ok : Cover pMidSix .post 226 z33 :=
  z32Ok.append z29Ok
def z34 : Cubes := (q1xInput.drop 244)
theorem z34Ok : Cover pMidSix .post 12 z34 :=
  (q1xDone.slice (a:=244) (m:=12) (by decide +kernel)).cover
def z35 : Cubes := (q2xInput.drop 0)
theorem z35Ok : Cover pMidSix .post 99 z35 :=
  (q2xDone.slice (a:=0) (m:=99) (by decide +kernel)).cover
def z36 : Cubes := (q48xInput.drop 166)
theorem z36Ok : Cover pMidSix .post 70 z36 :=
  (q48xDone.slice (a:=166) (m:=70) (by decide +kernel)).cover
def z37 : Cubes := (q70xInput.drop 52)
theorem z37Ok : Cover pMidSix .post 61 z37 :=
  (q70xDone.slice (offset:=52) (m:=61) (by decide +kernel)).apply (z33Ok.routeTo (v:=(q70xLeft.drop 52)) (code:=0x0077007600c800e100c7009500c500c300c200c1006d006c00bf006a00be006900bd00bb006700b90066002a00b800b600b4006300b3006200b00023005f0082005e00ae00ad005b00ab005a00a900a700a600550054005300520051005000a300a2004f004e004d004c009e004b0047009b00c9004400990042) (by decide +kernel) (by decide +kernel)) (z33Ok.routeTo (v:=(q70xRight.drop 52)) (code:=0x00410040003f003b009700c6009300c40035003400e000de00c000dc002f00da002e00bc00d800ba00d6002b002900b700b500d2002700b200b1002400cf002100af0020001f00cd00ac00cb00aa00a800190017001600150014001100a4000d000c00a100a0000b009f000a009d00a5009c00050002009a0000) (by decide +kernel) (by decide +kernel))
def z38 : Cubes := (q84xInput.drop 70)
theorem z38Ok : Cover pMidSix .post 28 z38 :=
  (q84xDone.slice (offset:=70) (m:=28) (by decide +kernel)).apply (z33Ok.routeTo (v:=(q84xLeft.drop 70)) (code:=0x003a0036008e008c0032008b0030008a0089002c00880086002800d400850084002500d100220081001e007f001d001c00ca007c00090004) (by decide +kernel) (by decide +kernel)) (z33Ok.routeTo (v:=(q84xRight.drop 70)) (code:=0x006f008f006e008d00df006b00dd00db006800d900d7006500d5006400d300610083006000d0005d0080005c00ce00cc0059007d00460045) (by decide +kernel) (by decide +kernel))
def z39 : Cubes := (q94xInput.drop 62)
theorem z39Ok : Cover pMidSix .post 24 z39 :=
  (q94xDone.slice (offset:=62) (m:=24) (by decide +kernel)).apply (z33Ok.routeTo (v:=(q94xLeft.drop 62)) (code:=0x003e003d003c00390038003700900033002d00870026001b007e001a001300120010000f000e00080007000600030001) (by decide +kernel) (by decide +kernel)) (z33Ok.routeTo (v:=(q94xRight.drop 62)) (code:=0x007a007900780075009800740073007200960071009400920091007000310058005700180056004a007b004900480043) (by decide +kernel) (by decide +kernel))
def z40 : Cubes := z34.append 12 z35
theorem z40Ok : Cover pMidSix .post 111 z40 :=
  z34Ok.append z35Ok
def z41 : Cubes := z36.append 70 z37
theorem z41Ok : Cover pMidSix .post 131 z41 :=
  z36Ok.append z37Ok
def z42 : Cubes := z38.append 28 z39
theorem z42Ok : Cover pMidSix .post 52 z42 :=
  z38Ok.append z39Ok
def z43 : Cubes := z40.append 111 z41
theorem z43Ok : Cover pMidSix .post 242 z43 :=
  z40Ok.append z41Ok
def z44 : Cubes := z43.append 242 z42
theorem z44Ok : Cover pMidSix .post 294 z44 :=
  z43Ok.append z42Ok
def z45 : Cubes := (q2xInput.drop 99)
theorem z45Ok : Cover pMidSix .post 118 z45 :=
  (q2xDone.slice (a:=99) (m:=118) (by decide +kernel)).cover
def z46 : Cubes := (q48xInput.drop 236)
theorem z46Ok : Cover pMidSix .post 20 z46 :=
  (q48xDone.slice (a:=236) (m:=20) (by decide +kernel)).cover
def z47 : Cubes := (q49xInput.drop 0)
theorem z47Ok : Cover pMidSix .post 41 z47 :=
  (q49xDone.slice (a:=0) (m:=41) (by decide +kernel)).cover
def z48 : Cubes := (q70xInput.drop 113)
theorem z48Ok : Cover pMidSix .post 22 z48 :=
  (q70xDone.slice (offset:=113) (m:=22) (by decide +kernel)).apply (z44Ok.routeTo (v:=(q70xLeft.drop 113)) (code:=0x00f100ab00aa00a80122011f009e010400db00fd00f8004c00830117007e007d007c011200770075007400b6) (by decide +kernel) (by decide +kernel)) (z44Ok.routeTo (v:=(q70xRight.drop 113)) (code:=0x006b00ef01250123005900ea011e00530052004f00f9004d0118003a00170015001400b900b8010f010e0007) (by decide +kernel) (by decide +kernel))
def z49 : Cubes := (q84xInput.drop 98)
theorem z49Ok : Cover pMidSix .post 31 z49 :=
  (q84xDone.slice (offset:=98) (m:=31) (by decide +kernel)).apply (z44Ok.routeTo (v:=(q84xLeft.drop 98)) (code:=0x006e006800670066010d0121005800e8005600e5005400e300e000de00da005000d900d500d400d0004e004b011a004a00ca004600330011011100090006) (by decide +kernel) (by decide +kernel)) (z44Ok.routeTo (v:=(q84xRight.drop 98)) (code:=0x00b40069012400a900a600a4010b009f00e7009b010700e4009700df011c0101010000d600fc00d100cf00f600cc011900840047003400ba007900100072) (by decide +kernel) (by decide +kernel))
def z50 : Cubes := (q94xInput.drop 86)
theorem z50Ok : Cover pMidSix .post 94 z50 :=
  (q94xDone.slice (offset:=86) (m:=94) (by decide +kernel)).apply (z44Ok.routeTo (v:=(q94xLeft.drop 86)) (code:=0x006500640063006200610060005f005e005d005c005b005a005500dc00d20049004800450044004300c800420041004000c7003f003e00c6003d003c00c5003b003901160038003700c40036003501150032003101140030002f00c30113002e002d00c200c1002c002b00c0002a002900bf0028002700260025002400be00bd0023002200bc00210020001f001e00bb001d001c001b001a0019001800160013001200b7000f000e000d000c000b000a000500040003000200010000) (by decide +kernel) (by decide +kernel)) (z44Ok.routeTo (v:=(q94xRight.drop 86)) (code:=0x00b300b200b1006d00b0006c00af00f000ae006a00ad00ac00ed00ec00eb00ee00a700a5012000a300a2010c00a100e900a00057010a009d010900e6009c0108009a0099010600e2009800e1011d0096010500950094010300dd00930092010200510091009000ff00d8008f00d7011b008e00fe008d008c00fb00d3008b008a00fa0089008800f700ce008700cd008600f5008500cb00c900f4008200810080007f007b00f3007a0110007800f200760008007300b500710070006f) (by decide +kernel) (by decide +kernel))
def z51 : Cubes := z45.append 118 z46
theorem z51Ok : Cover pMidSix .post 138 z51 :=
  z45Ok.append z46Ok
def z52 : Cubes := z47.append 41 z48
theorem z52Ok : Cover pMidSix .post 63 z52 :=
  z47Ok.append z48Ok
def z53 : Cubes := z49.append 31 z50
theorem z53Ok : Cover pMidSix .post 125 z53 :=
  z49Ok.append z50Ok
def z54 : Cubes := z51.append 138 z52
theorem z54Ok : Cover pMidSix .post 201 z54 :=
  z51Ok.append z52Ok
def z55 : Cubes := z54.append 201 z53
theorem z55Ok : Cover pMidSix .post 326 z55 :=
  z54Ok.append z53Ok
def z56 : Cubes := (q2xInput.drop 217)
theorem z56Ok : Cover pMidSix .post 39 z56 :=
  (q2xDone.slice (a:=217) (m:=39) (by decide +kernel)).cover
def z57 : Cubes := (q3xInput.drop 0)
theorem z57Ok : Cover pMidSix .post 61 z57 :=
  (q3xDone.slice (a:=0) (m:=61) (by decide +kernel)).cover
def z58 : Cubes := (q49xInput.drop 41)
theorem z58Ok : Cover pMidSix .post 75 z58 :=
  (q49xDone.slice (a:=41) (m:=75) (by decide +kernel)).cover
def z59 : Cubes := (q70xInput.drop 135)
theorem z59Ok : Cover pMidSix .post 33 z59 :=
  (q70xDone.slice (offset:=135) (m:=33) (by decide +kernel)).apply (z55Ok.routeTo (v:=(q70xLeft.drop 135)) (code:=0x00b200e40144014100a500a400e000dc00d700d100cf004f012b012701180107003400f900310027008700f700b800850084001800f5000b007c00e900e800780077) (by decide +kernel) (by decide +kernel)) (z55Ok.routeTo (v:=(q70xRight.drop 135)) (code:=0x007500e5006d014200a6005f00e100dd00d800d200d00050012c012801190108003500fa0032002800250021001f001b00f600190017000c00c90004000300020001) (by decide +kernel) (by decide +kernel))
def z60 : Cubes := (q84xInput.drop 129)
theorem z60Ok : Cover pMidSix .post 90 z60 :=
  (q84xDone.slice (offset:=129) (m:=90) (by decide +kernel)).apply (z55Ok.routeTo (v:=(q84xLeft.drop 129)) (code:=0x0072007100ad00c8006e006b006a0067013f00650064013c013b013a005e005b005a00c0005900bd0057005600550134013301320130012f0051012d01290126004b0125012301220121004900480047011d011c011a00430116004101140112011101100040003f010c010b010901050104010201010100003900fd003700fc00360030002e002d002900260020001d001c0016001400f300f200f1000e00f000ef00ee000a00b3000700ec0006007900050000) (by decide +kernel) (by decide +kernel)) (z55Ok.routeTo (v:=(q84xRight.drop 129)) (code:=0x007300af00ae00aa0145006c0143014000a90066013e013d00a800a700a200c301390138013700be00580136013500a100a0009f0131009e012e009d012a009c00bb009b0124009a0099004a0120011f011e0098011b0044011701150097011300960095010f010e010d0094010a0106009301030092009100ff00fe0038009000fb00f8002f0088002a00ba00b9001e00860083001500f400820081000f0080007f007e00b5007d00ed007b00eb007a00ea0076) (by decide +kernel) (by decide +kernel))
def z61 : Cubes := (q94xInput.drop 180)
theorem z61Ok : Cover pMidSix .post 40 z61 :=
  (q94xDone.slice (offset:=180) (m:=40) (by decide +kernel)).apply (z55Ok.routeTo (v:=(q94xLeft.drop 180)) (code:=0x00740070006f006900680063006200610060005d00ce005400530052004e004d004c00cd004600450042003e003d003c003b003a0033002c002b002400230022001a0013001200110010000d00090008) (by decide +kernel) (by decide +kernel)) (z55Ok.routeTo (v:=(q94xRight.drop 180)) (code:=0x00e700b100b000ac00ab00c700c600e600c500a300e300c400e2005c00c200df00de00db00c100da00d900d600bf00d500d400d300bc008f008e008d008c008b008a008900cc00b700cb00b600ca00b4) (by decide +kernel) (by decide +kernel))
def z62 : Cubes := z56.append 39 z57
theorem z62Ok : Cover pMidSix .post 100 z62 :=
  z56Ok.append z57Ok
def z63 : Cubes := z58.append 75 z59
theorem z63Ok : Cover pMidSix .post 108 z63 :=
  z58Ok.append z59Ok
def z64 : Cubes := z60.append 90 z61
theorem z64Ok : Cover pMidSix .post 130 z64 :=
  z60Ok.append z61Ok
def z65 : Cubes := z62.append 100 z63
theorem z65Ok : Cover pMidSix .post 208 z65 :=
  z62Ok.append z63Ok
def z66 : Cubes := z65.append 208 z64
theorem z66Ok : Cover pMidSix .post 338 z66 :=
  z65Ok.append z64Ok
def z67 : Cubes := (q3xInput.drop 61)
theorem z67Ok : Cover pMidSix .post 126 z67 :=
  (q3xDone.slice (a:=61) (m:=126) (by decide +kernel)).cover
def z68 : Cubes := (q49xInput.drop 116)
theorem z68Ok : Cover pMidSix .post 85 z68 :=
  (q49xDone.slice (a:=116) (m:=85) (by decide +kernel)).cover
def z69 : Cubes := (q70xInput.drop 168)
theorem z69Ok : Cover pMidSix .post 83 z69 :=
  (q70xDone.slice (offset:=168) (m:=83) (by decide +kernel)).apply (z66Ok.routeTo (v:=(q70xLeft.drop 168)) (code:=0x00ab00aa0151012800a800a700a60125012300a3012200a2011f011d00a1014a009b011b0148011901170114014700990098010e010d0097010b00940106009301030140010000ff00fe009100f9009000f7013c00f4008e00f3008c00ef008b00ed003100e800e60082008000e500e4007e007d00e300e1007a002400e00130007700760075007400de0019007300dc00db0072001300d5006a00d3006900d100d000650064) (by decide +kernel) (by decide +kernel)) (z66Ok.routeTo (v:=(q70xRight.drop 168)) (code:=0x00630062005d0129015000590127005a0124014d005701210120011e011c00540052004d004b004900480115011301120110010f0044010c0142010801070105010401020101013e003f00fb00fa00f8003b00f600f5008f013a00f100f000ee00370032003000e701360081002d002c01340132002700e201310025002100df001e001d001c001b012f001a00dd012d001700da0014000f00d4000d00d2000b000300010000) (by decide +kernel) (by decide +kernel))
def z70 : Cubes := (q84xInput.drop 219)
theorem z70Ok : Cover pMidSix .post 52 z70 :=
  (q84xDone.slice (offset:=219) (m:=52) (by decide +kernel)).apply (z66Ok.routeTo (v:=(q84xLeft.drop 219)) (code:=0x005f005b00cd00cc00580055014b0149004f0047004601440143004300c200420109004000c1003d00fc003a00c00039013800eb00e901370035003300bd002e00bc002a002900ba00b900260023002200b5001800b400160011012b012a00b2000a000800060005) (by decide +kernel) (by decide +kernel)) (z66Ok.routeTo (v:=(q84xRight.drop 219)) (code:=0x00a9014f00a500a4014e014c00cb00a0009a014601450111009600c300950141010a013f0092013d00fd013b008d013900f200ec00ea008a00be008400830135007f00bb0133007c007b00b7007900b60078012e012c006f00d900d8006b006800b100b000670066) (by decide +kernel) (by decide +kernel))
def z71 : Cubes := (q94xInput.drop 220)
theorem z71Ok : Cover pMidSix .post 34 z71 :=
  (q94xDone.slice (offset:=220) (m:=34) (by decide +kernel)).apply (z66Ok.routeTo (v:=(q94xLeft.drop 220)) (code:=0x00610060005e005c0056005300510050004e004c004a004500c40041003e003c0038003600bf002f002b002800b80020001f001500120010000e000c0009000700040002) (by decide +kernel) (by decide +kernel)) (z66Ok.routeTo (v:=(q94xRight.drop 220)) (code:=0x00ae00cf00ad00ac012600ce009f00ca009e009d009c011a00c900c8011800c7011600c600c50089008800340087008600850071007000d700d600b3006e006d006c00af) (by decide +kernel) (by decide +kernel))
def z72 : Cubes := z67.append 126 z68
theorem z72Ok : Cover pMidSix .post 211 z72 :=
  z67Ok.append z68Ok
def z73 : Cubes := z69.append 83 z70
theorem z73Ok : Cover pMidSix .post 135 z73 :=
  z69Ok.append z70Ok
def z74 : Cubes := z72.append 211 z73
theorem z74Ok : Cover pMidSix .post 346 z74 :=
  z72Ok.append z73Ok
def z75 : Cubes := z74.append 346 z71
theorem z75Ok : Cover pMidSix .post 380 z75 :=
  z74Ok.append z71Ok
def z76 : Cubes := (q3xInput.drop 187)
theorem z76Ok : Cover pMidSix .post 69 z76 :=
  (q3xDone.slice (a:=187) (m:=69) (by decide +kernel)).cover
def z77 : Cubes := (q4xInput.drop 0)
theorem z77Ok : Cover pMidSix .post 46 z77 :=
  (q4xDone.slice (a:=0) (m:=46) (by decide +kernel)).cover
def z78 : Cubes := (q49xInput.drop 201)
theorem z78Ok : Cover pMidSix .post 55 z78 :=
  (q49xDone.slice (a:=201) (m:=55) (by decide +kernel)).cover
def z79 : Cubes := (q50xInput.drop 0)
theorem z79Ok : Cover pMidSix .post 6 z79 :=
  (q50xDone.slice (a:=0) (m:=6) (by decide +kernel)).cover
def z80 : Cubes := (q70xInput.drop 251)
theorem z80Ok : Cover pMidSix .post 37 z80 :=
  (q70xDone.slice (offset:=251) (m:=37) (by decide +kernel)).apply (z75Ok.routeTo (v:=(q70xLeft.drop 251)) (code:=0x012500cd00c70074015701560176017500b7014e010c01490102014500ff0141016a0049013f002d009f009d002a0098009700950021012c012b00d7008801280126008300820080007e) (by decide +kernel) (by decide +kernel)) (z75Ok.routeTo (v:=(q70xRight.drop 251)) (code:=0x007c017a00780075011e011d0116006100b8014f0170014a01480146016c014200f5004a0140002e00e4009e002b0029002800960022012d0160015e015d0011000f000d000c0000007f) (by decide +kernel) (by decide +kernel))
def z81 : Cubes := (q84xInput.drop 271)
theorem z81Ok : Cover pMidSix .post 34 z81 :=
  (q84xDone.slice (offset:=271) (m:=34) (by decide +kernel)).apply (z75Ok.routeTo (v:=(q84xLeft.drop 271)) (code:=0x007b0123007900760066011b006300510050014b016e004e004d0147004c016b004700ef003e0166003500320093001a00e000150014001300d80012012900100127000e) (by decide +kernel) (by decide +kernel)) (z75Ok.routeTo (v:=(q84xRight.drop 271)) (code:=0x00cf00ca012100c600c5011c01180150016f00b201080105010400ad00fc00f8013d00f000ee00ec013200330094001b00e10016008e012f00d9012a0089015c00870085) (by decide +kernel) (by decide +kernel))
def z82 : Cubes := (q94xInput.drop 254)
theorem z82Ok : Cover pMidSix .post 119 z82 :=
  (q94xDone.slice (offset:=254) (m:=119) (by decide +kernel)).apply (z75Ok.routeTo (v:=(q94xLeft.drop 254)) (code:=0x007d00770073007200710070006f006e006d006c006b006a00690068012000670062011501740060005f0151005e005d0173005c005b0114005a017200590113017100580056005500540053004f004b00460045013c0044004300f4013b00f30168004200f200f100410040013a003f01390167003d013800ed003c01370136003b003a00eb013500ea01650039003800370134003600e900e801330131003400e7016400e6003100300163002f00e3002700260025002400230020001f001e001d001c012e001900180162001700db0161000a00d5015a0009000800d4000700d3000600050004000300020001) (by decide +kernel) (by decide +kernel)) (z75Ok.routeTo (v:=(q94xRight.drop 254)) (code:=0x00d200d100d00124017b00ce00cc015900cb007a0179017800c9012200c80158011f00c400c30065015500c20177011a00c1006401190117015400c0015300bf00be00bc00bb00ba005700b9011201110152011000bd010f0052010e00b6010d00b5010b010a00b4014d014c00b3010900b100b00107010600af010300ae00ac0101016d010000ab00fe00aa00fd00fb014400fa00f900a9014300a800a700f700f600a600a50169004800a4013e00a300a200e500a1002c00a0009c00e2009b009a0099009200df0130009100de00dc009000dd008f008c00da015f008b00d6008a0086015b0084000b0081008d) (by decide +kernel) (by decide +kernel))
def z83 : Cubes := z76.append 69 z77
theorem z83Ok : Cover pMidSix .post 115 z83 :=
  z76Ok.append z77Ok
def z84 : Cubes := z78.append 55 z79
theorem z84Ok : Cover pMidSix .post 61 z84 :=
  z78Ok.append z79Ok
def z85 : Cubes := z80.append 37 z81
theorem z85Ok : Cover pMidSix .post 71 z85 :=
  z80Ok.append z81Ok
def z86 : Cubes := z83.append 115 z84
theorem z86Ok : Cover pMidSix .post 176 z86 :=
  z83Ok.append z84Ok
def z87 : Cubes := z85.append 71 z82
theorem z87Ok : Cover pMidSix .post 190 z87 :=
  z85Ok.append z82Ok
def z88 : Cubes := z86.append 176 z87
theorem z88Ok : Cover pMidSix .post 366 z88 :=
  z86Ok.append z87Ok
def z89 : Cubes := (q4xInput.drop 46)
theorem z89Ok : Cover pMidSix .post 118 z89 :=
  (q4xDone.slice (a:=46) (m:=118) (by decide +kernel)).cover
def z90 : Cubes := (q50xInput.drop 6)
theorem z90Ok : Cover pMidSix .post 73 z90 :=
  (q50xDone.slice (a:=6) (m:=73) (by decide +kernel)).cover
def z91 : Cubes := (q70xInput.drop 288)
theorem z91Ok : Cover pMidSix .post 44 z91 :=
  (q70xDone.slice (offset:=288) (m:=44) (by decide +kernel)).apply (z88Ok.routeTo (v:=(q70xLeft.drop 288)) (code:=0x00ac016d016c00680065016a00a101610160005b009d0055015c01530095014a014800cb00ea0042013d013c013a003c012f012a01280127003000830111010c00df00de0105007d00b9007b0101007900fe00f8007400b1) (by decide +kernel) (by decide +kernel)) (z88Ok.routeTo (v:=(q70xRight.drop 288)) (code:=0x00ad006e006b00690066006400a20162005f005c00590056015d0154014c004c014900ef00eb0043013e0040013b003d0130012b01290034003100e00112001f001b00e6010600dc00db0103001300ff000f00f900040002) (by decide +kernel) (by decide +kernel))
def z92 : Cubes := (q84xInput.drop 305)
theorem z92Ok : Cover pMidSix .post 84 z92 :=
  (q84xDone.slice (offset:=305) (m:=84) (by decide +kernel)).apply (z88Ok.routeTo (v:=(q84xLeft.drop 305)) (code:=0x00d4006d006c00a70067016b016901680166016500620061015e0054015b005200510157015601550151014f014e014d004d00490048004700c300450144014200440140013f013801360135003a013301320131012e003800370125012301210120002e011e011d011c011a002d011700c1002b00be002a0115002800270023011000220021010d00190018010b01090107001600150102001200fd00fc00fb00fa000300010000) (by decide +kernel) (by decide +kernel)) (z88Ok.routeTo (v:=(q84xRight.drop 305)) (code:=0x00a900d300d200a800d100a600a500a4016700a301640163015f00d0009b015a01590158009a00990152015000980097014b00ce00ec00e700c400460145014301410092009101390137009000e40134008f008e008d012d012c012601240122008c00e2011f008b008a011b01190118009301160088008600840114011300ba0082010f010e00810080007f007e010a010800b30104007a0100007800770076007500f700b00073) (by decide +kernel) (by decide +kernel))
def z93 : Cubes := (q94xInput.drop 373)
theorem z93Ok : Cover pMidSix .post 55 z93 :=
  (q94xDone.slice (offset:=373) (m:=55) (by decide +kernel)).apply (z88Ok.routeTo (v:=(q94xLeft.drop 373)) (code:=0x00710070006f006a00f300630060005e005d005a0058005700cd00530050004f004e004b004a0041003f00e5003e003b003900e30036003500330032002f00e100290026002500240020001e001d001c001a0017001400110010000e000d000c000b000a00090008000700060005) (by decide +kernel) (by decide +kernel)) (z88Ok.routeTo (v:=(q94xRight.drop 373)) (code:=0x00af00ae007200ab00aa00f600f500f400a000f2009f009e009c00cf00f100f0009600cc009400ca00ee00ed014700c900c800e900c700c600e8014600c500c2002c008900c000bf008700bd00bc00bb008500dd00b800da00b700d900d800b600b500d700d600b400d500b2007c) (by decide +kernel) (by decide +kernel))
def z94 : Cubes := z89.append 118 z90
theorem z94Ok : Cover pMidSix .post 191 z94 :=
  z89Ok.append z90Ok
def z95 : Cubes := z91.append 44 z92
theorem z95Ok : Cover pMidSix .post 128 z95 :=
  z91Ok.append z92Ok
def z96 : Cubes := z94.append 191 z95
theorem z96Ok : Cover pMidSix .post 319 z96 :=
  z94Ok.append z95Ok
def z97 : Cubes := z96.append 319 z93
theorem z97Ok : Cover pMidSix .post 374 z97 :=
  z96Ok.append z93Ok
def z98 : Cubes := (q4xInput.drop 164)
theorem z98Ok : Cover pMidSix .post 92 z98 :=
  (q4xDone.slice (a:=164) (m:=92) (by decide +kernel)).cover
def z99 : Cubes := (q5xInput.drop 0)
theorem z99Ok : Cover pMidSix .post 25 z99 :=
  (q5xDone.slice (a:=0) (m:=25) (by decide +kernel)).cover
def z100 : Cubes := (q50xInput.drop 79)
theorem z100Ok : Cover pMidSix .post 84 z100 :=
  (q50xDone.slice (a:=79) (m:=84) (by decide +kernel)).cover
def z101 : Cubes := (q70xInput.drop 332)
theorem z101Ok : Cover pMidSix .post 83 z101 :=
  (q70xDone.slice (offset:=332) (m:=83) (by decide +kernel)).apply (z97Ok.routeTo (v:=(q70xLeft.drop 332)) (code:=0x00be0072017500bb00b9017300b700b6013c013b013a00b400b3013500b20134016f01320062016d005d016c00ac005800ab00aa00a8012f0167012c00a700a600a50126004d00a300a10048011f011e011b0042009f009e0113015b0111010f009a003c00990109010800980154009700940093002b008d00f9008b001f0089008800f50086014a008501470015008300ef0082000f008000ed00ec00eb007a007900780076) (by decide +kernel) (by decide +kernel)) (z97Ok.routeTo (v:=(q70xRight.drop 332)) (code:=0x007500730070017400ba006e006d006c006b0171006a01390137013600e400650133016e00630060005e005c016b00590057005601300054012e012d012b012701650051004e0163004b0049012000450161004301190115003f011201590110010e003d010a015600390102010000cd00fe00fb002c00fa002400220020014d001c001b00f300f200f10148001600f0014100ee0010013f000a000900070004000300020000) (by decide +kernel) (by decide +kernel))
def z102 : Cubes := (q84xInput.drop 389)
theorem z102Ok : Cover pMidSix .post 59 z102 :=
  (q84xDone.slice (offset:=389) (m:=59) (by decide +kernel)).apply (z97Ok.routeTo (v:=(q84xLeft.drop 389)) (code:=0x006f00e900e800e700690068006700e30064005f00e1005a00df00de01680052004f00da004c004701210162004400d400d30041015d015a00d0003e00ce003b003401530152002d0150002a014e0026002300c8001a00f4014b001801490017014600140013001200110140000e000d000b00bf0005) (by decide +kernel) (by decide +kernel)) (z97Ok.routeTo (v:=(q84xRight.drop 389)) (code:=0x00ea00b800b5017200e50170013800b100e200ae00ad00e0016a00a9016900dd00db00a401640166012a00d600d500a0015f015e00d200d1009b00cf0158015700cc0096009500cb0092014f0091008e008c008a00f700f600c500c400c300c200840145014401430142008100c100c0007f007c007b) (by decide +kernel) (by decide +kernel))
def z103 : Cubes := (q94xInput.drop 428)
theorem z103Ok : Cover pMidSix .post 45 z103 :=
  (q94xDone.slice (offset:=428) (m:=45) (by decide +kernel)).apply (z97Ok.routeTo (v:=(q94xLeft.drop 428)) (code:=0x0074007100e600660061005b00550050004a004600d701180040010d003a003800370155003600350101003300320031003000ff002f002e00fd00fc0151002900ca0028002700250021001e014c001d0019000c000800060001) (by decide +kernel) (by decide +kernel)) (z97Ok.routeTo (v:=(q94xRight.drop 428)) (code:=0x00bd00bc013e013d00b000af013100dc00a2012500d9012400d8012301220053012901280106011d011c011a01600105011701160104015c0114009d009c010c010b010301070090008f00c900f800c700c60087007e007d0077) (by decide +kernel) (by decide +kernel))
def z104 : Cubes := z98.append 92 z99
theorem z104Ok : Cover pMidSix .post 117 z104 :=
  z98Ok.append z99Ok
def z105 : Cubes := z100.append 84 z101
theorem z105Ok : Cover pMidSix .post 167 z105 :=
  z100Ok.append z101Ok
def z106 : Cubes := z102.append 59 z103
theorem z106Ok : Cover pMidSix .post 104 z106 :=
  z102Ok.append z103Ok
def z107 : Cubes := z104.append 117 z105
theorem z107Ok : Cover pMidSix .post 284 z107 :=
  z104Ok.append z105Ok
def z108 : Cubes := z107.append 284 z106
theorem z108Ok : Cover pMidSix .post 388 z108 :=
  z107Ok.append z106Ok
def z109 : Cubes := (q5xInput.drop 25)
theorem z109Ok : Cover pMidSix .post 118 z109 :=
  (q5xDone.slice (a:=25) (m:=118) (by decide +kernel)).cover
def z110 : Cubes := (q50xInput.drop 163)
theorem z110Ok : Cover pMidSix .post 62 z110 :=
  (q50xDone.slice (a:=163) (m:=62) (by decide +kernel)).cover
def z111 : Cubes := (q70xInput.drop 415)
theorem z111Ok : Cover pMidSix .post 38 z111 :=
  (q70xDone.slice (offset:=415) (m:=38) (by decide +kernel)).apply (z108Ok.routeTo (v:=(q70xLeft.drop 415)) (code:=0x00c700c500c3018300b401530181015000ac005900a600ff009d0142013e017800ed017601740172016f016d016a01670165016300e0008b0024015d0084012b012901250123011f00760002) (by decide +kernel) (by decide +kernel)) (z108Ok.routeTo (v:=(q70xRight.drop 415)) (code:=0x007400c600c4006e00b500630111015100ad005a00510100017b014300f2013d01390137004101730170016e016b0168016601640032015f002501610085012c001e00d50124001b01570003) (by decide +kernel) (by decide +kernel))
def z112 : Cubes := (q84xInput.drop 448)
theorem z112Ok : Cover pMidSix .post 36 z112 :=
  (q84xDone.slice (offset:=448) (m:=36) (by decide +kernel)).apply (z108Ok.routeTo (v:=(q84xLeft.drop 448)) (code:=0x007300710070011b006f011a006d006c006500620061010200490047004600440043004200ec00e1012f00310030002f012e002e002d00dd001f001d00d10120001a011e0018000c) (by decide +kernel) (by decide +kernel)) (z108Ok.routeTo (v:=(q84xRight.drop 448)) (code:=0x00c8007200c200c100c000bf011800b900b7010b010900a5017d00f7009e017900ef00ee00940132009b009100df008f008e00de008c0089015e00d80121007c015a007a0019000d) (by decide +kernel) (by decide +kernel))
def z113 : Cubes := (q94xInput.drop 473)
theorem z113Ok : Cover pMidSix .post 39 z113 :=
  (q94xDone.slice (offset:=473) (m:=39) (by decide +kernel)).apply (z108Ok.routeTo (v:=(q94xLeft.drop 473)) (code:=0x00280027002600230022002100dc015c0020001c00cf0017011d001600ce01590015001400cd001301580012011c0011001000cc000f000e00cb000b000a00090008000700060005000400010000) (by decide +kernel) (by decide +kernel)) (z108Ok.routeTo (v:=(q94xRight.drop 473)) (code:=0x01600090008d002c008a00e700880087008300da012d015b0086012a00d900810128012700d700d600800126007f00d40122007e00d300d2007d00d0007b007900db008200ca0078007700c90075) (by decide +kernel) (by decide +kernel))
def z114 : Cubes := (q95xInput.drop 0)
theorem z114Ok : Cover pMidSix .post 81 z114 :=
  (q95xDone.slice (offset:=0) (m:=81) (by decide +kernel)).apply (z108Ok.routeTo (v:=(q95xLeft.drop 0)) (code:=0x006b006a00690115006800670114006600640060005f005e005d017f005c0108005b014d0107014c005801060057017e0056014b0105005501040054014a00530050004f004e004d004c004b004a00fb00fa017c00480146014500f9014400f800450040003f0171003e003d00e600e5003c003b00e40136003a0135016c013400390169003800e300e2003701330131003600350130003401620033002b002a0029) (by decide +kernel) (by decide +kernel)) (z108Ok.routeTo (v:=(q95xRight.drop 0)) (code:=0x018200be011900bd0156011700bc00b800b60116015500bb011300ba015400b3011200b2011000b10152010f018000b0010e010d00af010c014f014e00ae010a00ab005200aa010300a900a800a700a4014900a30148010100a200fe00fd00a1009f0147017a00fc00f500f400a0009a014101400099013f00f3009800f10097017700f0013c00960095013b013a00eb00ea01380093017500e900e800f6009c0092) (by decide +kernel) (by decide +kernel))
def z115 : Cubes := z109.append 118 z110
theorem z115Ok : Cover pMidSix .post 180 z115 :=
  z109Ok.append z110Ok
def z116 : Cubes := z111.append 38 z112
theorem z116Ok : Cover pMidSix .post 74 z116 :=
  z111Ok.append z112Ok
def z117 : Cubes := z113.append 39 z114
theorem z117Ok : Cover pMidSix .post 120 z117 :=
  z113Ok.append z114Ok
def z118 : Cubes := z115.append 180 z116
theorem z118Ok : Cover pMidSix .post 254 z118 :=
  z115Ok.append z116Ok
def z119 : Cubes := z118.append 254 z117
theorem z119Ok : Cover pMidSix .post 374 z119 :=
  z118Ok.append z117Ok
def z120 : Cubes := (q5xInput.drop 143)
theorem z120Ok : Cover pMidSix .post 113 z120 :=
  (q5xDone.slice (a:=143) (m:=113) (by decide +kernel)).cover
def z121 : Cubes := (q6xInput.drop 0)
theorem z121Ok : Cover pMidSix .post 22 z121 :=
  (q6xDone.slice (a:=0) (m:=22) (by decide +kernel)).cover
def z122 : Cubes := (q50xInput.drop 225)
theorem z122Ok : Cover pMidSix .post 31 z122 :=
  (q50xDone.slice (a:=225) (m:=31) (by decide +kernel)).cover
def z123 : Cubes := (q51xInput.drop 0)
theorem z123Ok : Cover pMidSix .post 47 z123 :=
  (q51xDone.slice (a:=0) (m:=47) (by decide +kernel)).cover
def z124 : Cubes := (q70xInput.drop 453)
theorem z124Ok : Cover pMidSix .post 43 z124 :=
  (q70xDone.slice (offset:=453) (m:=43) (by decide +kernel)).apply (z119Ok.routeTo (v:=(q70xLeft.drop 453)) (code:=0x00b100d900ac00a6005e016d016400a20162015b015a01520048004600f1009c014a00ef00ec01400096013e00350131012f00e600e3008b0021001f008a011f0089011d011500130104010000b5007b00ff00770003) (by decide +kernel) (by decide +kernel)) (z119Ok.routeTo (v:=(q70xRight.drop 453)) (code:=0x007500710068016e005f005c016500a30163015c0054004c0049004700f3014c014b00f000ed003b013f00c5003600c1013000e700e4008c00220020001d001c011e00bc01160014000f000d000a0008000700780004) (by decide +kernel) (by decide +kernel))
def z125 : Cubes := (q84xInput.drop 484)
theorem z125Ok : Cover pMidSix .post 28 z125 :=
  (q84xDone.slice (offset:=484) (m:=28) (by decide +kernel)).apply (z119Ok.routeTo (v:=(q84xLeft.drop 484)) (code:=0x0026002500bb011c001b001a001900180119011701130111010f010e010c010a01090108010701060105000e01020101000c00b400050000) (by decide +kernel) (by decide +kernel)) (z119Ok.routeTo (v:=(q84xRight.drop 484)) (code:=0x012101200088008700b900b8011b00b6011a01180114011201100086010d010b008500840083008200810103007e007d007c007a00fe0076) (by decide +kernel) (by decide +kernel))
def z126 : Cubes := (q85xInput.drop 0)
theorem z126Ok : Cover pMidSix .post 58 z126 :=
  (q85xDone.slice (offset:=0) (m:=58) (by decide +kernel)).apply (z119Ok.routeTo (v:=(q85xLeft.drop 0)) (code:=0x006f01750174006101710170016f005b005a005901690167016600d100570056015f015d0158015600520050004d01540153004b0150014f01480147014601450041003f003e003d01430141013c013b013901370136013500370133012e00330032012b012a01280030002f0125012401230122) (by decide +kernel) (by decide +kernel)) (z119Ok.routeTo (v:=(q85xRight.drop 0)) (code:=0x00d700aa00a90173017200a800a700d4016c016b016a016800a500a400d001610160015e0159015700d500cf015500a0009f0151009e009d0149009b009a0099009700cb00c7014400c60142013d0095013a0094009300c3003801340092012d012c009100c00129012701260090008f008e008d) (by decide +kernel) (by decide +kernel))
def z127 : Cubes := (q95xInput.drop 81)
theorem z127Ok : Cover pMidSix .post 58 z127 :=
  (q95xDone.slice (offset:=81) (m:=58) (by decide +kernel)).apply (z119Ok.routeTo (v:=(q95xLeft.drop 81)) (code:=0x007300b00072006e006d006c006b006a006900f90067006600f60064006300620060005d005800550053004f004e004a00450044004300420040003c003a0039003400ea0031002e002d002c002b002a002900bd002800270024001e001700db00160015001200da00110010000b000900020001) (by decide +kernel) (by decide +kernel)) (z119Ok.routeTo (v:=(q95xRight.drop 81)) (code:=0x00b300b20074007000fd00d800af00fc00fb00fa00ae00ad00ab00d600f8006500f700f500d300d200f400a1005100f200ce014e014d00cd009800cc00ee00ca00c900eb00c800e900bf00e8013800c400e5013200c200be00e2002300e100ba00e000b700df00de00dd00dc0080007f00060079) (by decide +kernel) (by decide +kernel))
def z128 : Cubes := z120.append 113 z121
theorem z128Ok : Cover pMidSix .post 135 z128 :=
  z120Ok.append z121Ok
def z129 : Cubes := z122.append 31 z123
theorem z129Ok : Cover pMidSix .post 78 z129 :=
  z122Ok.append z123Ok
def z130 : Cubes := z124.append 43 z125
theorem z130Ok : Cover pMidSix .post 71 z130 :=
  z124Ok.append z125Ok
def z131 : Cubes := z126.append 58 z127
theorem z131Ok : Cover pMidSix .post 116 z131 :=
  z126Ok.append z127Ok
def z132 : Cubes := z128.append 135 z129
theorem z132Ok : Cover pMidSix .post 213 z132 :=
  z128Ok.append z129Ok
def z133 : Cubes := z130.append 71 z131
theorem z133Ok : Cover pMidSix .post 187 z133 :=
  z130Ok.append z131Ok
def z134 : Cubes := z132.append 213 z133
theorem z134Ok : Cover pMidSix .post 400 z134 :=
  z132Ok.append z133Ok
def z135 : Cubes := (q6xInput.drop 22)
theorem z135Ok : Cover pMidSix .post 166 z135 :=
  (q6xDone.slice (a:=22) (m:=166) (by decide +kernel)).cover
def z136 : Cubes := (q51xInput.drop 47)
theorem z136Ok : Cover pMidSix .post 84 z136 :=
  (q51xDone.slice (a:=47) (m:=84) (by decide +kernel)).cover
def z137 : Cubes := (q70xInput.drop 496)
theorem z137Ok : Cover pMidSix .post 16 z137 :=
  (q70xDone.slice (offset:=496) (m:=16) (by decide +kernel)).apply (z134Ok.routeTo (v:=(q70xLeft.drop 496)) (code:=0x001f0092009100170013008f008c0101000f0157000a01560007008900000087) (by decide +kernel) (by decide +kernel)) (z134Ok.routeTo (v:=(q70xRight.drop 496)) (code:=0x0020001b001a00180014001200d600110010000d000b00090008010000010088) (by decide +kernel) (by decide +kernel))
def z138 : Cubes := (q71xInput.drop 0)
theorem z138Ok : Cover pMidSix .post 78 z138 :=
  (q71xDone.slice (offset:=0) (m:=78) (by decide +kernel)).apply (z134Ok.routeTo (v:=(q71xLeft.drop 0)) (code:=0x00d200d10083018f00cf00cd018d00cb00ca00c8018b007b018801860077018500c4007200c30154018000c2017f00bf00fb017e00bc014d014900680147017c017900b600b500f300b3005600f200b001380136013500ab01330172012f004b012b012a012901260122012100a700a6011c00a4009f003c00e2016200e1009d009b016000310099010d010b009800dc0108015a0097009501590094) (by decide +kernel) (by decide +kernel)) (z134Ok.routeTo (v:=(q71xRight.drop 0)) (code:=0x0086008500840081018e00ce007f007e007d00c9018c007c0079018700780075018400730183018100700153015200c0006f006d006c006a014a006900660146005f013d013a005900b400570054005301390178004f0173004e01320171004c012c01700049004801230047011f011d016700a500a0003d003b003900370036011801610032010e015e010c010a002c0109015b0107010401030158) (by decide +kernel) (by decide +kernel))
def z139 : Cubes := (q85xInput.drop 58)
theorem z139Ok : Cover pMidSix .post 43 z139 :=
  (q85xDone.slice (offset:=58) (m:=43) (by decide +kernel)).apply (z134Ok.routeTo (v:=(q85xLeft.drop 58)) (code:=0x00d300fe018a0189007100fa014c014b017d00f6006500640063017a0058005500f0017701750174004d00e8016f016801650164003e00e300350034003300dd002f002e002a002900240021001e001c001600d50006) (by decide +kernel) (by decide +kernel)) (z134Ok.routeTo (v:=(q85xRight.drop 58)) (code:=0x00d400cc00c700c6018200be014f00c100f900b800f5017b014300b700b200b100af00ef017600ad00ec00a900e70169016600a300e4009e0125016d00e0009a015f0111015d015c00da00d900d8009300d7008b008a) (by decide +kernel) (by decide +kernel))
def z140 : Cubes := (q95xInput.drop 139)
theorem z140Ok : Cover pMidSix .post 63 z140 :=
  (q95xDone.slice (offset:=139) (m:=63) (by decide +kernel)).apply (z134Ok.routeTo (v:=(q95xLeft.drop 139)) (code:=0x00820080007a00760074006e006b0067006200610060013f013e00f4005e013c013b005d005c005b005a005200510050004a00e90120016c00460045016b0044016a011e0043004200410040003f011b011a0163003a00380030002d002b002800db0027010601050026002500230022001d00190015000e000c00030002) (by decide +kernel) (by decide +kernel)) (z134Ok.routeTo (v:=(q95xRight.drop 139)) (code:=0x00d000ff015500c500fd00fc00bd014e015101500141014800bb00f800f700ba00b9014501440140014200f100ee00ac013400ed013700ae0131013000eb00ea012e00aa012d00e6012800e5016e0127012400a800a200a1011701160115011400df00de0119009c011301120110010f009600900102008e008d00050004) (by decide +kernel) (by decide +kernel))
def z141 : Cubes := z135.append 166 z136
theorem z141Ok : Cover pMidSix .post 250 z141 :=
  z135Ok.append z136Ok
def z142 : Cubes := z137.append 16 z138
theorem z142Ok : Cover pMidSix .post 94 z142 :=
  z137Ok.append z138Ok
def z143 : Cubes := z139.append 43 z140
theorem z143Ok : Cover pMidSix .post 106 z143 :=
  z139Ok.append z140Ok
def z144 : Cubes := z141.append 250 z142
theorem z144Ok : Cover pMidSix .post 344 z144 :=
  z141Ok.append z142Ok
def z145 : Cubes := z144.append 344 z143
theorem z145Ok : Cover pMidSix .post 450 z145 :=
  z144Ok.append z143Ok
def z146 : Cubes := (q6xInput.drop 188)
theorem z146Ok : Cover pMidSix .post 68 z146 :=
  (q6xDone.slice (a:=188) (m:=68) (by decide +kernel)).cover
def z147 : Cubes := (q7xInput.drop 0)
theorem z147Ok : Cover pMidSix .post 65 z147 :=
  (q7xDone.slice (a:=0) (m:=65) (by decide +kernel)).cover
def z148 : Cubes := (q51xInput.drop 131)
theorem z148Ok : Cover pMidSix .post 80 z148 :=
  (q51xDone.slice (a:=131) (m:=80) (by decide +kernel)).cover
def z149 : Cubes := (q71xInput.drop 78)
theorem z149Ok : Cover pMidSix .post 53 z149 :=
  (q71xDone.slice (offset:=78) (m:=53) (by decide +kernel)).apply (z145Ok.routeTo (v:=(q71xLeft.drop 78)) (code:=0x018200f900f700f500a0015600f000ef00e7008c014d00d3017b017601b801b501b101af0064006000c70170005601a601a401a0016b016a019a019801650039003401610030015f018e018c018a0023001f00b00106001c001600ab00a9000f01830005000300a60001) (by decide +kernel) (by decide +kernel)) (z145Ok.routeTo (v:=(q71xRight.drop 78)) (code:=0x00a500a400f800f600a1009e009a0099008e008d008b0075017c017701b901b601b201b00065006100c801ad005a01a701a501a1019f019d019b01990166003a0035016200310160018f018d018b002400200188001e001d001700ac00aa001001840006000400a70002) (by decide +kernel) (by decide +kernel))
def z150 : Cubes := (q85xInput.drop 101)
theorem z150Ok : Cover pMidSix .post 88 z150 :=
  (q85xDone.slice (offset:=101) (m:=88) (by decide +kernel)).apply (z145Ok.routeTo (v:=(q85xLeft.drop 101)) (code:=0x00a300a2009f009d009c00980154009600950181009301500090008f014e014c01bf017f008900880087008501be0084008301bd008200810080014401420140007b013e017d007a013d007700740073013b01790070013701b301ae0067006601340063013201730062005e005d005c005b0059012f00580055005400530127012201a2019e00480047011c0046003b00320112002f002e01900109002800270105010200150100000e00fd000700fb) (by decide +kernel) (by decide +kernel)) (z145Ok.routeTo (v:=(q85xRight.drop 101)) (code:=0x00f400f30157015500f101c100ee009701c000ed009400eb00e900e800e6018000e500e4008a014b014a014f00ea0148014700e300e200e1014600dd00dc00da01bc00d900d800d700d600780143014100db00d101b7017501b40135007901bb00d4017400d000cf013100ce013000cd00cc006800ca01aa012b012a01a900c4016f01a3012000490168011d019700bc011500b7011001930191010a00b900b201870103018600ae00ff00ad00fc00a8) (by decide +kernel) (by decide +kernel))
def z151 : Cubes := (q95xInput.drop 202)
theorem z151Ok : Cover pMidSix .post 84 z151 :=
  (q95xDone.slice (offset:=202) (m:=84) (by decide +kernel)).apply (z145Ok.routeTo (v:=(q95xLeft.drop 202)) (code:=0x009b0092009100860149007f007e007d013f007c007600710136006f006e006d006c006b006a0069005f012e01ab00570052005101210050004f004e011f004d004c004b011e019c004a01690045004400430118004200410040003f003e003d003c00380037003600330117002d010c015e002c010b002b015d002a015c01890029015b0026002500220021001b001a0019010400180014001300120011000b000a000900080000) (by decide +kernel) (by decide +kernel)) (z145Ok.routeTo (v:=(q95xRight.drop 202)) (code:=0x00f201530152015100ec00de00e000df0145017e00d5013c00d2013a01ba017a0139013800720178013300cb017200c601ac017100c9016e0129012800c30126012501a800c2016d016c00c1012d012c00c500c0016700bf011b00be011a019600bd012401230164011900bb011600ba0163019500b8019401140113011100b6010f00b5010800b3010700b10192010e010d00b4015a015900af0101018500fe0158000d000c00fa) (by decide +kernel) (by decide +kernel))
def z152 : Cubes := z146.append 68 z147
theorem z152Ok : Cover pMidSix .post 133 z152 :=
  z146Ok.append z147Ok
def z153 : Cubes := z148.append 80 z149
theorem z153Ok : Cover pMidSix .post 133 z153 :=
  z148Ok.append z149Ok
def z154 : Cubes := z150.append 88 z151
theorem z154Ok : Cover pMidSix .post 172 z154 :=
  z150Ok.append z151Ok
def z155 : Cubes := z152.append 133 z153
theorem z155Ok : Cover pMidSix .post 266 z155 :=
  z152Ok.append z153Ok
def z156 : Cubes := z155.append 266 z154
theorem z156Ok : Cover pMidSix .post 438 z156 :=
  z155Ok.append z154Ok
def z157 : Cubes := (q7xInput.drop 65)
theorem z157Ok : Cover pMidSix .post 159 z157 :=
  (q7xDone.slice (a:=65) (m:=159) (by decide +kernel)).cover
def z158 : Cubes := (q51xInput.drop 211)
theorem z158Ok : Cover pMidSix .post 45 z158 :=
  (q51xDone.slice (a:=211) (m:=45) (by decide +kernel)).cover
def z159 : Cubes := (q52xInput.drop 0)
theorem z159Ok : Cover pMidSix .post 55 z159 :=
  (q52xDone.slice (a:=0) (m:=55) (by decide +kernel)).cover
def z160 : Cubes := (q71xInput.drop 131)
theorem z160Ok : Cover pMidSix .post 44 z160 :=
  (q71xDone.slice (offset:=131) (m:=44) (by decide +kernel)).apply (z156Ok.routeTo (v:=(q71xLeft.drop 131)) (code:=0x00d200cd00c9015f015d006f00c500c200bc00ba014501ae005800b100ae013b004f012d012900a500f500a20125003b011d0036009a0097002e002c002a01190117017d0095008d001c001a001000dd010d0005000200d7) (by decide +kernel) (by decide +kernel)) (z156Ok.routeTo (v:=(q71xRight.drop 131)) (code:=0x00d300810077007400730070006c01b500bd00bb005f01af005901ab00af00520050004c0045004101a000a800f3003c011e0037018a011a002f002d002b002900e700e4017b0170001d001b0011000f00da0006000300d8) (by decide +kernel) (by decide +kernel))
def z161 : Cubes := (q85xInput.drop 189)
theorem z161Ok : Cover pMidSix .post 79 z161 :=
  (q85xDone.slice (offset:=189) (m:=79) (by decide +kernel)).apply (z156Ok.routeTo (v:=(q85xLeft.drop 189)) (code:=0x007e010401b4006a006701b201b1005501ac00fe00fd01aa013700fa01a9004e004d01a501a400f801a100430040003f003e019d019c00f2019b019a0199003a019701950194019100ec018f018e018d018b00320186018500280027018200240180017f0023017a01780177017601730172001f00de016f016e016d016c0017001500140013016a0169000d016700db000a000901650004016300d50162) (by decide +kernel) (by decide +kernel)) (z156Ok.routeTo (v:=(q85xRight.drop 189)) (code:=0x010700cb00c1010100ff01b300c000b601ad00b000b300fb00b200ad00ac01a801a701a6013500f900a900a601a301a2009f00f4019f00a400a300f101200198009d019600ee0192009b019e00a100a0018c01890099009800ea01840183018100960115017c00e3017900940093008f008e017100df0175017400920091016b00e100e0008c00dc008b0168008a0089008801660086016400d900d60085) (by decide +kernel) (by decide +kernel))
def z162 : Cubes := (q95xInput.drop 286)
theorem z162Ok : Cover pMidSix .post 96 z162 :=
  (q95xDone.slice (offset:=286) (m:=96) (by decide +kernel)).apply (z156Ok.routeTo (v:=(q95xLeft.drop 286)) (code:=0x0084008300820080007f0108007c007b007a007901050076007500720071006e006d0102006b0157015600690068010000660065014c014b0064014a01490148006300620061005e01b0005d005c005b005700560054014201410140013f0053013c005101360134004b004a00f60049012c00480047012b012a0044004201280121003d0039011f00380035003400330031018801870030002600e90025002201140021002000e2001e0019001800160012000e000c000b0008000700010000) (by decide +kernel) (by decide +kernel)) (z156Ok.routeTo (v:=(q95xRight.drop 286)) (code:=0x00d400d100d0010900cf00ce0106007d0161016000cc007800ca015e00c8010300c700c6015c015b00c40155015400bf015a0159015800c301520151015000b9014f014e014d015300be00600147014600b8005a00b700b50144014300b4013e013d013a0139013801330132013100f700ab0130012f012e00aa004600a700fc01270124012301220126011c00f000ef011b009c0193009e00eb019000ed00e80118011300e5017e0112011600e6011100900110010f010e010c0087010b010a) (by decide +kernel) (by decide +kernel))
def z163 : Cubes := z157.append 159 z158
theorem z163Ok : Cover pMidSix .post 204 z163 :=
  z157Ok.append z158Ok
def z164 : Cubes := z159.append 55 z160
theorem z164Ok : Cover pMidSix .post 99 z164 :=
  z159Ok.append z160Ok
def z165 : Cubes := z161.append 79 z162
theorem z165Ok : Cover pMidSix .post 175 z165 :=
  z161Ok.append z162Ok
def z166 : Cubes := z163.append 204 z164
theorem z166Ok : Cover pMidSix .post 303 z166 :=
  z163Ok.append z164Ok
def z167 : Cubes := z166.append 303 z165
theorem z167Ok : Cover pMidSix .post 478 z167 :=
  z166Ok.append z165Ok
def z168 : Cubes := (q7xInput.drop 224)
theorem z168Ok : Cover pMidSix .post 32 z168 :=
  (q7xDone.slice (a:=224) (m:=32) (by decide +kernel)).cover
def z169 : Cubes := q8xInput
theorem z169Ok : Cover pMidSix .post 256 z169 :=
  q8xDone.cover
def z170 : Cubes := q9xInput
theorem z170Ok : Cover pMidSix .post 256 z170 :=
  q9xDone.cover
def z171 : Cubes := q10xInput
theorem z171Ok : Cover pMidSix .post 256 z171 :=
  q10xDone.cover
def z172 : Cubes := q11xInput
theorem z172Ok : Cover pMidSix .post 256 z172 :=
  q11xDone.cover
def z173 : Cubes := q12xInput
theorem z173Ok : Cover pMidSix .post 256 z173 :=
  q12xDone.cover
def z174 : Cubes := q13xInput
theorem z174Ok : Cover pMidSix .post 256 z174 :=
  q13xDone.cover
def z175 : Cubes := (q14xInput.drop 0)
theorem z175Ok : Cover pMidSix .post 117 z175 :=
  (q14xDone.slice (a:=0) (m:=117) (by decide +kernel)).cover
def z176 : Cubes := (q52xInput.drop 55)
theorem z176Ok : Cover pMidSix .post 112 z176 :=
  (q52xDone.slice (a:=55) (m:=112) (by decide +kernel)).cover
def z177 : Cubes := (q71xInput.drop 175)
theorem z177Ok : Cover pMidSix .post 139 z177 :=
  (q71xDone.slice (offset:=175) (m:=139) (by decide +kernel)).apply (z167Ok.routeTo (v:=(q71xLeft.drop 175)) (code:=0x0100009c00fe01dd00fc00fa00f800f501db00f300f001da01d80092009000eb01d601d200e600e20086008400e1012901cd007f012800dd007b01cb017b00db00da01c800d900d8007a00d701c50178007501be01bd01bb01b900d4012200d2017600d1006900d0006600ce006400cd01af01ad00ca0172011e016f016d01aa01a801a0019f00c5005b005800c200550167019e0051004c00c0016201600117019b015d01580156019500bc011200ba0111004100b700b600b5003d01510191003a014d018e0148018a0189010a010900ac002e0187002b01860028013d00ab00aa00a8013a00a70183013700a6001d00a5001a01810180001701050131001400a30012001000a0017e009f000d000a000700040002) (by decide +kernel) (by decide +kernel)) (z167Ok.routeTo (v:=(q71xRight.drop 175)) (code:=0x0101009d00ff009b00fd00fb00f900f601dc00f400f1009401d90093009100ec008b008a01d100e30087008501cf008201ce0080007e00de007c01d001ca01c901cc0081012600df007d0078007701c4007601bf007301bc01ba00d5006b01b501b401b3006a0068006700cf006501b201b001ae012001ac00610170016e016a01a9005d016800c6005c005900570056005301660052004d0119019d019c004a015e019a0199015701540192004500bb0043004200b80040003f003e003c0150003b0159014b018d018b01440035003000ad002f0188002c013e002900250185002100a901840139013801820136001e001c001b01340133001800160132001500a40013001100a1017f012f000e000b000800050003) (by decide +kernel) (by decide +kernel))
def z178 : Cubes := (q85xInput.drop 268)
theorem z178Ok : Cover pMidSix .post 37 z178 :=
  (q85xDone.slice (offset:=268) (m:=37) (by decide +kernel)).apply (z167Ok.routeTo (v:=(q85xLeft.drop 268)) (code:=0x009e009a00970095008e008d01d701d501d401d300e0012701c101c000720071006e006d0123012101ab005e01a601a401a3011b011a0196011401930110018f014e010c018c010b0000) (by decide +kernel) (by decide +kernel)) (z167Ok.routeTo (v:=(q85xRight.drop 268)) (code:=0x010200f7012d009800ef00ee00ea00e900e800e700e400dc01c200d601c701c601b701b600d300cb00cc01a7016901a500c700c400c1019700bd019400b90190015200b100b200af0001) (by decide +kernel) (by decide +kernel))
def z179 : Cubes := (q95xInput.drop 382)
theorem z179Ok : Cover pMidSix .post 63 z179 :=
  (q95xDone.slice (offset:=382) (m:=63) (by decide +kernel)).apply (z167Ok.routeTo (v:=(q95xLeft.drop 382)) (code:=0x00990096008f008c00890088012a0083007900740070006f01b8006c0063006201710060005f01a201a1005a00540050004f004e004b0049004801150198015500470153004600440039003800370036003401460145003300320031002d002a00270026013c013b00240023002201080020001f0019000f000c00090006) (by decide +kernel) (by decide +kernel)) (z167Ok.routeTo (v:=(q95xRight.drop 382)) (code:=0x012e00f200ed017d00e5012b017c012c01250179017a01c3017701240174011f0173017501b100c900c8011c00c3016c016b011d0118016401630116016100bf015f00be01650113015c015b015a014f010f00b400b3014c010d00ae010e0143014a0149014700b0014201410140013f01070135010601040103013000a2) (by decide +kernel) (by decide +kernel))
def z180 : Cubes := z168.append 32 z169
theorem z180Ok : Cover pMidSix .post 288 z180 :=
  z168Ok.append z169Ok
def z181 : Cubes := z170.append 256 z171
theorem z181Ok : Cover pMidSix .post 512 z181 :=
  z170Ok.append z171Ok
def z182 : Cubes := z172.append 256 z173
theorem z182Ok : Cover pMidSix .post 512 z182 :=
  z172Ok.append z173Ok
def z183 : Cubes := z174.append 256 z175
theorem z183Ok : Cover pMidSix .post 373 z183 :=
  z174Ok.append z175Ok
def z184 : Cubes := z176.append 112 z177
theorem z184Ok : Cover pMidSix .post 251 z184 :=
  z176Ok.append z177Ok
def z185 : Cubes := z178.append 37 z179
theorem z185Ok : Cover pMidSix .post 100 z185 :=
  z178Ok.append z179Ok
def z186 : Cubes := z180.append 288 z181
theorem z186Ok : Cover pMidSix .post 800 z186 :=
  z180Ok.append z181Ok
def z187 : Cubes := z182.append 512 z183
theorem z187Ok : Cover pMidSix .post 885 z187 :=
  z182Ok.append z183Ok
def z188 : Cubes := z184.append 251 z185
theorem z188Ok : Cover pMidSix .post 351 z188 :=
  z184Ok.append z185Ok
def z189 : Cubes := z186.append 800 z187
theorem z189Ok : Cover pMidSix .post 1685 z189 :=
  z186Ok.append z187Ok
def z190 : Cubes := z189.append 1685 z188
theorem z190Ok : Cover pMidSix .post 2036 z190 :=
  z189Ok.append z188Ok
def z191 : Cubes := (q14xInput.drop 117)
theorem z191Ok : Cover pMidSix .post 139 z191 :=
  (q14xDone.slice (a:=117) (m:=139) (by decide +kernel)).cover
def z192 : Cubes := q15xInput
theorem z192Ok : Cover pMidSix .post 256 z192 :=
  q15xDone.cover
def z193 : Cubes := q16xInput
theorem z193Ok : Cover pMidSix .post 256 z193 :=
  q16xDone.cover
def z194 : Cubes := q17xInput
theorem z194Ok : Cover pMidSix .post 256 z194 :=
  q17xDone.cover
def z195 : Cubes := q18xInput
theorem z195Ok : Cover pMidSix .post 256 z195 :=
  q18xDone.cover
def z196 : Cubes := q19xInput
theorem z196Ok : Cover pMidSix .post 256 z196 :=
  q19xDone.cover
def z197 : Cubes := (q20xInput.drop 0)
theorem z197Ok : Cover pMidSix .post 190 z197 :=
  (q20xDone.slice (a:=0) (m:=190) (by decide +kernel)).cover
def z198 : Cubes := (q52xInput.drop 167)
theorem z198Ok : Cover pMidSix .post 89 z198 :=
  (q52xDone.slice (a:=167) (m:=89) (by decide +kernel)).cover
def z199 : Cubes := (q53xInput.drop 0)
theorem z199Ok : Cover pMidSix .post 140 z199 :=
  (q53xDone.slice (a:=0) (m:=140) (by decide +kernel)).cover
def z200 : Cubes := (q71xInput.drop 314)
theorem z200Ok : Cover pMidSix .post 198 z200 :=
  (q71xDone.slice (offset:=314) (m:=198) (by decide +kernel)).apply (z190Ok.routeTo (v:=(q71xLeft.drop 314)) (code:=0x01a501a301a1019f019d019b01990197019501930191018f018b01890187018501830181017f017d017b0179017701750173016f016b0169016701640161015f06c1015b07a707a507e707a301540151014a01480141013f013e013d013b013a01390137013501330131012f012d012b012901280127012501230121011f011d011c011b0119011801160114011301120111010f010d010b0109010701050103010100ff00fd00fc00fb00f900f700f600f400f200f000ee00ec00ea00e800e600e400e200e100df00de00dc00da00d800d600d400d300d100d000cf00cd00cb00ca00c900c700c500c300c100bf00bd00bb00b900b700b500b300b100af00ad00ac00aa00a900a700a500a300a1009f009d009b009900970096009400930091008f008d008b00890088008607a007e1079e079c07df007e06af06ae007707db006c006a0068006607d7079907d2006207ce07950052079207c907c8069d004807c207c007be07bc003e0699003b0037002d002b00270018001600140011000d000b07900006000400020000) (by decide +kernel) (by decide +kernel)) (z190Ok.routeTo (v:=(q71xRight.drop 314)) (code:=0x01a601a401a201a0019e019c019a01980196019401920190018c018a01880186018401820180017e017c017a0178017601740170016c016a016801650162016006cc030a07a807a607e807a401550308014b014902e9014002ce028b013c028a028901380136013401320130012e012c012a027402730126012401220120011e02580257011a025201170115023501fc01fb0110010e010c010a0108010601040102010000fe01e601e500fa00f801e000f500f300f100ef00ed00eb00e900e700e500e301cd00e001cc00dd00db00d900d700d501b700d201ae01ad00ce00cc0172017100c800c600c400c200c000be00bc00ba00b800b600b400b200b000ae016e00ab016d00a800a600a400a200a0009e009c009a009801660095016300920090008e008c008a015e008707e307e2079f079d07e0007f007b007a007807dc006d006b0069006707d807d30797006307cf07cd0053079407ca07cc069e005007c307c107bf07bd003f069a003c0038002e002c00280019001700150012000e000c000a0007000500030001) (by decide +kernel) (by decide +kernel))
def z201 : Cubes := q72xInput
theorem z201Ok : Cover pMidSix .post 512 z201 :=
  q72xDone.apply (z190Ok.routeTo (v:=q72xLeft) (code:=0x05be05bc05ba05b805b605b405b205b105af05ae05ac05aa05a805a605a505a305a205a0059e059c059a05980596059405930591058f058d058b058a05880587058505830581057f057d057b057905780576057405720570056e056c056a05680566056405620560055e055c055a05580556055405520550054e054c054a05480546054405420540053e053c053b053905370535053305310530052e052c052a05280526052405220520051e051c051b051905170515051305110510050e050d050b0509050705050503050104ff04fd04fb04f904f704f504f304f104ef04ed04eb04e904e704e504e304e104df04dd04db04d904d704d504d304d104cf04cd04cb06e007b207b107b006d804ba06d604b604b204b004ae04ac04aa04a804a604a404a204a0049e049c049a04980496049404920490048e048c048a04880486048404820480047e047c047a04780476047404720470046e046c046a04680466046404620460045e045c045a04580456045404520450044e044c044a04480446044404420440043e043c043a04380436043404320430042e042c042a04280426042404220420041e041c041a04180416041404120410040e040c040a0408040604040402040003fe03fc03fa03f803f603f403f203f003ee03ec03ea03e803e603e403e203e003de03dc03da03d803d603d403d203d003ce03cc03ca03c803c603c403c203c003be03bc03ba03b803b603b403b203b003ae03ac03aa03a803a603a403a203a0039e039c039a03980396039403920390038e038c038a03880386038403820380037e037c037a03780376037403720370036e036c036a03680366036403620360035e035c035a03580356035403520350034e034c034a03480346034403420340033e033c033a0338033603320330032e032c032a0328032603240322032007ac06d006ce03130310030d06ca06c9030603040302030002fe02fc02fa02f802f602f402f202f002ee02ec02ea02e702e502e302e102df02dd02db02d902d702d502d302d102cf02cc02ca02c802c602c402c202c002be02bc02ba02b802b602b402b202b002ae02ac02aa02a802a602a402a202a0029e029c029a02980296029402920290028e028c0287028502830281027f027d027b0279027702750271026f026d026b02690267026502630261025f025d025b0259025502530250024e024c024a02480246024402420240023e023c023a0238023602330231022f022d022b02290227022502230221021f021d021b02190217021502130211020f020d020b0209020702050203020101ff01fd01f901f701f501f301f101ef01ed01eb01e901e701e301e101de01dc01da01d801d601d401d201d001ce01ca01c801c601c401c201c001be01bc01ba01b801b501b301b101af01ab01a901a7) (by decide +kernel) (by decide +kernel)) (z190Ok.routeTo (v:=q72xRight) (code:=0x05bf05bd05bb05b905b705b505b3063105b0063005ad05ab05a905a7062705a4062605a1059f059d059b059905970595061d05920590058e058c06100589060f0586058405820580057e057c057a06020577057505730571056f056d056b05690567056505630561055f055d055b05590557055505530551054f054d054b05490547054505430541053f053d0601053a053805360534053205fe052f052d052b05290527052505230521051f051d05fb051a051805160514051205f6050f05f5050c050a0508050605040502050004fe04fc04fa04f804f604f404f204f004ee04ec04ea04e804e604e404e204e004de04dc04da04d804d604d404d204d004ce04cc078804ca04c404bf07af04bb04b804b704b304b104af04ad04ab04a904a704a504a304a1049f049d049b04990497049504930491048f048d048b04890487048504830481047f047d047b04790477047504730471046f046d046b04690467046504630461045f045d045b04590457045504530451044f044d044b04490447044504430441043f043d043b04390437043504330431042f042d042b04290427042504230421041f041d041b04190417041504130411040f040d040b0409040704050403040103ff03fd03fb03f903f703f503f303f103ef03ed03eb03e903e703e503e303e103df03dd03db03d903d703d503d303d103cf03cd03cb03c903c703c503c303c103bf03bd03bb03b903b703b503b303b103af03ad03ab03a903a703a503a303a1039f039d039b03990397039503930391038f038d038b03890387038503830381037f037d037b03790377037503730371036f036d036b03690367036503630361035f035d035b03590357035503530351034f034d034b03490347034503430341033f033d033b0339033703330331032f032d032b0329032703250323032107ad077c07aa03140311030e06cb030b030703050303030102ff02fd02fb02f902f702f502f302f102ef02ed02eb02e802e602e402e202e002de02dc02da02d802d602d402d202d002cd02cb02c902c702c502c302c102bf02bd02bb02b902b702b502b302b102af02ad02ab02a902a702a502a302a1029f029d029b02990297029502930291028f028d02880286028402820280027e027c027a0278027602720270026e026c026a02680266026402620260025e025c025a025602540251024f024d024b02490247024502430241023f023d023b02390237023402320230022e022c022a02280226022402220220021e021c021a02180216021402120210020e020c020a0208020602040202020001fe01fa01f801f601f401f201f001ee01ec01ea01e801e401e201df01dd01db01d901d701d501d301d101cf01cb01c901c701c501c301c101bf01bd01bb01b901b601b401b201b001ac01aa01a8) (by decide +kernel) (by decide +kernel))
def z202 : Cubes := (q73xInput.drop 0)
theorem z202Ok : Cover pMidSix .post 104 z202 :=
  (q73xDone.slice (offset:=0) (m:=104) (by decide +kernel)).apply (z190Ok.routeTo (v:=(q73xLeft.drop 0)) (code:=0x07030701070006fe06fc06fa068e068c068a06880686068406820680067e067c067a06f706f3067106f206f0066c06690667066506630661065e065c065a0658065606530651064f064d064b06480646064406420640063e063c063a063806350632062e062c062a0628062406220620061e061b06190617061506130611060d060b060906070605060305ff05fc05f905f705f406ed06ec05f006e805ee06e405e906e207b305e305e105e005df05dd05dc05db05d905d705d505d305d105cf05cd05cb05c905c705c505c405c205c0) (by decide +kernel) (by decide +kernel)) (z190Ok.routeTo (v:=(q73xRight.drop 0)) (code:=0x070406930692069006fd06fb068f068d068b06890687068506830681067f067d067b07b406730672066f06f1066d066a0668066606640662065f065d065b06590657065406520650064e064c06490647064506430641063f063d063b063906360633062f062d062b0629062506230621061f061c061a0618061606140612060e060c060a060806060604060005fd05fa05f8066e078d078a05f106e9066b06e505ea06e305e605e405e20660065505de064a063705da05d805d605d405d205d005ce05cc05ca05c805c6063405c305c1) (by decide +kernel) (by decide +kernel))
def z203 : Cubes := (q85xInput.drop 305)
theorem z203Ok : Cover pMidSix .post 116 z203 :=
  (q85xDone.slice (offset:=305) (m:=116) (by decide +kernel)).apply (z190Ok.routeTo (v:=(q85xLeft.drop 305)) (code:=0x069406910679067706760675067405f3078e05f205ef05ec05eb05e805e705e507f304c907f204c804c604c3078304c204c004be04bc0334031f077f07ab077d031d031b031a0319031807780316031507760312030f0773030c018d07710770076f076b07eb015d015c015a076607e90763076207e601530152075f075e0150075c014d014c01470144014301420758075607a107520083074a07dd007d007c007900720071006e0743006507d507d407d1073a00610060005f005e0734005c005b005a072e072c07c7004f004b072100420036002f070e002500240023002200210013000f0008) (by decide +kernel) (by decide +kernel)) (z190Ok.routeTo (v:=(q85xRight.drop 305)) (code:=0x070206ff06f9067806f806f606f5078f06ee06ef06ea078c078b078906eb06e606e1078506de06dd06da078706df078207f106db04bd033507f007ae06d506d306d1031c07ee077a07ec0779031e07ef06d20775077406cd06cf018e06c806c706c6076c06c306bf06be076906bd076d06c506c407a20761076006bc06bb076a06c0014e06ba0765075d075b075a06b906b706b606b807e506b406b306b206b10751074b07de06b006ac07d906a706a606ab06aa073907d00736073506a406a906a3073106a206a0072b07c607c50791069b07bb0713071207090708070707060705069500100009) (by decide +kernel) (by decide +kernel))
def z204 : Cubes := (q95xInput.drop 445)
theorem z204Ok : Cover pMidSix .post 67 z204 :=
  (q95xDone.slice (offset:=445) (m:=67) (by decide +kernel)).apply (z190Ok.routeTo (v:=(q95xLeft.drop 445)) (code:=0x074f0084008200810749008007480076007507da007400730070006f073d073c07d600640798073b005d07330059005800570056005500540051072a004e004d004c004a004900470720004600450044004300410040003d003a07ba003907180717003500340033003207100031070f0030002a002900260020001f001e001d001c001b001a) (by decide +kernel) (by decide +kernel)) (z190Ok.routeTo (v:=(q95xRight.drop 445)) (code:=0x075707540755074e06b5074d074c07530747075007460745079b0744079a06ad0742074106a8073e073806a50740073f0732073007370796072f079306a10729069c07cb072d0726069f0725072407c4072307280727071f0722071e071d071c0698071b0716071a07b907190715069707140711070d070c070b07b8070a07b7069607b607b5) (by decide +kernel) (by decide +kernel))
def z205 : Cubes := (q96xInput.drop 0)
theorem z205Ok : Cover pMidSix .post 21 z205 :=
  (q96xDone.slice (offset:=0) (m:=21) (by decide +kernel)).apply (z190Ok.routeTo (v:=(q96xLeft.drop 0)) (code:=0x067005ed04c704c5078104c104b904b4077e077703170309076e0159015801570156014f014601450085) (by decide +kernel) (by decide +kernel)) (z190Ok.routeTo (v:=(q96xRight.drop 0)) (code:=0x06f406e706dc06d90786078406d704b5078006d407ed077b07a907720768076707ea06c20764075907e4) (by decide +kernel) (by decide +kernel))
def z206 : Cubes := z191.append 139 z192
theorem z206Ok : Cover pMidSix .post 395 z206 :=
  z191Ok.append z192Ok
def z207 : Cubes := z193.append 256 z194
theorem z207Ok : Cover pMidSix .post 512 z207 :=
  z193Ok.append z194Ok
def z208 : Cubes := z195.append 256 z196
theorem z208Ok : Cover pMidSix .post 512 z208 :=
  z195Ok.append z196Ok
def z209 : Cubes := z197.append 190 z198
theorem z209Ok : Cover pMidSix .post 279 z209 :=
  z197Ok.append z198Ok
def z210 : Cubes := z199.append 140 z200
theorem z210Ok : Cover pMidSix .post 338 z210 :=
  z199Ok.append z200Ok
def z211 : Cubes := z201.append 512 z202
theorem z211Ok : Cover pMidSix .post 616 z211 :=
  z201Ok.append z202Ok
def z212 : Cubes := z203.append 116 z204
theorem z212Ok : Cover pMidSix .post 183 z212 :=
  z203Ok.append z204Ok
def z213 : Cubes := z206.append 395 z207
theorem z213Ok : Cover pMidSix .post 907 z213 :=
  z206Ok.append z207Ok
def z214 : Cubes := z208.append 512 z209
theorem z214Ok : Cover pMidSix .post 791 z214 :=
  z208Ok.append z209Ok
def z215 : Cubes := z210.append 338 z211
theorem z215Ok : Cover pMidSix .post 954 z215 :=
  z210Ok.append z211Ok
def z216 : Cubes := z212.append 183 z205
theorem z216Ok : Cover pMidSix .post 204 z216 :=
  z212Ok.append z205Ok
def z217 : Cubes := z213.append 907 z214
theorem z217Ok : Cover pMidSix .post 1698 z217 :=
  z213Ok.append z214Ok
def z218 : Cubes := z215.append 954 z216
theorem z218Ok : Cover pMidSix .post 1158 z218 :=
  z215Ok.append z216Ok
def z219 : Cubes := z217.append 1698 z218
theorem z219Ok : Cover pMidSix .post 2856 z219 :=
  z217Ok.append z218Ok
def z220 : Cubes := (q20xInput.drop 190)
theorem z220Ok : Cover pMidSix .post 66 z220 :=
  (q20xDone.slice (a:=190) (m:=66) (by decide +kernel)).cover
def z221 : Cubes := q21xInput
theorem z221Ok : Cover pMidSix .post 256 z221 :=
  q21xDone.cover
def z222 : Cubes := q22xInput
theorem z222Ok : Cover pMidSix .post 256 z222 :=
  q22xDone.cover
def z223 : Cubes := q23xInput
theorem z223Ok : Cover pMidSix .post 256 z223 :=
  q23xDone.cover
def z224 : Cubes := q24xInput
theorem z224Ok : Cover pMidSix .post 256 z224 :=
  q24xDone.cover
def z225 : Cubes := q25xInput
theorem z225Ok : Cover pMidSix .post 256 z225 :=
  q25xDone.cover
def z226 : Cubes := q26xInput
theorem z226Ok : Cover pMidSix .post 256 z226 :=
  q26xDone.cover
def z227 : Cubes := q27xInput
theorem z227Ok : Cover pMidSix .post 256 z227 :=
  q27xDone.cover
def z228 : Cubes := (q28xInput.drop 0)
theorem z228Ok : Cover pMidSix .post 63 z228 :=
  (q28xDone.slice (a:=0) (m:=63) (by decide +kernel)).cover
def z229 : Cubes := (q53xInput.drop 140)
theorem z229Ok : Cover pMidSix .post 116 z229 :=
  (q53xDone.slice (a:=140) (m:=116) (by decide +kernel)).cover
def z230 : Cubes := (q54xInput.drop 0)
theorem z230Ok : Cover pMidSix .post 207 z230 :=
  (q54xDone.slice (a:=0) (m:=207) (by decide +kernel)).cover
def z231 : Cubes := (q73xInput.drop 104)
theorem z231Ok : Cover pMidSix .post 408 z231 :=
  (q73xDone.slice (offset:=104) (m:=408) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q73xLeft.drop 104)) (code:=0x042a0428042604240421041d041b04190417041504130410040e040b04070403040103ff03fd03fb03f903f703f403f203ed06a203ea03e603dc03d803d603d403d203d003ce03cc03ca03c803c603c403c203be03ba03b703b403b203b003ae03ac03a603a4039f039d039b03990397039503920390038e038a038803860381037c037a0378037603740371036f036d036b09530368094a03640361035e035c0359035503520350034e034c0349034703430341033e03380336033403320330032e032b0329032603240320031d031b031603140ab4030e03060304030002fe02fc02fa02f802f602f402f202f002ee02ec02ea02e802e602e406930aae0aa9068b02d802cf02cd02cb02c902c702c302c102bf02bb02b802b502b002ad02ab02a902a402a2029f029d029a0298029402920290028e028c028a0288086a086902830280027e027c02790277027502730271026a026802640260025e025c025a02580256025402520250024e024c024a0248024602440242023d023b023802350233022f022d0228022602240220021e021502130211020f020d020a0208020602040202020001fe01fc01fa01f701f401f201ef01ed01eb01e801e601e40a8e068101cf01cd01cb01c901c701c501c001be01bd01bb01ba01b801b601b301b001ae01ab01a901a701a501a201a1019f019d019b01990197019501930191018f018e018c018b018901870185018301820181017f017901730171016b0165016301610160015e015c015a015901570156014f014d014b014901470146014401420140013e013c013b013901370135013301310130012e012c012a01290127012501230121011f0676067101140110010b0109010601040102010000ff00fe00fc00fa00f700f500f300f100ef00ed00eb00e900e700e300e100df00dd00db00d900d700d500d300d100cf00cd00cb0a78066800c6066600c000bb00b700b5065e065b00ab00a6065800a30652009d009b009700920090008c064d064a00840080007e007a007800720071006f006d006b00690067006500630061005f005d005b00590057005500530051004f004d004b0049004700420040003e0033001e001800160012000f000a0008000600020000) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q73xRight.drop 104)) (code:=0x04f904290427042504f0041e041c041a0418041604140411040f04dc04d904040402040003fe03fc03fa03f803f503f303ee06a303eb03e703dd03d903d703d503d303d103cf03cd03cb03c903c703c503c303bf03bb03b803b503b303b103af03ad03a703a503a0039e039c039a0398039603930391038f038b038903870382037d037b03790377037503720370036e036c036a0369036703650362035f035d035a035603530351034f034d034a034803440342033f03390337033503330331032f032c032a032703250321031e031c031703150313030f03070305030102ff02fd02fb02f902f702f502f302f102ef02ed02eb02e902e702e5069402e203da068c02d902d002ce02cc02ca02c802c402c202c002bc02b902b602b102ae02ac02aa02a502a302a0029e029b0299029502930291028f028d028b02890346034502840281027f027d027a0278027602740272026b026902650261025f025d025b02590257025502530251024f024d024b0249024702450243023e023c0239023602340230022e0229022702250221021f0216021402120210020e020b0209020702050203020101ff01fd01fb01f801f501f301f001ee01ec01e901e701e501e0068201d001ce02b301ca01c802af01c101bf02a601bc029c01b901b701b401b101af01ac01aa028601a601a3028201a0019e019c019a01980196019401920190026c018d0aa2018a018801860184026702630180076a01740172016c0166016401620217015f015d015b020c015801f90150014e014c014a014801f6014501430141013f013d01f1013a013801360134013201ea012f012d012b01e3012801260124012201200677067201150111010c010a01070105010301010752075100fd00fb00f800f600f400f200f000ee00ec00ea00e800e400e200e000de00dc00da00d800d600d400d200d000ce00cc0a79066900c7066700c100bc00b800b6065f066500ac00a7065900a40653009e009c009800930091008d064e064b00850081007f007b0079007300770070006e006c006a00680066006400620060005e005c005a00580056005400520050004e004c004a00480a5d0041003f0034001f0019001700130010000b0009000700030001) (by decide +kernel) (by decide +kernel))
def z232 : Cubes := (q74xInput.drop 0)
theorem z232Ok : Cover pMidSix .post 264 z232 :=
  (q74xDone.slice (offset:=0) (m:=264) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q74xLeft.drop 0)) (code:=0x072c072b07290722071f071c071807140711070f0636070d062e07070704070307020627070006ff06fe06fc06fb06f906f806f506f40620061d06f106f0061a06ef06ed06eb06e906df06dc060c06d906d8060606040602060005fe05fc05fa05f805f605f405f205f005ee05ec05ea05e805e605e405e206d606cf05db06c705d405d105cd05cb05c905c705c505c305c105bf05bd05bb05b905b705b505b305b105af05ad05ab05a705a505a305a1059f059d059b05990597059505930591058f058d058b05890587058505830580057e057c06c406c006bf06bd06ba057106b8056e056c05690567056505620560055e055c055a05580556055405520550054b05490547054505430541053f053d0537053505330530052e052c052a05280526052405220520051e051a0517051505130511050e050a050805050503050104ff04fd04fa04f704f504f304f104ee04ec04e904e704e504e304e004de04da0a0c06ab0a0906a906a706a504c804c704c504c304c204c004be04bc04bb04b904b704b504b304b104af04ad04ac04aa04a804a604a404a1049f049d049b049904970495049304910490048e048c048a04880486048404820480047e047c047a04780476047404720470046e046c046a04680466046404620460045e045c045b045904570455045404520450044c044a04480446044404420440043e043c043a04380436043404320430042e09c8042b) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q74xRight.drop 0)) (code:=0x072d0648072a07230720071d07190715063807100637070e062f062b070507080629062807010626062506fd062406fa062306f606220621061e06f2061c061b061906ee06f306ea06e006dd060d06da060a060706050603060105ff05fd05fb05f905f705f505f305f105ef05ed05eb05e905e705e505e306d706d005dc06c805d505d205ce05cc05ca05c805c605c405c205c005be05bc05ba05b805b605b405b205b005ae05ac05a805a605a405a205a0059e059c059a05980596059405920590058e058c058a0588058605840581057f057d06c906c10a4606be06bb057206b9056f056d056a0568056605630561055f055d055b05590557055505530551054c054a05480546054405420540053e0538053605340531052f052d052b05290527052505230521051f051b0518051605140512050f050b0509050605040502050004fe04fb04f804f604f404f204ef04ed04ea04e804e604e404e104df04db04d806ac04ce06aa06a806a604c9056b04c604c4056404c104bf04bd053c04ba04b804b604b404b204b004ae053904ab04a904a704a504a20532049e049c049a04980496051d0492051c048f048d048b04890487048504830510047f047d047b047904770475050d0471046f046d046b04690467046504630461045f045d050c045a04580456050704530451044d044b04490447044504430441043f043d043b04390437043504330431042f042d042c) (by decide +kernel) (by decide +kernel))
def z233 : Cubes := (q85xInput.drop 421)
theorem z233Ok : Cover pMidSix .post 91 z233 :=
  (q85xDone.slice (offset:=421) (m:=91) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q85xLeft.drop 421)) (code:=0x0b1107590b0f0b0c011901180b0a0b080b05010e010d075300e600e5074f0b020b000afc0afb074b074a0af800bf00ba0af600b407470af40af100b300b2074307420aee0aec0aeb0aea00b00ae800aa073e00a900a500a200a10ae40ae30ae2073c0ae00ade0adc0ada009a00960ad8008f008e0ad70ad50ad30ad10ad000830082007d007c0735007400450043003c07340039003700310730002e002b002a00280024002300220020001c001a0014000e000c0004) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q85xRight.drop 421)) (code:=0x0b1206790b10067507550b0b07540b090b0601160b070108075000f90b040b03066f0b01074e0aff074d0afe00c80afa0af9074906640662074607440aef0af5066106600aed074107400af3065d073f065c0ae7065a073d0ae60ae50657065606540ae10adf0add0adb0650073b0ad9073a0739064f0ad60ad40ad2064c00880738073707360649007500460044003d003b003a0038003600350032002d072f00290025072e002c0021001d001b00150011000d0005) (by decide +kernel) (by decide +kernel))
def z234 : Cubes := (q86xInput.drop 0)
theorem z234Ok : Cover pMidSix .post 314 z234 :=
  (q86xDone.slice (offset:=0) (m:=314) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q86xLeft.drop 0)) (code:=0x064706460644063e063d06390635063406300582051904fc04eb04e204d404d10a0009ff09f709e609d709c709c5042304220412040c040a040803f10b250ab80b2203db03aa03a80b2003a109680967096609620956095509520950094e094d094b0949094809470366094409420940093e093d093c093a093809370936093409320931092f0924091d09180916091509110910090c090a0907034b090603400903033c090108ff08fc033b08f808f608f408f008ed08eb08e908e708e5032d08b7032808b608b50322031f08b408b3031a08b103190318031203110310030d0ab208a10b1f0aac0aab0b1e02e0089e0b1c02d402d3089408930892088e088d088a0888088708860884088202b20880087e087d087c087a087808760875087408730871086f086e086d086c086b086808670865086308620861085f085d085b08590857085508530851084f084d084808460842083f083d08390838083408320830082f08210270081e081c081a026f0817081508120810080d080c080b08080807080408030802026d07ff07fd07fc07fb07f907f707f607f407f307f207f007ee07ed07ec07ea07e807e307e107df02660240023f023a023707da0232023107d907d807d7022b022a02230222021c021a02180a9e07d10b1a0b180b1707ce07cc0b160b1401d407c701c207c607c507c307c107c007be07bc07bb07b907b707b507b407b207b107ab07a907a707a507a307a1079f079d07990797079507910790078d078c078907880786078407820780077e077c077a077807730772017d017c076f076e017b017a076b017801770767076601760175076307620170016f016d016a01690167015501540153015201510b13) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q86xRight.drop 0)) (code:=0x07280a5b0727071b071a071707130712070c0a4c0a3f0a1c0a230a190a110ac204a304a00494044f044e09fe09c609c009ea098a09ac09a5097a097506a00ab90b230ab703ab03a903a303a203c103c003bd03b90384096b096a0951094f0969094c0965096409630946094509430941093f0960095f093b0939095e095d0935093303940930038d038c03850363036003830380035b037e03570373095409050904033d0902090008fd08fa08f908f708f508f108ee08ec08ea08e808e608fe08fb08f308f208ef032308e408e308e208b208e108b008d608ab08aa08ce08a5069b069a06990ab0069806910aa7089f0b1d089d0aa508990898089702c602c508960889089502be0885088302bd0881087f02ba02b7087b0879087702a802a702b40872087002a10297029608910890088f08660864088c088b0860085e085c085a08580856085408520850084e0849084708430840083e083a02870835083308310285027b0820081f081d081b08190818081608130811084c084b084a084508440841083c083b0801080007fe0837083607fa07f8082e07f5082d082c07f107ef082b082a07eb07e907e407e207e007de024107db0814080f080e026e080a080908060805022c07d607d507d4021d021b0219068706880b1b0b1907cf0a9607d306850b1501d501c401c307c907c807c407c201c607bf07bd01b507ba07b807b601b207b301ad07ac07aa07a807a607a407a207a0079e079a0798079607b007af07ae01a807ad01a40787078507830781077f077d077b0779079c079b0771077007940793076d076c079207690768078f078e07650764078b078a07610760016e075f075e0168017e0777077607750774075c) (by decide +kernel) (by decide +kernel))
def z235 : Cubes := (q96xInput.drop 21)
theorem z235Ok : Cover pMidSix .post 351 z235 :=
  (q96xDone.slice (offset:=21) (m:=351) (by decide +kernel)).apply (z219Ok.routeTo (v:=(q96xLeft.drop 21)) (code:=0x0645064306420641063f063c063b063a06320631062d062c062a061f06180617061606150614061306120611060f060e060b0609060805e005df05de0a5805dd05da05d90a5605d805d705d605d305d005cf0a520a510a4f0a4e0a4d0a4b057b0aca0ac9057a05790a47057805770a450576057505730570053a0a3e0a3d0a3c0a3b0a350a340a330a320a310a300a2f0a2e0a2d0a2b0a260a250a240a1b0a1a0a180a170a160a140a1304dd0ac60a100a0d0b2604d704d604d504d304d20a0b0ac104d00a0a04cf04cd04cc04cb0ac004ca0a050a040a020a0109f909f809ec09eb09e909e809e709db09da09d909d809cc09cb09ca09c909c209c109bf09be09bd09bc09b6042009b509b409b309b209b109b009af09ae09a709a6041f09a409a309a209a109a0099f099e099d0996099509940993099209910990098f098e098d098c098b040d098609850409097f097e097d040604050974097303f603f003ef09710abe0abd03ec0abb03e903e803e503e40ab503e303e2096c03e103e003df03de0961095909290928092709260925092309220921091c091b091a09190917090f090e090d09090908035408d708d508d408d308d208c708c608c508c408c308ba08b908b8033a08af08ae08ad08ac08a608a4030c08a3030b08a2030a03090308030303020aaf08a002e302e10aaa02df0aa402dd02dc02db089a02da02d702d602d502d202d10824082307e707e607e507dc02620a9f07d001e201e10a980a970a950a900a8f01df01de07cb01dc01db01da01d901d801d701d60a8a0a8901d301d201d101cc0a870a86075b075a0a83011e0b0e0b0d0a820757011d011c011b0756011a011701130112010f0a7b0a730a720a710afd00ca00c900c500c400c300c20af700be00bd00b907480af20a6800b100af00ae00ad0ae900a800a0009f009900950094008b008a00890087008600760030002f00270026) (by decide +kernel) (by decide +kernel)) (z219Ok.routeTo (v:=(q96xRight.drop 21)) (code:=0x07240726072507210acf0640071e07160633070b0709070a070606f706ec06e806e306e706e60a5a06e206e106e506e406db061006de05e10a5906d206d106d50a5706ce06cd06d406d306ca0ace06cc06cb05aa05a90a550a540a530a500acd06c606c50a4906c306c20acc0acb0a4a0a480b27057406bc053b0a430a420a410a400a44054f054e0a3a0a390a38054d0a370a360a2c0a2a0a290a280a220a210a200a1f0a270a1e0a1d0a1506b706b606b506b406b006af06ad0a120ac80ac706b30ac406b20ac30a0f0ac50a0e06b106ae0a0604810a0304730a080a0709f609f509f309f209f109e509e409e109e009d609d509d209d109fd09fc09fb09fa09c409c309f409bb09f009ba09ef09b909ee09b809ed09b709e309e209ad09df09de09dd09dc09ab09aa09a909a809d409d3099c099b09d009cf099a099909ce09cd099809970989098809870984098309820981097c097b097909780980097709760abf097206a40abc06a109700aba096f0ab6096e0b24069f069e096d0b21069d069c03bc03b6095c095b092e092d095a092c092b092a095809200957091f091e091409130912037f090b035808e008df08dd08db08d908d108d008cd08cc08c908c208c108be08bd08de08dc08da08d808cf08cb08a908ca08a808c808a708c008bf08bc08bb0697069606950ab30ab10aa80690089c0aa3089b068f0692068e068d0aad0aa602de08290827082808260825082207dd068a0aa107d20a9a0aa006890a990a9d06860a9c0a9b068401dd068007ca0a8c07cd0a940a930a920a910a8b0a8d0683067f0a88067e075d0a85067b0a84067d067c0678067a07580a810a80067406730a7f0a7e0a7d0a7c06700a770a76066c066e0a70066b0a7a074c0a750a74066d0a6f066a0a6e0a6d06630a6c0a690a6a0a6b0af007450a6706550a6606510a650a640a630a620a610a600a5f0a5e073307320a5c0731) (by decide +kernel) (by decide +kernel))
def z236 : Cubes := z220.append 66 z221
theorem z236Ok : Cover pMidSix .post 322 z236 :=
  z220Ok.append z221Ok
def z237 : Cubes := z222.append 256 z223
theorem z237Ok : Cover pMidSix .post 512 z237 :=
  z222Ok.append z223Ok
def z238 : Cubes := z224.append 256 z225
theorem z238Ok : Cover pMidSix .post 512 z238 :=
  z224Ok.append z225Ok
def z239 : Cubes := z226.append 256 z227
theorem z239Ok : Cover pMidSix .post 512 z239 :=
  z226Ok.append z227Ok
def z240 : Cubes := z228.append 63 z229
theorem z240Ok : Cover pMidSix .post 179 z240 :=
  z228Ok.append z229Ok
def z241 : Cubes := z230.append 207 z231
theorem z241Ok : Cover pMidSix .post 615 z241 :=
  z230Ok.append z231Ok
def z242 : Cubes := z232.append 264 z233
theorem z242Ok : Cover pMidSix .post 355 z242 :=
  z232Ok.append z233Ok
def z243 : Cubes := z234.append 314 z235
theorem z243Ok : Cover pMidSix .post 665 z243 :=
  z234Ok.append z235Ok
def z244 : Cubes := z236.append 322 z237
theorem z244Ok : Cover pMidSix .post 834 z244 :=
  z236Ok.append z237Ok
def z245 : Cubes := z238.append 512 z239
theorem z245Ok : Cover pMidSix .post 1024 z245 :=
  z238Ok.append z239Ok
def z246 : Cubes := z240.append 179 z241
theorem z246Ok : Cover pMidSix .post 794 z246 :=
  z240Ok.append z241Ok
def z247 : Cubes := z242.append 355 z243
theorem z247Ok : Cover pMidSix .post 1020 z247 :=
  z242Ok.append z243Ok
def z248 : Cubes := z244.append 834 z245
theorem z248Ok : Cover pMidSix .post 1858 z248 :=
  z244Ok.append z245Ok
def z249 : Cubes := z246.append 794 z247
theorem z249Ok : Cover pMidSix .post 1814 z249 :=
  z246Ok.append z247Ok
def z250 : Cubes := z248.append 1858 z249
theorem z250Ok : Cover pMidSix .post 3672 z250 :=
  z248Ok.append z249Ok
def z251 : Cubes := (q28xInput.drop 63)
theorem z251Ok : Cover pMidSix .post 193 z251 :=
  (q28xDone.slice (a:=63) (m:=193) (by decide +kernel)).cover
def z252 : Cubes := q29xInput
theorem z252Ok : Cover pMidSix .post 256 z252 :=
  q29xDone.cover
def z253 : Cubes := q30xInput
theorem z253Ok : Cover pMidSix .post 256 z253 :=
  q30xDone.cover
def z254 : Cubes := q31xInput
theorem z254Ok : Cover pMidSix .post 256 z254 :=
  q31xDone.cover
def z255 : Cubes := q32xInput
theorem z255Ok : Cover pMidSix .post 256 z255 :=
  q32xDone.cover
def z256 : Cubes := q33xInput
theorem z256Ok : Cover pMidSix .post 256 z256 :=
  q33xDone.cover
def z257 : Cubes := (q34xInput.drop 0)
theorem z257Ok : Cover pMidSix .post 140 z257 :=
  (q34xDone.slice (a:=0) (m:=140) (by decide +kernel)).cover
def z258 : Cubes := (q54xInput.drop 207)
theorem z258Ok : Cover pMidSix .post 49 z258 :=
  (q54xDone.slice (a:=207) (m:=49) (by decide +kernel)).cover
def z259 : Cubes := q55xInput
theorem z259Ok : Cover pMidSix .post 256 z259 :=
  q55xDone.cover
def z260 : Cubes := (q56xInput.drop 0)
theorem z260Ok : Cover pMidSix .post 16 z260 :=
  (q56xDone.slice (a:=0) (m:=16) (by decide +kernel)).cover
def z261 : Cubes := (q74xInput.drop 264)
theorem z261Ok : Cover pMidSix .post 248 z261 :=
  (q74xDone.slice (offset:=264) (m:=248) (by decide +kernel)).apply (z250Ok.routeTo (v:=(q74xLeft.drop 264)) (code:=0x01e001de01dc01da01d801d601d401d201cf01cd01cb01c701c501c301c10d310bbe0d2f09280bbc07a109270bb90bb80926092501b401b20bb501ab01a901a701a5092201a401a0019e019c019a019801960919091701940190018e018c018a0188018601840bb1090d0180017c017a0178017601740172016e016601640160015e015c015a01580156015401520150014b0148014601430141013f013d0d1f079a0bb00d1e0d1c07960902079507930baa0d170d15013b0d1201370ba70ba5012d012a0129012801270125012401220121011f011e011c011b011a01180115011401120110010f010e0ba4078f0ba00d0e0b9d0d0c0b97078e0d0808f908f8078c010a01080106078b010308f70b9200fc00fa00f80b9007880b8900f300e700e500e3078607850b8300de0d0200dd00dc08ed00d30b7e08eb0b7c08e900d100d000ce00cc00ca00c800c600c400c20b7b0783078200bf08e808e600be00bc078100b900b700b500b300b100af00ad00ab00a900a700a500a300a1009f009d009b00990097009500930091008f008d08e4008a08e10087008308de008008db007b007700730071006d006a00680066006400620060005e005c005b0053003800360031002f002d002900280026002400230020001d001a00180013000e000d000b000a000900070005000400020000) (by decide +kernel) (by decide +kernel)) (z250Ok.routeTo (v:=(q74xRight.drop 264)) (code:=0x01e101df01dd01db01d901d701d501d301d001ce01cc01c801c601c401c20d320bbf0d300d2e0d2d0d290d240bba0d2301be01bb01b501b301b101ac01aa01a801a60bb3092101a1019f019d019b01990197091a091809160914018f018d018b0189018701850bb2090e0181017d017b0179017701750173016f016701650161015f015d015b01590157015501530151014c01490147014401420140013e0bbd0d2a0bb70bb60d1d079701b8090107940bab09240d1601ae0d13013808ff08fd012e01a30195019201910126090f0123018201200905011d016d01680119014f014a011301110145013c0d1008fb0ba10b9f0b9e0b9908fa0b960b95010c0b94078d010b010901070105010401020b9300fd00fb00f90b910b8f08f400f400e800e600e408ef0d050b8700df0b8500ea00e908f000e20b7f08ec0b7d08ea00d200e100cf00cd00cb00c900c700c500c30cfd078400c100c00b7a08e708e500bd00bb00ba00b800b600b400b200b000ae00ac00aa00a800a600a400a200a0009e009c009a00980096009400920090008e008c008b00890088008400820081007d007c007800740072006e006b00690067006500630061005f005d08d200540039003700320030002e005a08cf00270025004a0021001e001b0019001408c508c4000c002c002b00080006002a00030001) (by decide +kernel) (by decide +kernel))
def z262 : Cubes := q75xInput
theorem z262Ok : Cover pMidSix .post 512 z262 :=
  q75xDone.apply (z250Ok.routeTo (v:=q75xLeft) (code:=0x0ced0e080e0604f204ef04ea0abb04e00e050ab90e030e0204d804d40ab404ce04cb0e0007d50dfc07d10dfb07d00df90ab00aaf04c107cc04bb07ca0aad04b404b204b004ab04a904a704a504a304a1049f049a0498049604940492048e048c048a048804860484047d047b0470046e046c04690467046504580456045504530450044b04490aa4044604440a860ded04390deb0a7c0436043204300a79042e0a770a750a6f0de20de00a6d0dde0ddc042c042a0428042604240a6804210a670a65041e0a630a62041b0a600a5e0ce30ce20a5a0dd50dd40dca0dc70dc50dc10dbf0dbd0dbb0db90db70db5041704140a5604120410040e0a540dae0daa040904070405040304010a4c03fd03f803f50da703e703e503e303e10a420da107bf0d990d9707bb0a3f03d103c203c003be03b30a3c0a3a03a403a203a0039d039403920a2c0cd60a290cd30cd10a27038503830a190a170a150a130ccc0cca0a100cc60cc30cc10cbe0cbc0cba0cb80d850cae0a07037d0cab0a040a030ca90ca70ca50ca20ca00d7a0d780d750d73037909fe09fc0c9909f90c96037509f70c9309f50c9109f20c8c0d660d640371036f036a09e9036603640361035d03560352034e03490344034007b60d6107b1033c0d5909da033603340d53032b0329032803260325031f031d031a09d909d709d509d103140311030f030903070c7d0c7b0c790c780c770c750c7309ce0c700c6f09cd09cb0c6d0c6b0c690c680c670c65030409c709c402fb02f709be02f302eb02e90c620c600c5e0c5c0c5a0c590c570c550c540c520c500c4f0c4d0c4b0c4809ba0c4609b509b30c440c420c410c3f0c3d0c3c0c3a0c380c370c350c340c320c300c2e0c2d0c2c0c2a0c280c260c240d4e0c230c2109b00d4d0d4c09ae09ac09aa09a809a709a409a202e002de09a00c1e099f02dd0c1d099d0c1b099b0c180c160c1409960c120c0f09930991098f0989098702d902d502d00985098302cb098202c802c402c1097d02bd02b802ac02aa02a802a602a402a1029d02980d4a0d480d460c0a07a70d4107a407a3029402920d3b0d370d36028c097a02840282027e027a02780277027502730977027202700c03026e0973026b0269097102670265026302620260025e025a0c010bff096f0bfc0259096d0bf90bf7096b0bf5096902570967025602540bf30bf10bef0bed0beb09640be80be609620be40be20960024d095e095c095a0958024c024a02480244095202420240023a0239023702340be00bde0bdc0bda0bd80bd60bd409510bd10bcf0bcd0bcb094f0bc9094e0bc6094d094b094902320945022e022c022a022702250bc20bc00941093f09370935093302220220021e021c092d021402120210020e020c0209020702050203020101ff01fd01fb01f901f501ec01e9) (by decide +kernel) (by decide +kernel)) (z250Ok.routeTo (v:=q75xRight) (code:=0x0afa0e090e0704f304f004eb0abc05850cec0aba0e040ab504d904d504d104cf04cc0e0107d60dfd07d204ca0ab20dfa0df00def04c204bd04bc07cb04b704b504b304b104ac04aa04a804a6053c04a204a0049b0499049704950493048f048d048b048904870485047e047c0471046f046d046a0468046604590457050a04540451044c044a0448044704450a870dee043a0dec0a7d0437043304310a7a042f0a780a760a700de30de10ce40ddf0ddd042d042b0429042704250423042204200a66041f0a64041d041c0a610a5f0a5d0a5c0a5b0ce00a570dcb0dc80dc60dc20dc00dbe0dbc0dba0db80db604180415041304db0411040f0a550daf0dab040a040804060404040203ff03fe03f903f60da803e803e603e403e20da40a410d9a03db03da07bc03d503d203c303c103bf03b40a3d0a3b03a503a303a1039e039503930a2d0a2b0a2a0cd40cd20cd0038603840a1a0a180a160a140a120ccb0a110cc70cc40cc20cbf0cbd0cbb0cb90d860d84037f037e0a060a05037c0a020a010ca60ca30ca10d7b0d790d760d74037a0378037709fb09fa0c97037609f809f603740c9209f309f10d670d6503720370036b0369036703650362035e03570353034f034a034503410d620d9807ba03d00d5a033b033703cd032f032c032a03c6032703b803ae031e03a90cd509d809d60a26031503120310030a03080ccd0c7c0c7a0cc90cc80c760c740c720c710cc50c6e09cc0cc00c6c0c6a0cb70cb60c66030509c80c6302fc02f80a0b02f402ec02ea0caa0c610c5f0c5d0c5b0ca80c580c560ca40c530c510c9f0c4e0c4c0c490d510d770a0009ff0c450c4309fd0c400c3e0c980c3b0c390c950c360c940c330c310c2f0c8f0c8e0c2b0c290c270c250d4f0c8b0c220c200d690d6809af09ad09ab09a909eb09ea09a302e1037309a10c1f036d036c099e02dc0c1c099c0c190c170c1509970c130c1009e50992099009df098802da02d602d102cf0984035402ca02c9034c02c2097e034702b902ad02ab02a902a702a502a2029e02990c0c0d490d470c0b07a80d420d3e02960295029302900d380c05028d028a02850283027f027b02790317027602740978097609750c04026f0974026c026a097202680266026409700261025f02fa0c020c000bfe0bfd096e0bfb0bfa0bf8096c0bf6096a02580968096602550bf40bf20bf00bee0bec0bea0be90be709630be50be30961024e095f095d095b09590957024b02490245095302430241023b02df023802350be10bdf0bdd0bdb0bd90bd70bd50bd30bd20bd00bce0bcc09500bca0bc80bc70bc5094c094a02330946022f022d022b022802260bc30bc10942094009380936093402230221021f021d092e021502130211020f020d020a0208020602040202020001fe01fc01fa01f601ed02a3) (by decide +kernel) (by decide +kernel))
def z263 : Cubes := (q76xInput.drop 0)
theorem z263Ok : Cover pMidSix .post 260 z263 :=
  (q76xDone.slice (offset:=0) (m:=260) (by decide +kernel)).apply (z250Ok.routeTo (v:=(q76xLeft.drop 0)) (code:=0x08c108bb08b708b5077108af0cf60e5608ac0e54076808a508a40e50089d0b5b0899075d08930890088c0e4f088a0882087f087c087a074907460e4c074308790873086c0735072f08690729085f085d071f085608530851084c084b084a0705084608450843083c083b08380836083406f80b4b0831083006ed06e906e70b450b4408210b43081f06da06d606d406d206d006ce06cc06ca06c806c606c4081e081a08160814081206bd0e48081006b6080e06af06aa06a806a606a406a2069e069c069a069806950693068e06840682067e067c080b080608050e440e410b3b080007ff07fa07f80b3a0663065f065d065b065906570655064f064d064b0649064706450643064106320630062e062c0621061f06180614060f060a0e3907f30b2507f107ee07ec0b230e3005fd05f907e805f505f305f105ef05ed05eb05e905e705e505e305e105dd05db05d705c605c405c205b505b305b105af05ad0b1605a5059f059d0b0605970b040b030afe0590058c05890583058107e60e2807e007df05780e220e1e0e1d07d905700af3056d07d705680566056405620560055705550553054f054d054b05490547054605440542053805350533052a0528052605240522051e051c05130510050d0aee0aed0aeb0ae905080506050405020e1b0adb0ad90ad80ad50ad10acf0ace0cee0acc0e190aca0e170e130e110e0e04f80ac50e0d0e0c0e0a) (by decide +kernel) (by decide +kernel)) (z250Ok.routeTo (v:=(q76xRight.drop 0)) (code:=0x077c08bc08b80cf8077208b00e57076c08ad076d076908a608a70763089e0762089a075e08940891088d0756088b07530880087d087b074a07470745074407420874073e07360730086a072a0860085e0720085708540721084d071207110706084707040703083d06ff083908370835070706f3083206f106ee06ea06e806e306e2082206df082006db06d706d506d306d106cf06cd06cb06c906c706c50e4a0823081706d90e4906d806bb06b806b706b206b006ab06a906a706a506a3069f069d069b069906960694068f06850683067f067d0811080f0b3f0679067806750801067307fb0670066b06a10697065e065c065a065806560650064e064c064a064806460644064206330631062f068106220620067a06150610060b0e3a0e38060607f207ef07ed060405ff05fe05fa07e905f605f405f205f005ee05ec05ea05e805e605e405e205de05dc05d805c705c505c305b605b405b205b005ae05a705a605a0059e059905980b05059605950591058d058a058405820e350e310e2f0af605f705770e1f05730e1c0571056f056e07d8056905670565056305610558055605540550054e054c054a054805c105450543053905360534052b0529052705250523051f051d05ab0511050e0aef0b150aec0aea050905070505050304ff04fd0ada0b070ad60ad20ad00b020b010acd0e1a0acb0e180e290e120e0f04f90ac60ac40ac20e0b) (by decide +kernel) (by decide +kernel))
def z264 : Cubes := (q86xInput.drop 314)
theorem z264Ok : Cover pMidSix .post 198 z264 :=
  (q86xDone.slice (offset:=314) (m:=198) (by decide +kernel)).apply (z250Ok.routeTo (v:=(q86xLeft.drop 314)) (code:=0x0a510cdf0a4e0db10db003fc03fb03fa0a4b0a4a0a4903f203f103f003ef0a4503ee03ed0a4403e003df03de03dd0da60da503dc0a400d9f0d9e0d9d0d9c0d9b03d903d803d703cf03ce0a3e03b50a340a330a3203ad0a2f03a803a703a6039803960ccf0d950a250a240a1f0a1e0a1d038d038c0a1b038803870d930d920d8f0cb50a0f0d8a0d880d870cb10caf0a0d0a0c03820d820d810a090a080c9e0c9d0c9c0c9b0c9a0c8d0d720d710d700d6f09f00d6c0d6a0359035809e109e0034b0348033e0d630d600d5f0c830d5c0d5b0d5809db0332033103300d54032e032d09c609c50303030209c109c009bf02fd02f902ef02ed09bc0c4a0c4709bb09b709b602e802e70d5009b209b109a609a502e302e202be02bc02bb02b402b202b00d4b0d450d3f028f028e0d350d340287028602810280096502530252095402470246023e023c022901d10d2b0bbb01c001bf01bd01bc0d2001b601b001af01ad091f091d0baf09040bae0d1a0ba90d1401360130012f0d0a0d0900f600f500ed08f208f100700057003e0035) (by decide +kernel) (by decide +kernel)) (z250Ok.routeTo (v:=(q86xRight.drop 314)) (code:=0x0dd70dd60dc90dc40dc3040b0a500a4f0db40db30db203f30a480a470a460da90a4d0dad0dac03eb03ea03e90a4307c907c80da30cda0da207c707c607c507c407c307c207c10d9607be07bd03b603bc03bb03ba03b903b203b103b003af039903970a310a3003ab03aa0a2e039f039c039b039a03910390038f0d940a220a210a20038e0d8b0d890cb30a0e0a1c038b038a03890d830a0a038103800d910d900d8e0d8d0d8c0d800d7f0d7e0d7d0d7c0d6e0d6d0d6b09ef09ee09ed09ec035a09e2033f07b90c8607b807b709de07b507b407b30d550c800d5e0d5d0d570d56030e030d030c030b09c2030002ff02fe030602f002ee09bd0c6409c3030102f602f502f202f10d5209b909b809b402e602e502e4098e098d098c02b502b302b107af07a907aa0d3a0d3907a607a509790d3302910d3d025d025c025b02510250024f023f023d0236020b0d2c07a2079f079e0d280d2707a001b70d220d210bb401a2091e079d079c079b079907980d1b0d1809000ba80d0b0d0f08f6078708f30b880d0408d6005808cd08cc) (by decide +kernel) (by decide +kernel))
def z265 : Cubes := (q87xInput.drop 0)
theorem z265Ok : Cover pMidSix .post 271 z265 :=
  (q87xDone.slice (offset:=0) (m:=271) (by decide +kernel)).apply (z250Ok.routeTo (v:=(q87xLeft.drop 0)) (code:=0x077e077d07790b62077807760773076f076007590758075707540750074e074b0748073a0737072b0719071807150b4e0710070a06fb06f906f706f60b4a06e50b4806e40b470b4606e106e006de06dc06c006bf06b306ae0690068c068a06880686067b0e460e45067706760b3d0e3f0b3c066f066e066d066c0e3e0e3d0668066706540653065206390b390b380b370b360b35062d062b062a062906260625061e061d061c061b061a06190b2e0b2d0b2c0b2b0611060e060d060c0b2806070e3c0e3b06050e320b24060306020601060005fb0b2105cd05cb05c905c005bf05be05bd05bc05bb05ba05b905b805b70b140b130b120b110b100b0f0b0e0b0c0b0b0b0905a405a305a205a10b000aff0e2c0e2b0e2a059405930592058b0afb058805870586057f057d0e240e230af805790af50e210e20057405720af4056a05410540053f053e053d053b053a05210520051a0518051605140ae80ae70ae60ae50ae40ae30ae10ae0050c050b04fe0e160e150e140e100ac904fb04fa04f404ee04ed04ec04e90ac104e604e404e304e20abd04e104dd04dc0ab604da04d604d004cd04c80df60df404c70df30df20df104bf04b904830482047f0aac0aab0aaa0472046b045c045b045a0a970a960a950a940a930a920a910a900a8d0a8c044104400a840a830a820a810a800a7f0a7e043c043b0de80de70de60de50de40ce50a6c0a6b0ddb0dda0dd90dd80dd20dd00dce0dcc040d040c0a530a52) (by decide +kernel) (by decide +kernel)) (z250Ok.routeTo (v:=(q87xRight.drop 0)) (code:=0x077f08c20b6308bd08be08b60b6108b40b5a0892088f08980895088908870881087e086f086d0868085908580850084f0849070b070208410b4d083e082e082c082b082a082908280b49082708250824081d081c081506ba06a0068d068b068906870680080d080c0e47080a0809080808070e430e420e400b3e0804080307fe07fd066206610660063a063806370636063506340640063f063e063d063c063b0628062706240b3406230b330b320b310b300b2f0612061706160b2a0b2906080b2707f707f607f507f40e370e360e340e3307ea05cf05ce05cc05ca05e005df05da05d905d605d505d405d305d205d10b200b1f0b1e0b1d0b1c0b1b0b1a0b190b180b1705ac05aa05a905a80b0d0e2e0e2d0b0a0b08059c059b059a0afd0cef058f058e0afc0580057e07e507e407e307dc07db07e207e1057c07de07dd056b055f055e055d055c055b055a055905520551051b0519051705150af20af10537053205310530052f052e052d052c05120ae20adf0ade0add0adc050105000ad704f704f604f50ac80ac704e704e50ac00abf0abe0ac30ab80ab70ceb04e804de04d704d20df80df70df50dff0dfe07d407d307ce04c604af04ae04ad047604750474047304a4049e049d049c0aa90aa80aa70aa604640463046204610460045f045e045d0a85043f043e043d0aa50452044f044e044d0a8f0a8e0a8b0a8a0a890a880a7b04380a6e0dea0de90ce60dd30dd10dcf0dcd041a0a590a580ce1) (by decide +kernel) (by decide +kernel))
def z266 : Cubes := (q96xInput.drop 372)
theorem z266Ok : Cover pMidSix .post 140 z266 :=
  (q96xDone.slice (offset:=372) (m:=140) (by decide +kernel)).apply (z250Ok.routeTo (v:=(q96xLeft.drop 372)) (code:=0x029b029a0c090c080d440c070d430297028b02890288027d027c026d0231023002240943021b021a021902180217021601f401f301f201f101eb01ea01e801e701e601e501e401e301e201ca01c901ba01b9092009150193090c0183017f017e016c016b016a016901630162014e014d013a01390134013301320131012c012b01160ba308fc010d0b980101010000ff00fe0b8e0d0700f700f200f100f000ef00ee00ec00eb00e000db00da00d900d800d700d600d500d400860085007f007e007a007900760075006f006c005900560055005200510050004f004e004d004c004b0049004800470046004500440043004200410040003f003d003c003b003a003400330022001f001c001700160015001200110010000f) (by decide +kernel) (by decide +kernel)) (z250Ok.routeTo (v:=(q96xRight.drop 372)) (code:=0x02b702b60c0d0c0e07ae07ad07ac07ab097c0d40097b0d3c0c0602710956095509440bc409320931094809470930092f092c092b092a0929093e093d01f0093c093b093a093901ef01ee01f801f70d260d250923091c091b09110910091309120909090809070906090b090a017101700d1909030bad0bac0d110ba6013508fe0117079207910ba207900d0d0b9c0b9b0b9a078a078908f50d060b8d0b8c0b8b0b8a0d030b860b840b820d010b810d000b8008ee0cff0cfe08e308e208e008df08dd08dc08da08d908d808d708d508d408d30b790b7808d108d00b770b760b750b7408ce0b730cfc0cfb0b720b710b700b6f0cfa0cf90b6b0b6e0b6d0b6c0b6a0b690b6808cb0b6708ca0b6608c908c80b6508c708c60b64) (by decide +kernel) (by decide +kernel))
def z267 : Cubes := (q97xInput.drop 0)
theorem z267Ok : Cover pMidSix .post 207 z267 :=
  (q97xDone.slice (offset:=0) (m:=207) (by decide +kernel)).apply (z250Ok.routeTo (v:=(q97xLeft.drop 0)) (code:=0x0780077b077a077507740770076e0cf70b60076b0b5f076a0e530cf50cf40b5d0766076507640b5c075f0b590cf20cf10b58075c075b075a07550cf007520751074f074d0b570e4d074c074107400b56073f0e4b0b55073d073907380734073307320731072e072d072c0728072607240b5007220b4f071e071d071c071b071a071607140713070f070e070c0708070107000b4c06fc06fa06f506f406f006ef06ec06eb06e606dd06c306c206c106be06bc06b906b406b10692069106740671066906660665065106090b2205fc05f805c80e25057b057a05760575056c0ad40ad304f104d304c90ce904c504c304c004be04b804b60aa30aa20a9d0a9c0a9b0a9a0a990a980a740a730a720a710ce80ce70a6a0a6904160cdd03f703ec0cdb03d60cd703d403d303c503c403b70a380a370a360a350a280a230cb20cb00cac0c89036e0363035c09e6035503510350034d0346034303420c850c84033d03390338033503330c7f0c7e09d409d309d20319031809cf031309ca09c9099802d402d302d202ce02cd02cc02c502c3097f02c002bf02af02ae02a0029f029c) (by decide +kernel) (by decide +kernel)) (z250Ok.routeTo (v:=(q97xRight.drop 0)) (code:=0x08c308c008bf08ba08b9077708b308b208b10e5508ae0b5e08ab08aa08a908a807670e520e5108a30cf308a208a108a0089f089c089b076108970896088e0e4e0888088608850884088308780876087508720871087008770b54086e073c0b53086b073b0b520b510861086708660865086408630862072707250723085c085b0852084e085a07170855070d070908420848083a084408330840083f06fe06fd06f2082f082d08260b4108190b420b40081b081806b5081306ad06ac080207f9066a067207fc066406130b2607f007eb05d007e70af70af90e270e2607da050f0af004fc04df07cd0cea0ab10ab30aae07cf04c404ba0491049004810480047a047904780477044304420aa10aa00a9f0a9e0435043404190cde040003f40cdc07c00cd90da00cd803cc03cb03bd03ca03c903c803c70a3903ac0cb40cce0cad0c8a037b09e809f40c9003680360035f09e7035b09e409e30c880c8709dc033a07b207b009dd0c820c8103240323032203210320031c031b09d003160c1a02d802d7098602db099a0999099509940c1109810980098b098a02c702c602ba) (by decide +kernel) (by decide +kernel))
def z268 : Cubes := z251.append 193 z252
theorem z268Ok : Cover pMidSix .post 449 z268 :=
  z251Ok.append z252Ok
def z269 : Cubes := z253.append 256 z254
theorem z269Ok : Cover pMidSix .post 512 z269 :=
  z253Ok.append z254Ok
def z270 : Cubes := z255.append 256 z256
theorem z270Ok : Cover pMidSix .post 512 z270 :=
  z255Ok.append z256Ok
def z271 : Cubes := z257.append 140 z258
theorem z271Ok : Cover pMidSix .post 189 z271 :=
  z257Ok.append z258Ok
def z272 : Cubes := z259.append 256 z260
theorem z272Ok : Cover pMidSix .post 272 z272 :=
  z259Ok.append z260Ok
def z273 : Cubes := z261.append 248 z262
theorem z273Ok : Cover pMidSix .post 760 z273 :=
  z261Ok.append z262Ok
def z274 : Cubes := z263.append 260 z264
theorem z274Ok : Cover pMidSix .post 458 z274 :=
  z263Ok.append z264Ok
def z275 : Cubes := z265.append 271 z266
theorem z275Ok : Cover pMidSix .post 411 z275 :=
  z265Ok.append z266Ok
def z276 : Cubes := z268.append 449 z269
theorem z276Ok : Cover pMidSix .post 961 z276 :=
  z268Ok.append z269Ok
def z277 : Cubes := z270.append 512 z271
theorem z277Ok : Cover pMidSix .post 701 z277 :=
  z270Ok.append z271Ok
def z278 : Cubes := z272.append 272 z273
theorem z278Ok : Cover pMidSix .post 1032 z278 :=
  z272Ok.append z273Ok
def z279 : Cubes := z274.append 458 z275
theorem z279Ok : Cover pMidSix .post 869 z279 :=
  z274Ok.append z275Ok
def z280 : Cubes := z276.append 961 z277
theorem z280Ok : Cover pMidSix .post 1662 z280 :=
  z276Ok.append z277Ok
def z281 : Cubes := z278.append 1032 z279
theorem z281Ok : Cover pMidSix .post 1901 z281 :=
  z278Ok.append z279Ok
def z282 : Cubes := z280.append 1662 z281
theorem z282Ok : Cover pMidSix .post 3563 z282 :=
  z280Ok.append z281Ok
def z283 : Cubes := z282.append 3563 z267
theorem z283Ok : Cover pMidSix .post 3770 z283 :=
  z282Ok.append z267Ok
def z284 : Cubes := (q34xInput.drop 140)
theorem z284Ok : Cover pMidSix .post 116 z284 :=
  (q34xDone.slice (a:=140) (m:=116) (by decide +kernel)).cover
def z285 : Cubes := q35xInput
theorem z285Ok : Cover pMidSix .post 256 z285 :=
  q35xDone.cover
def z286 : Cubes := q36xInput
theorem z286Ok : Cover pMidSix .post 256 z286 :=
  q36xDone.cover
def z287 : Cubes := q37xInput
theorem z287Ok : Cover pMidSix .post 256 z287 :=
  q37xDone.cover
def z288 : Cubes := q38xInput
theorem z288Ok : Cover pMidSix .post 256 z288 :=
  q38xDone.cover
def z289 : Cubes := (q39xInput.drop 0)
theorem z289Ok : Cover pMidSix .post 231 z289 :=
  (q39xDone.slice (a:=0) (m:=231) (by decide +kernel)).cover
def z290 : Cubes := (q56xInput.drop 16)
theorem z290Ok : Cover pMidSix .post 240 z290 :=
  (q56xDone.slice (a:=16) (m:=240) (by decide +kernel)).cover
def z291 : Cubes := (q57xInput.drop 0)
theorem z291Ok : Cover pMidSix .post 74 z291 :=
  (q57xDone.slice (a:=0) (m:=74) (by decide +kernel)).cover
def z292 : Cubes := (q76xInput.drop 260)
theorem z292Ok : Cover pMidSix .post 252 z292 :=
  (q76xDone.slice (offset:=260) (m:=252) (by decide +kernel)).apply (z283Ok.routeTo (v:=(q76xLeft.drop 260)) (code:=0x01e901e701e501e001de01dc01da01d801d601d401d201d00ba7066a06670ba50dc201ce086b01cc0ba101c801c301c001bd01bc01ba01b701b301b101af0b9f01ad01ab01a601a401a201a00dbf019e019c019a01980dbd0dbb019501930190018e018c018a0db90db70db50189018601840181017f017d01790177017501730170016e016b0169016601640161015f015d015b06640b9c0b9a06610db10156066001540daf0dad014c014a01470145014201410140013e013d013c013a013901370135013401320130012f012d012b012901270125012401220daa0120011e011c011b01190117011401120111010f010e010c01090107010501030102010000fe00fd00fc00fa0da8065d065a0b940da600f506580da40da200f200ea00e600e400e200e000de00dc00da00d80da006560d9d0d9b00d400ce00c900c600c400c200bf0d970650064f0d910d8f00ba00b800b700b000ab00a900a700a500a300a1009e009c009a00980096009400920090008e0d8d0d8b006d0d890d87006b0d8600690066006400620060005d005b0059005700550053004f004c0b8c0d820d800d7e0d7c0d7a0d770d75004500430041003f0d6e0d6c0d6a07a40036003400310030002f002e002c00290d68002500230d6700200d620d600d5f001900180016001400120010000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z283Ok.routeTo (v:=(q76xRight.drop 260)) (code:=0x01ea01e801e601e101df01dd01db01d901d701d501d301d10ba8066b06680ba60dc301cf0ba301cd0ba201c901c401c101be086801bb01b801b401b201b00dc1085f01ac01a701a501a301a10dc00853019d019b01990dbe0dbc019601940191018f018d018b0dba0db80db6083f0187018501820180017e017a0178017601740171016f016c016a0167016501620160015e015c066c0b9d0ba4082e0db20157015501c20db00dae014d014b0148014601b901b501ae013f01a901a8013b082001380136019f01330131084e012e012c012a012801260843012308420121011f011d0188011a011801150113017c0110017b010d016d0108010601040168010100ff0163015a00fb0da9065e065b0da70b9300f606590da50da300f300eb00e700e500e300e100df00dd00db00d90da106570d9e0d9c00d500cf00ca00c700c500c300c00d9a065100d30d920d9000bb00b900cd00c100be00aa00bd00a600bc00a2009f009d009b00990097009500930091008f0d8e0d8c006e0d8a0d88006c0b8d006a0067006500630061005e005c005a0058005600540050004d0d840d830d810d7f0d7d0d7b0d780d7600460044004200400b8b0d6d0b8a0038003700350032005200490047002d002a0d79002600240d74003e0d6b0d610d69078e00330017001500130011000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z293 : Cubes := q77xInput
theorem z293Ok : Cover pMidSix .post 512 z293 :=
  q77xDone.apply (z283Ok.routeTo (v:=q77xLeft) (code:=0x0e6905a20e68059e059c059a05980596059405920590058e058c058a0588058605840582057e057c0b4b057a06e906e706e50d3e0d3c06df06de06dc06da0570056a0568056505630560055e055b05590556054e054b054605440b3f0540053e053b06d206cd06cb06c90e5e052c0d330526052405220520051f051e051c051a05180516051505130511050b0509050704ff0b290b2704fc04fa04f804f50d300d2e04f304f204f00b2204ee04ed0b2104ea0d2d04e804e606c706c50d2b0d2906c206c10e5a06be06bb04e20d240d220e5904dc0d1e0e5806ba04d704d204d004ce04cc04c604c404c204c004be04bc04ba04af04ad04ab04a904a704a504a304a1049f0b120b100b0e0499049704950b0a0d190d170d15048f048d048b0d130d110d0f0489048704850b010d0d0d0b0d090d070d0504820480047e047c047a04780d020d0004740472046e046c046a06b406b306b20cf80cf604670af20e52045c0456045404520450044d044b0449044704450aef04320430042d042a04270aeb0ae90cf3042504220ae20cef0ced0cea0ce8041f041d041904160adf04130ce50ce30ce00cde0410040e0ad80cd70cd5040a04070ccf0403040103ff03f903f703f50e5006ab0cc606a706a506a40cc30e4c0cc20ac103ee0e4b03eb06a203e80cbf03e103de03dd03dc03da03d803d703d503d403d203d003cd03cb03ca03c603c303c203c00abf0abd03b603b403b003af03ad0cbe0cbc0cb90aaf0aad03aa03a903a703a50aab0cb10caf0cad0cac0caa0ca803a303a10a9e039f0e490ca60ca40ca2039d039b039a039803960394039303920390038e0c91038b0389038703840382037f037d037a0378069a0e450c8a0c880e410698037403700695036d0c840e400366036303600e3f035c035803530351034f034803470345033f033d033a033603340c7a0a49033203300e3d0c710c6b0c690c670c650c5c0a2b032d0e2f032b032903270321031f031c031a03160311030f030d03090307030503030c370691068e0c350c330c300c2e068b06890e2609f10c2b02fa02f802f602f302f102ef02ed02dd02d702d50e210e1f02d002ce09af02ca0e1502c602c309a70e0e02bb02b702b402b202af06830bec0e0c0be806820e0a0680067f0e060be002a402a202a00997029b02980297029502930291028d028c028602830282027f027d027b0e040e020dff027a02770275027302710dfc0dfb026d0df50df40df20df00dee026c0267026509120262025f025d025c025702560252024f06790bbe0de40678090606720bbb0bb90de008ff02450dde0242023f023a02340230022e022c022a0220021e021d021b02190217021502100209020802060ddb0dd90dd70dd50dd3020202010dd10dcf0dcd0dca0dc801fd01f701f401f201ef01eb) (by decide +kernel) (by decide +kernel)) (z283Ok.routeTo (v:=q77xRight) (code:=0x05a405a305a0059f059d059b05990597059505930591058f058d058b0589058705850583057f057d0b4c057b0d4006e806e60d3f0d3d0d3b0d3706dd06db0571056b0569056605640561055f055c055a0557054f054c0547054505420541053f053c06d306ce0d3406ca0567052d05290527052505620521055d0558051d051b05190517055505140512054d050a050805000b2a0b2804fd04fb04f904f60d310d2f04f4053d04f10b2304ef053a04ec04eb0b2004e904e70b1f0b1e0d2c0d2a0d260b1904e506bf06bc04e30d250d2304df04dd0d1f04da0e5704d804d304d104cf04cd04c704c504c304c104bf04bd04bb0b1404ae04ac04aa04a804a604a404a204a00b130b110b0f049a0498049604910d1a0d180d160490048e048c0b020d120d10048a0488048604840d0e0d0c0d0a0d080d0604830481047f047d047b04790d030d0104750473046f046d046b06b50cfa0af70cf90cf7046804650463045d0457045504530451044e044c044a044804460af00aed0431042e042b04280aec0aea0cf40426042304210cf00cee0ceb0ce90420041e041a0417041504140ce60ce40ce10cdf0411040f040c0cd80cd6040b04080cd004040402040003fa03f803f60e540cc70cf50cc506a60af10cc40e4d045b03f0045903ed045803ea03e903e703e203df044f044403db03d9043f03d6043a03d303d103ce03cc043303c703c4042c03c10ae80abe03b703b503b1042403ae0cec0cbd0ce70cb80aae041c041b03a803a603a40ce20cb00cae0cdd0cab0ca9041203a203a0040d0e4a0cd40ca50ca3039e039c0409039903970395040604050391038f0c92038c038a03fb03850383038003f4037b03790e460c8c0c8b0c890c85069903750371036f036e036c036a036703640361035f035d0359035403520350034903b303460340033e033b033703350c7b0c790a4503310e3e0c720c6c0c6a0c680c660c5d032f032e0e30032c032a032803220320031d031b031703120310030e030a0308030603040c380692068f0c360c340c310c2f0e29068a0e2703010c2c02fb02f902f702f402f202f002ee02de02d802d60e220e2002d102cf02cc02cb0e1602c702c402c20e0f02bc02b802b502b302b0068c0e280e0d0be90be602fc0e0806880be30be102a502a302a1029e029c02e809ee029602940292028e02dc0287028402d4028002d3027c0e1e0e030e1d098a027809dd027402720dfd0e1702c50df60e110df30df10def02bd02b90266026402b60260025e02b1025802ae02530250067a0de80de5090a024e06730bbc0bba0de1024802460ddf02430240023b02350231022f022d022b0221021f08e8021c021a021802160211020a08bd02070ddc0dda0dd80dd60dd4088c088b0dd20dd00dce0dcb0dc901fe01f801f501f301f001ec) (by decide +kernel) (by decide +kernel))
def z294 : Cubes := (q78xInput.drop 0)
theorem z294Ok : Cover pMidSix .post 135 z294 :=
  (q78xDone.slice (offset:=0) (m:=135) (by decide +kernel)).apply (z283Ok.routeTo (v:=(q78xLeft.drop 0)) (code:=0x078c078a07860780077e0776063f0770076f076d063c076907670eb5063a0eb4075e075c06300758075507540eae0eac07510ea9074f074e074c0ea40ea20747074606260745062306200e9e0740073f073e0e9c073c061906160613061007360735073307320e9907300e96072f060d060a0b6e0b6d0b6b0602072a07270e9207260e90072305ff0720071e071c071a0e8c0b6705f90e8b0e880b660e850711070f070d070b0e8107090e7f070805ec0b610e7e0e7d0e7c05e605e405e105df05dc0706070506ff0d4806fd06fc06fa0d460e760e740d4505ca0b5a05c805c605c405c305c105bf05bd05bc05ba05b805b605b405b206f406f206ec06eb0d440d430e6d06ea0e6b0e6a05a60b4d) (by decide +kernel) (by decide +kernel)) (z283Ok.routeTo (v:=(q78xRight.drop 0)) (code:=0x078d078b07870781077f0778064007710b88076e063d076a07680eb6063b0638075f075d06310eb1075b0eaf0eb00ead0752062c07500b7d0ea60ea50ea30ea1062806270b7906240621061e07410b760b750e9d061c061a061706140611073b0b7307340b710e9b07310e970b70060e060b0608060606040603072b07280e930b690e910e8f06000721071f071d071b0e8d05fb05fa05f505f405f205f10d4b0b63070e070c0e82070a0e800b6205ed05eb05ea05e905e805e705e505e205e005dd0712071007000e790d470b5d06fb05d305d205ce05cd05cb05c905e305c705c505de05c205c005be05db05bb05b905b705b505b306f506f30e700b5205ad0e6e0d410b4f05aa05a905a705a5) (by decide +kernel) (by decide +kernel))
def z295 : Cubes := (q87xInput.drop 271)
theorem z295Ok : Cover pMidSix .post 241 z295 :=
  (q87xDone.slice (offset:=271) (m:=241) (by decide +kernel)).apply (z283Ok.routeTo (v:=(q87xLeft.drop 271)) (code:=0x0ac403ef03ec03e403e00aba03ac03ab0aa50aa40aa30a970a960a950a920a900a8e0a850a840a83038d0a810a7f0a7d0a7a038803860381037e037c0a740a7203770a6d03760e420a6a0373036b036903650362034403430a610a4d0a3e0e360e350e340e330e320e310a2f0a2e0a190a180a170a140a120a100a080326032503240323031e09fd03190318031503140313030c030b09f809f60302030002ff02fe02fd0e250e2409f009ef0e2302e209e709de09c209c109b109b002c902c802c102c002bf09a502be02ba09a1099d02ac099b02ab02aa02a902a802a6029f029d029a02990e010e000dfe098b098902790972096f096e096d095c0940093e093c093b092509240923026b026a0269091502680263025b025a0259025502540251090f090d090b0de60de30908024d024c09020bb80bb7024708fe0244024108fa08f902330ddd08f108ea08e9022308c4020d08bf08be020408940892088f088d01ff01fc01fb01fa087901ed01e401e301e2087608720baa0871086f086e01cb01ca01c601bf086208610856085501720838083508340159082c082b0b9801580152014901440143010b010a080600f800f100f000ec07f70d9807f307f007ef07ed0d950d9307dd07da07b207b007ae005f07a507a20d660d63079607930791) (by decide +kernel) (by decide +kernel)) (z283Ok.routeTo (v:=(q87xRight.drop 271)) (code:=0x06a80ac006a30ac60ac203c503bf03be0ab20ab10ab00aa10aa00a9f0a930a910a8f0a8d0a8c0a8b0a820e480a870a860a7b0a800a7e0a790a760e4706a106a00a6e069d0a70069c069b06960e440e430a690a6803570356034e0a600a3f0e3c0e3b0e3a0e390e380e370a3c0a3b0a320a310a300a150a130a110a160a0f0e2e0a0c0a0b0a020a070a040a0309ff0e2c0e2b09fb09fa0694069009f709f509f40c2d09f302ec02eb02ea02e902e402e302db02cd09ce09cd09c009bf09ae0e1809a909a60e130e120e100e14068606840e090681099f099a0e070e0b099c099809990be50be4028b028a028902880281027e02700276026f026e09700941093f093d095b093a0939093809220dfa0df90df80df7091c09110ded0dec09100deb0dea0de9090e090c067e067c067b0674090409030677067609070675090509000238023702360229022802260225022402130212020f020e020508a608a50890088e088908860dcc0dc70dc6087c087b0dc50dc406710873066e066f087508740669086d08690ba0086501b6085d01aa0db40db30666083606620833083206630830082a0b970dac0dab08140813065c08010804080307fd06550d990653065207f107ee0d960d94064e07db07b30d8507af064d07a607a3079b0d64079707940792) (by decide +kernel) (by decide +kernel))
def z296 : Cubes := (q88xInput.drop 0)
theorem z296Ok : Cover pMidSix .post 109 z296 :=
  (q88xDone.slice (offset:=0) (m:=109) (by decide +kernel)).apply (z283Ok.routeTo (v:=(q88xLeft.drop 0)) (code:=0x064a0eb80eb70eb30eb20ea70ea00e9f0e9a0e98060c06090b6a0e9405f805f705f60e8a0e890e870e8605f005ef0b640e840e8305ee05da05d805d70e7805d60e7705d105d005cf0e750e7305b10b580b5705b00b5505af05ac0e6c05ab0b5005a805a10577057505740b470b450572056f0b3a0e6405380e620e61053505340b32053305320b310530052f052b05280b1d0b1a0b1604e404e104e004de04db04d904d604d504d404770476047104700afb0afa04690466046404620460045f045e0e510adb0ad70ad50ad30ad003fe03fd03fc0aca03f203f1) (by decide +kernel) (by decide +kernel)) (z283Ok.routeTo (v:=(q88xRight.drop 0)) (code:=0x078507790777076307620eaa074b074a073d07370b6f0e95072c07290b6805fc0e8e072507240719071807130b65071707160715071407070b5e0e7b07040e7a07030b6005d90b5f06fe06f80b5906f606f70b5606ed0b540e7206ef0e7106ee0e6f0b4e0e670b490b4806e206e105760b4a06d906d40e6506d606d505360b3306cc0b380b3706d005390e630b340e6006c806c606c006bd0b1c0b1b0e5b0b180b170d280d270b150afe0aff0afc0e5506b906b80af90e530af606b10cfe0cfd0af5042f0ae00ada0ad60ad40ad20acf0ad10ace06ac0e4f0e4e) (by decide +kernel) (by decide +kernel))
def z297 : Cubes := (q97xInput.drop 207)
theorem z297Ok : Cover pMidSix .post 305 z297 :=
  (q97xDone.slice (offset:=207) (m:=305) (by decide +kernel)).apply (z283Ok.routeTo (v:=(q97xLeft.drop 207)) (code:=0x0bfa0bf90bf809b309b209ab09aa09a80bf40bf30bf20bf109a309a20bee0bed0be702ad0e050be202a7028f099309920991098809840983098209810980097f097809770976097509740bdb0bda0bd90bd80bd60bd509670966096509610960095f095d09570956095509510950094f094e094d094c0bcc09450bcb0bca0944094309420bc90bc80bc70bc609340933093209310930092f092b092a092809270926091f091b091a09190bc20bc10bc009160914091302610de70bbd024b024a0249023e023d023c023208f508f408f308f208ec08eb022208e108e008df08db08da08d908d508d408d308cf08ce08cd08cc08cb08ca0bb10bb00baf020c08c308c208c108b908b808b708b608b508b408ad08ac08ab08a808a70bac08a408a3020308a0089f089e089d089c0897089608950888088508810880087f087d0200087801f901f6087701f101ee0ba9087001c701c50866085e085c085b085a08570851084f084b084a01920846084508440840083d083a083901830837082f0b9908280153082601510150014f014e08220821081d081c08180817081501160811080b080a08090808080200f900f700f400ef00ee00ed00e900e80d9f07f800d700d600d200d100d000cc00cb00c807f200b607e600b500b400b300b200b100af00ae00ad00ac00a800a400a0008d008c008b008a0089008800870086008500840083008200810080007f007e007d007c007b007a00790078007700760075007400730072007107ba007007b7006f07b507b400680051004e004b004a004807a7003d003c003b003a0039002b079d0028002700220021001f001e001d001c001b001a) (by decide +kernel) (by decide +kernel)) (z283Ok.routeTo (v:=(q97xRight.drop 207)) (code:=0x0bff0bfe0bfd09b609b409ad09ac09b50bf70e190bf60bf50bf009a40bef0687068509a00beb0bea099e0290099609950994028509900987098f0986098e0985098d097e097d098c097c0bdf0bde0bdd0bdc0bd70971096c096b0969097b097a097909730bd4096a09680964096309540953096209520bd3095e0bd20bd1094b094909470bd00bcf0bce0bcd095a09370959093609580935092e092d094a09480946092c091e091d09290bc50bc40bc309170921092009180bbf067d090909010de20bb60bb508fd023908fc08f708fb08f608f808f0022708e708e508e308ef08ee08ed08e608e408e208de08d208dd08dc08d108d00bb40bb30bb2021408c908c708c608d808bc08d708bb08d608ba08b308b108b008c808c50bae0bad08c0020b08a208a108b208af08ae08aa08a9089a088a0887089b0899089808930891087a088408830882087e0bab0670066d086c086a0867086008640b9e08630859085208580854084d0197085008480847084c0849083c083b0841083e06650b9b08310827082d0b960b950829082508240823081f081e081b081a0819081208160810080d065f080c080f08070805080e080007ff07fe07fc07fb07fa07f90b920b910b900b8f0b8e07f607f507f4065407ec07ea07e807eb07e907e707e507e407e207e307e107e007df07de07dc07d907d707d507d807d607d407d307d007d207cf07d107ce07cd07cc07cb07ca07c907c807c707c607c507c407c107c307c207c007bf07be07bd07bc07bb07b907b807b607b107ad07ac07ab07aa07a907a80d730d720d710d700d6f07a107a0079f079e079c079a079907980d6507950790078f) (by decide +kernel) (by decide +kernel))
def z298 : Cubes := (q98xInput.drop 0)
theorem z298Ok : Cover pMidSix .post 331 z298 :=
  (q98xDone.slice (offset:=0) (m:=331) (by decide +kernel)).apply (z283Ok.routeTo (v:=(q98xLeft.drop 0)) (code:=0x064c064b06480eb9064706460d5e0d5d0645064406430d5c0d5b06420641063e0d580b8606390b8506370d570b830635063406330632062f0b800eab062e062d0b7f062b06290ea80b7c062506220b78061f061d0d530d52061b061806150612060f0b720d510d5006070605060105fe05fd0d4c05f305d50b5c05d40b5b05cc05ae0b510d42057905780d380e660573056e056d056c0b440b430b420b410b400b3e0b3d0b3c0b3b0d360d3505370e5f0531052e052a05230b2f0b2e0b2d0b2c0b2b0b260b250e5d0e5c0d3204f70b240d210d2004b904b804b704b60d1d0d1c0d1b0e560b0d0b0c0b090b080b070b060b050b040b030d140afd0cff0cfc0cfb0af30461045a043e043d043c043b0ae70ae60ae50ae40ae30cf20cf10ae10ade0cda0cd90cd30cd20cd10acd0ccb0cca0acc0cc90cc803f30cc10cc00ac303e603e503e30abb0ab903b20ab70ab60ab50ab40ab30cbb0cba0aac0aa60cb50cb40cb30cb20a9a0a940ca10ca00a8a0c9f0a890a880c990c980c970c960c950c930a770c8e0c8d0a750a6f0c870c860a6b03720368035e034203410a620a5f0a5e0a5d033c0a570a560a550a540a530a520c800c7f0c7e0c7d0a4f0a4e0a470a460a410a400c700c6f0c6e0c6d0c640a3d0a390a380a370c630c620c610c600c5f0c5e0a2a0a290a280a220a210a200a1f0a1e0a1d0a1b0a1a0c570c560c550c540a0a0a090a060a050c4a0c490c480c470c460c4509fe0c3f0c3e0c3d0e2a09fc09f90c3c0c3b0c3a0c390c320c2a02f50c2909ed02e109e909e809e502d209e209e10c1e0c1d0c1c0c1b0c1a0c190c180c170c160c150c140c1309da09d909d809d709d209d109d009cf0c0d0c0c0c0b0e1c0c0a0c050e1a0c040c030c0209c809c709c409c309be09bd09ba09b909b809b70bfc0bfb) (by decide +kernel) (by decide +kernel)) (z283Ok.routeTo (v:=(q98xRight.drop 0)) (code:=0x078907880784078306490782077d077c077b077a0b8907750774077307720d5a076c076b0b8707660d59076507640761076006360b840b82075a075907570b8107560b7e062a0753074d07490b7b07480b7a0d560744074307420b770d550d540b74073a073907380d4f0d4e0b6c072e072d07220d4d0d4a07020d49070106f90b5306f106f00581058006e406e306e00d3a0d390b4605540553055205510550054a05490548054306d806d70b3906d106cf0b360b350b300510050f050e050d050c05060505050405030502050104fe06c406c304cb04ca04c904c804b504b404b304b204b104b0049e049d049c049b0494049304920b0b0b000d0406b706b60af806b00af40443044204410440043904380437043604350aee0434042904180add0adc0ad90cdc0cdb0cce0ccd0ccc06af06ae06ad0acb06aa06a90ac90ac80ac70ac503cf03c903c803bd03bc03bb03ba03b90abc03b80ab80aaa0aa90aa80cb70cb60aa70aa20a9d0a9c0a9b0ca70a990a980c9e0c9d0c9c0c9b0c9a0c940a7c0c900c8f0a78069f0a73069e0a7106970a6c0a67035b035a0355034d034c034b034a0a660a5c0a650a5a0a640a580c830c820c810a510a630a50033903380a5b0a590c7c0a4c0a4b0a4a0a4803330a440a430a420c780c770c760c750c740c730a3a0a2d0a2c0a360a270a350a260a340a250a330a1c0c5b0c5a0c590c580a240a230a0e0a0d0c530c520c510c500c4f0c4e0a010c4d0e2d0c4c0c4b0a000c440c430c420c410c400693068d09f202e702e602e502e002df02da02d909ec09eb0c280c270c260c250c240c230c220c2109ea0c200c1f09e609e409dc09e309db09e009d609df09d50c120c110c100c0f0c0e0e1b0c090c080c070c0609cc09ca09d409d309cb09c909c609c509bc09bb0c010c00) (by decide +kernel) (by decide +kernel))
def z299 : Cubes := z284.append 116 z285
theorem z299Ok : Cover pMidSix .post 372 z299 :=
  z284Ok.append z285Ok
def z300 : Cubes := z286.append 256 z287
theorem z300Ok : Cover pMidSix .post 512 z300 :=
  z286Ok.append z287Ok
def z301 : Cubes := z288.append 256 z289
theorem z301Ok : Cover pMidSix .post 487 z301 :=
  z288Ok.append z289Ok
def z302 : Cubes := z290.append 240 z291
theorem z302Ok : Cover pMidSix .post 314 z302 :=
  z290Ok.append z291Ok
def z303 : Cubes := z292.append 252 z293
theorem z303Ok : Cover pMidSix .post 764 z303 :=
  z292Ok.append z293Ok
def z304 : Cubes := z294.append 135 z295
theorem z304Ok : Cover pMidSix .post 376 z304 :=
  z294Ok.append z295Ok
def z305 : Cubes := z296.append 109 z297
theorem z305Ok : Cover pMidSix .post 414 z305 :=
  z296Ok.append z297Ok
def z306 : Cubes := z299.append 372 z300
theorem z306Ok : Cover pMidSix .post 884 z306 :=
  z299Ok.append z300Ok
def z307 : Cubes := z301.append 487 z302
theorem z307Ok : Cover pMidSix .post 801 z307 :=
  z301Ok.append z302Ok
def z308 : Cubes := z303.append 764 z304
theorem z308Ok : Cover pMidSix .post 1140 z308 :=
  z303Ok.append z304Ok
def z309 : Cubes := z305.append 414 z298
theorem z309Ok : Cover pMidSix .post 745 z309 :=
  z305Ok.append z298Ok
def z310 : Cubes := z306.append 884 z307
theorem z310Ok : Cover pMidSix .post 1685 z310 :=
  z306Ok.append z307Ok
def z311 : Cubes := z308.append 1140 z309
theorem z311Ok : Cover pMidSix .post 1885 z311 :=
  z308Ok.append z309Ok
def z312 : Cubes := z310.append 1685 z311
theorem z312Ok : Cover pMidSix .post 3570 z312 :=
  z310Ok.append z311Ok
def z313 : Cubes := (q39xInput.drop 231)
theorem z313Ok : Cover pMidSix .post 25 z313 :=
  (q39xDone.slice (a:=231) (m:=25) (by decide +kernel)).cover
def z314 : Cubes := q40xInput
theorem z314Ok : Cover pMidSix .post 256 z314 :=
  q40xDone.cover
def z315 : Cubes := q41xInput
theorem z315Ok : Cover pMidSix .post 256 z315 :=
  q41xDone.cover
def z316 : Cubes := q42xInput
theorem z316Ok : Cover pMidSix .post 256 z316 :=
  q42xDone.cover
def z317 : Cubes := (q43xInput.drop 0)
theorem z317Ok : Cover pMidSix .post 213 z317 :=
  (q43xDone.slice (a:=0) (m:=213) (by decide +kernel)).cover
def z318 : Cubes := (q57xInput.drop 74)
theorem z318Ok : Cover pMidSix .post 182 z318 :=
  (q57xDone.slice (a:=74) (m:=182) (by decide +kernel)).cover
def z319 : Cubes := (q58xInput.drop 0)
theorem z319Ok : Cover pMidSix .post 67 z319 :=
  (q58xDone.slice (a:=0) (m:=67) (by decide +kernel)).cover
def z320 : Cubes := (q78xInput.drop 135)
theorem z320Ok : Cover pMidSix .post 377 z320 :=
  (q78xDone.slice (offset:=135) (m:=377) (by decide +kernel)).apply (z312Ok.routeTo (v:=(q78xLeft.drop 135)) (code:=0x02d60af30d370d350d330d3202d302d102d00d300d2f02cb02ca02c802c302c105aa05a40d2b059f02b802b002ae02a602a402a0029a02980d180d160d120d0e0d0c0d0a0ad80ad60ad40d050d030d010cf40cf20ac90ac70cec0cea0ce80ce50ce3029502930ac30ac10ce10cdf0cdd028a02880284059a05940ab7027b02760272026b02650ab50ab30cd90cd50ccf0ccd0ccb0cc90cc60aaf0cbb0cb90cb60cb40ca70ca50aa90c9d0c9b0aa50c9a025e025902570250024e0c970c96058c0588024802440a960240023e02390238023402330230022f022d022b0a940a920a910c810c7f0a8f0c7d0a8d0c6b0c680c630c610c510c4f0a820a800a7f0a7b0a790a7702240221021a021802160a740c4905810a6d057e020f0c44020b020701ff01fd01fb01f801f201f001ee01ec0a6401e901e70c2a0a600a5d0c180a550a530a520a4f01e201db01d901d701d501d301d101cf01cd057c0c0001c001bd01b801b30a4301b001ac0a4101aa0a3f01a301a1019e019c0199019701940192057505710a390be2018e018c056f0a36018b0a34018601840180017e017d01790177017601740173072d0171016e016d016a01690167016501640162015f0a32015c0159015701520150014e014d014b014901480146014401430141013f013701350131012f012c012a01270700012501230121011f011d011a011901180116011501130111010f010e010c01080104010100ff00fd00fb00f900f700f500f305660bc600f100ef0bc40a2b00ed00ea00e800e100dd00db00d900d7056105600a2500d100cf00cd00cc00ca00c800c700c500c200bf00bc00b900b600b500b200af00ad00ab055d00a800a600a400a200a0009e009c009a00980096009400920090008e008c008a0088008606d406d20084008206d106d0007e007c007a00770071006d006a0060005e005c005a06bd06bb06b906b70b850b83004b0047004500440042003f003e06ac003c003a0b7e003900370a1c0035003400320b79001c00180017069e00150012000d000b00060000) (by decide +kernel) (by decide +kernel)) (z312Ok.routeTo (v:=(q78xRight.drop 135)) (code:=0x030d0af40b0e0d360d340d5a02d402d203060aed0aeb02cc030002c902c402c205ab05a50d2c05a002b902b102af02a702a502a1029b02990d190d170d130d0f0d0d0d0b0ad90ad70ad50d060d040d020cf50cf30aca0ac80ced0ceb0ce90ce60ce4029602940ac40ac20ac00ce00cde028b02890285059b05950ab8027c02770273026c02660ab60ab40ab20cd60cd00cce0ccc0cca0cc70cc50cbc0cba0cb70cb50ca80ca60aaa0c9e0c9c0aa60aa4025f025a02580251024f0cdc0cdb058d0589027102450a970241026a023a02640235026002310806022e022c0a950a930cc80cb80c800c7e0cb30c7c0ca40c690c640c620c980c500a830a810aa30a7c0a7a0a7802530252021b021902170c4a0a7305820a6e057f02100c45020c0208020001fe01fc01f901f301f101ef01ed0a6501ea01e80c2b0c290a5e0c190a560a540c010a5001e301dc01da01d801d601d401d201d001ce057d0a4c01c101be01b901b40a4401b101ad0a4201ab0a4001a401a2019f019d019a019801950193057605780be70be301c4018d05700a4501c20a3501bc01850181017f01b7017a01780733017501af072e0172016f01a9016b01a80168016601a7016301600a33015d015a015801a00151014f019b014c014a0196014701450191014201400138013601320130012d012b0730072f0126012401220729011e011b072107200117071b01140112011006fa010d010901050102010000fe00fc00fa00f800f600f405670bc700f200f00bc50bc300ee00eb00e900e200de00dc00da00d8056205650a2600e600d000ce00e300cb00c900df00c600c300c000d600ba00b700d500b300b000ae00ac055e00a900a700a500a300a1009f009d009b00990097009500930091008f008d008b0089008706d70b8e0085008300b10a22007f007d007b00780072006e006b0061005f005d005b06be06bc06ba06b80b860b84004c0048006600640043004006ae06ad003d005906aa0054003806a7003606a600330b820046001906a80b7d00160013000e000c00070001) (by decide +kernel) (by decide +kernel))
def z321 : Cubes := (q79xInput.drop 0)
theorem z321Ok : Cover pMidSix .post 284 z321 :=
  (q79xDone.slice (offset:=0) (m:=284) (by decide +kernel)).apply (z312Ok.routeTo (v:=(q79xLeft.drop 0)) (code:=0x05590693069106900556068706850dec054d054b068306810b73067c0543053f06750670066f0535066a0b7106650dd9065f065d0658065506530dd30525064706420b6e05200516051405120510050e050c050a063d063609ed0dc4050104ff04fc04fa062d062b06270624062209df04f104ee04eb04e904e704e504e304e104df04dd04db04d906190615060f0b6504d004cd04c804c604c404c204ba04b804b604b404b204b004ae04ac04aa04a8049704950490048e04880486060005fd05f905f6047704740471046d046b0469046704620460045a04590456045405e505e20444043f043d043b0436043404320430042e042c0427042504230421041f041d041b0419097b04160412040a04050403040103ff03fa03f803f403f203ef03eb03e903e60da50da30da003e303e103de03db096003d805d50d9c05cd03d303cc03ca03c803c503c303c103bd03bb03b703b503b303b203b003ae03ab03aa03a803a60d950d930d9103a503a303a10d900d8e0d8c09440d8a039f039e03990397039305c405c00d880b23038703830381037b037803760373036f036d036b036503630361035f035d035b03590d820d800d7e0d7c0d7a0356035403520d780d760350034e034c0d75034803460d7403420340033b0d7205b60b160331032d032a0326031b03180d690d670d64031503130d600311030f0d5e030b0d5b030405b40d5705b00d5405ac02f602f202ef02ec02ea02e802e702e502e302e102df02dc0d4f0b030d4c0d4a0d480d460d440d420d400d3c0d3a) (by decide +kernel) (by decide +kernel)) (z312Ok.routeTo (v:=(q79xRight.drop 0)) (code:=0x055a06940a170a1605570a1306860ded054e054c068406820b7405460547054006760671067a0536066b0b7206660dda06600664065906560654052f0526064806430b6f05210517051505130511050f050d050b063e0637050709ec0502050004fd04fb0634062c06280625062304f604f2050304fe04ea04e804e604f904e204f804de04dc04da061a061606100b6604d104ce04c904c704c504c304bb04b904b704b504b304b104af04ad04ab04a9049804960491048f048904870601060506040603047804990494048d046c046a046804630461045b04850457045505e605e304450440043e043c0437043504330431042f042d04280426042404220420041e041c041a041804170413040b040604040402040003fb03f903f503f303f003ec03ea03e70da60da40da103e403e203df03dc03da03d905db0d9d05ce040703cd03cb03c903fe03c403f703be03bc03f103b603b403ee03b103af03ac03e803a903a70da20d940d9203e503a403a20d9f0d8f0d8d03e00d9e03a003dd039a0398039405c505c10d890b24038803840382037c0379037703740370036e036c0366036403620360035e035c035a0d830d810d7f0d7d0d7b0357035503530d790d770351034f034d0b20034903470b1e03430341033c0d7305b70b170332032e032b0327031c03190d6a0d680d65031603140d61031203100d5f030c0d5c030505ba0d5805b10d5505ad032f02f30325031d02eb02e9031a02e602e402e202e003170d660b140d630d4b0d490d470d620d430d410d3d0d5d) (by decide +kernel) (by decide +kernel))
def z322 : Cubes := (q88xInput.drop 109)
theorem z322Ok : Cover pMidSix .post 403 z322 :=
  (q88xDone.slice (offset:=109) (m:=403) (by decide +kernel)).apply (z312Ok.routeTo (v:=(q88xLeft.drop 109)) (code:=0x086b0d3b0d390d3802d508680866086402cf085f02ce0d2e02c702c602c50d2a0ae4084c084b0d2702b4084808440ade0add0d260d2508410d240d230d220d210d20083f0d1e0d1c0d1a0d140d090d080d0708300cff0cfe0cfc0cfa0cf80cf60297082c0cef0cee0292029108280ce2028f028e028d0824028c02870286082002830282081a0abc0ab908140cda027a02740810080e0cd80ab10cd7080b0cd40cd308070cd20cd10cc30cc10cbf0cbd0cae0cad0cac0cab08040ca10ca00c9f08030c99025d025c07fe02560255025407fa0a9f0c940c930c9207ef0242023d023c07e907e707e60c9107e507dd07dc07db07da0c8d0a9007d60c8b0c890c870c850c840c820c740c730c720c710c700c6d0c6a0c5f0c5d0c5b07d40c5a0c590c580c570c560c540c5307cf0c4e07cd0c4d0c4c0228022707c707c607c4022302220220021f021e021d021c07bf07ba0c470c4602130c43020602010a680a670a660c4207b107ae0c400c3e0c3c0a630a620a610c3b07ab0c340c330c320c310c2f0c2e0a5f0c280c230c210c1f0c1e0c1d0c1c0c1b07a20c1a0c170a5c0c1607a0079e0c0e079c0c0d079b079a0799079807970c060c050c040c030c020791078e01e40789078807870786078501e101e001df01de01dd0bff0bfe01c801c701c601c301bf077707760775077207710770076f076e076b0bf9076a0bf70769076807660bf307620bf2075d075c075b0bf10bec0beb0bea0757075407530be9074c074b074a074901a601a50748074707420be60be5073d0be00188018707380736073507340bde0731072807270bdb0bda0726072507240bd8071c071a07190bd70714070f015e015b015601550154070e070d0153070c07090bd50bd30bd10bd00bce0bcd0bcc0134012906fe011c06fc01070106010306f906f806f706f600ec06f300e506f000e006ee06ed06ec06ea00d40bbb0bba0bb906e60bb60bb406e30bb200be06dd06db06da00b406d80bb000aa0bac0bab0baa0ba80ba60ba40ba00b9f0b9e0b9a0b980b970b940b9306d60b900b8f06d30080006806c906c80b8b06c306c20b8806c006bf0057005500490b800b7f06a9001f001d001a0011069800080002) (by decide +kernel) (by decide +kernel)) (z312Ok.routeTo (v:=(q88xRight.drop 109)) (code:=0x08720d3f08710d3e086a0869086708650862086108600d31085d02cd085b0d2d05a805a308580d28084f02b502a302ad02ac02ab02aa02a908450843029f029e029d029c0d1f0d1d0d1b0d150d110d10083808310d00082f0cfd0cfb0cf90cf7082e082d0cf10cf00829082b082a0ce70ac6082708260825082302900abf0abe08220821059d059c081d0599081608130275026f026e0269026802670263080a02620261080908080cc40cc20cc00cbe0cb20cb10cb00caf08050caa0ca90ca30ca207ff080208010800025b07fd07fc07fb058e059205910c95058b0a9c07ed0a9907ea07e80237023b02360c900c8f0c8e07e307e00232022a0c8c0c8a0c880c8607d50c830c7b0c7a0c790c780c770c760c750c600c5e0c5c0c6f0c6e0c6c0c670c660c6507d107d00c5207ce07d307d20c5507cc07cb07ca07c90c4b022907c8022607c5022507c307c2058605840c4807b90a6b07b607b407b3020502040203020201fa01f70c410c3f0c3d07af01f601f501f407ac0c3a0c390c380c370c360c3507a901eb0c240c220c200c300c2d0c2c0c270c260c2507a407a301e60c10079f0c0f079d07a10c150c140c130c120c110c0c0c0b0c0a0c090c080c07079607950794079307920790078f01e5078d078c078b078a057b07800bfd0781077b0a46077a077801bb01ba01b60bfc0774077301b501b20bfa0bf80bfb076d076c01ae0bf4076307670bf6076507640bf50bf00bef0bee075a075907580bed07560755075207510750074f074e074d0be80573073e0be40be1073f073a01820737017c017b0bdf07320170016c0bdd0bdc072c072b072a07230722071f071e0bd9071d071807170161071607150713071207110710056d0bd607080bd40bd2056b0bcf070507040702070106ff012006fd06fb010b010a056905680bc90bc806f40bc206f206f106ef0bbf0564056306eb06e70bbe0bbd0bbc0bb80bb70bb506e50bb306e10bb106de06dc00b806d9055f055c0baf0bae0bad0ba90ba70ba50ba30ba20ba10b9d0b9c0b9b0b990b960b950b920b9106d50081055b06ca00670b8c06c40b8a0b8906c10b870058005606b00b8106ab003b0020001e001b0014069a06960003) (by decide +kernel) (by decide +kernel))
def z323 : Cubes := (q89xInput.drop 0)
theorem z323Ok : Cover pMidSix .post 200 z323 :=
  (q89xDone.slice (offset:=0) (m:=200) (by decide +kernel)).apply (z312Ok.routeTo (v:=(q89xLeft.drop 0)) (code:=0x055805550554055305500def0dee0a14054f054a0de7054905480de60de505450de40de30544054205410a100a0f0a0d0a0c0a0b053e0ddd053d053c053a0539053805370ddb0a060dd80dd70533053205310a040dd50530052e0dd20dd1052c0dce052a05290528052709fc09f909f809f60dcc09f50dc9051d051c051b05190518050605050dbf09e509e209e104f40dbc04ec04e009d604d204cc04be04bd04bc0b5c09c509c209c109bf04a3049f049d049c049a09b10db60db5048409ad047f047e0db2047a04730b4e099c0db109990db00daf09930b450991044c044804460441041504140b3f097309710da90da80da7040f096f040e040d04080b38095e0d9a0d990d9709590b2e0d96039d039c039b0396039509320b2d0b2809290927038e03890386037f091b0d870d860d850d840916034b034a08f103450344033f08eb033e033d08e608e20d6f033508df08dd08cb08c508c1030e08b60309030803070303030202ff08ae0d520d510d50089e02f5089108900d4e0d4d08880b020b01087f087d087c02d7086d086c) (by decide +kernel) (by decide +kernel)) (z312Ok.routeTo (v:=(q89xRight.drop 0)) (code:=0x06920df10df00a15068f068a06890688068b0deb0dea0de90de80680067f0a12067e067d067b0a110de2067906780674067306720a0a0de0066e066d0a090ddf0dde053b0669066c0ddc0a0706670a050dd606630662065e0a03065c065b0a010dd409ff052d09fe0dd00651064f064e064b064a064909fb09f40dcb0dca09f20dc806390dc206320631062f062e09e409e30dbb04e4061c09cf0db704c104c004bf060d060c0607060609c609c409c809be04a209c005fa05f805f709b409b00db40db305f309ae09ac05f105f005eb05ea05ef05ee099b05e909950b4a0997099009920dae0dad05de05dd097a0dac0dab05da0daa097209770b420b3e05d805d705d105cf0d9b095f05d40d9809430d8b093e093a093805cc05cb093405ca09330925092a09280923037d091d036a03690368037508fe08fd08fb08f408f208f00b2108ec0b1f05bf05b80d710b1b0330032808d108c608c208bb08ba030a08b308b408b208b008af0d590d5608a70d5308ab08a502de02dd088f02d902d8089902db0880087e0d45087508740873) (by decide +kernel) (by decide +kernel))
def z324 : Cubes := (q98xInput.drop 331)
theorem z324Ok : Cover pMidSix .post 181 z324 :=
  (q98xDone.slice (offset:=331) (m:=181) (by decide +kernel)).apply (z312Ok.routeTo (v:=(q98xLeft.drop 331)) (code:=0x02ba02b702b602b302b2084908420adc0840083a08390837083408330ad30ad208320ace0acd0acc0ac5081e081c081b08180281081702800811027e027d02790278080f080d0ab00aac0aab0aa70aa207f50a9e07f30a9b07f10a9a07f0024d024c024b024a0249024702460243023f07e107d907d807d70a8c0a870a860a850a840a7d07be0a7207bd0a710a7007bb0a6f0215021402120211020e020d020a020907b007aa07a707a50a590a580a510a4d0784077d0a4801cc01cb0a47077c01ca01c901c5075f075e0a3e07460a3b0a3a0a38019007410740018f018a01890183070b070a0a30013e013d013c013b013a01390133012e012806f500e700e40a290a2700d300d200c400c100bd00bb0a23007900760075007400730070006f006c00690065006300620053005200510050004f004e004d004a004100310030002f002e002d002c002b002a0029002800270026002500240023002200210010000f000a000900050004) (by decide +kernel) (by decide +kernel)) (z312Ok.routeTo (v:=(q98xRight.drop 331)) (code:=0x0ae1084d0ae0084a02bc02a802a208470846083e083d0adb083c083b0ada083608350ad10ad00acf0acb059e081f0abd05980597059608190abb08150aba027f08120270026d080c0aae0aad0aa80593059007f9058f07f807f707f60aa107f40aa007f2058a0a9d07ec0a9807ee07eb07e407e207df07de0a8e0a8b0a8a0a890a880a7e0587058507c105830a760a7507c007bc058007b80a6c07b70a6a07b50a6907b207ad07a807a60a5b0a5a0a570a4e0a4b0783057a078205790a4a0a49077f077e077907610760057705740a3d074507440a3c074305720a37073c073b0739056e056c0a3107070706056a07030a2f0a2e0a2d0bcb0bca0a2c0bc10bc00a2a0a2806e906e806e406e206e006df0a2406cf0b8d06ce0a210a2006cd06cc06cb0a1f06c606c706c506b606b50a1e06b406b30a1d06b206b106af06a50a1b06a40b7c0b7b06a30a1a0b7a0a190a180b780b770b7606a106a006a2069f069d069c069b069906970695) (by decide +kernel) (by decide +kernel))
def z325 : Cubes := (q99xInput.drop 0)
theorem z325Ok : Cover pMidSix .post 340 z325 :=
  (q99xDone.slice (offset:=0) (m:=340) (by decide +kernel)).apply (z312Ok.routeTo (v:=(q99xLeft.drop 0)) (code:=0x0b75055205510de10a0805340a000dcf0b70052b09fd09fa052409f705230522051f051e051a09f009ee0dc6050905080dc509eb0dc309e90dc10b6d050409e70b6c04f709e00b6b04f509de0dbd04f309db04f004ef04ed0b6909da09d809d70dba09d10db804d804d704d604d509cd0b6704d409cc0b640b6309ca0b620b6104cf04cb04ca09c90b600b5e09c704a604a409bc04a104a0049e049b09bb09ba09b909b809b709b60b5909b309b20b560b5504830b54048204810b50047d047c09ab047904760475047209a909a809a709a609a509a409a209a109a0099f099e099d0b4d0b4c0b4b09960b48045204510450044e044d044b098e044a0449044704430442098d098c098b098709860985098409830982097e097d097c0978097609750b41097404110410040c0409096c096b096a0969096809670963096209610b3b0b3a0b390b34095d095b03d703d6095703d503d403d203d103d003cf03ce03c703c00954095309520951094e094d094c094b094a0949094209410940093f09390937093503920b2c092f0b2a092c03910b270b2509240390038f038d038c038b038a0921038503800920091e091a0919091809170915091209110910090809070906090509040903090208f808f708f608f308ef08ee08ed08e90b1c08e808e708e50b190d70033a03390338033703360334033308de08dc08d908d808d70d6e0d6d0d6c0d6b08d508d408ce08cd08cc08ca08c908c308be08bd0b1208b908b808b70b0f08b50b0c030108ad08a90b090b0802fe0b0708a208a10b0502fd02fc02fb02fa02f902f802f702f402f1089c089b089a089608950894088a088908870886088508840878087708760afd0afc0afb0870086f086e0af70af60af508630af0085e085c085a085908560ae70ae60ae50852085108500ae202c00adf02bf02be02bd02bb) (by decide +kernel) (by decide +kernel)) (z312Ok.routeTo (v:=(q99xRight.drop 0)) (code:=0x068e068d068c06770a0e066806610a02065a065706520650064d064c0dcd06460645064409f306410640063f063c063b063a09f106380dc709ef063509ea0633063009e8062a06290dc009e6062606210dbe09dc0b6a09dd0620061f061e061d06180617061b09d409d309d20db909d0060e0b6809d90614061309d50612061109ce04d309cb060b060a060906080b5f0b5d09c304a70b5b04a509bd04930492048c048b048a060209b505ff05fe05fc05fb0b5a05f50b580b5705f40b530b520b5109af047b09aa04800470046f046e046604650464045f045e045d045c09a3045805f205ed05ec05e805e70b4f09980b490b470b46099a05e404530994044f098f0b44043a04390438042b042a0429098a0989098809810980097f05df05e105e0097905dc0b430b400b3d097003fd03fc096e096d03f603ed09660965096405d90b3c05d605d305d205d00b330b32095c0b310b30095a0b2f0b370b360b35095803c603c20956095503bf03ba03b903b803ad0950094f0948094709460945093d093c093b093605c905c805c305c20931093005c705c6092b0b290b260926092e0b2b092d0b220922037e037a03720371091f091c0367035809140913090f090e090d090c090b090a09090901090008ff08fc08fa08f908f508ea05be05bd05bc0b1d05b905bb08e408e30b1a08e10b180b1508e0032c032903240323032203210320031f031e08db08da08d608d308d208d008cf08c408c808c70b1308c008bf08bc0b110b100b0d08b105b505b30b0b05b208ac08aa05af05ae08a808a60b0a08a408a30b0608a0089f0b04089d02f002ee02ed0898089702da08930892088e088d088c088b0883088208810b000aff0afe087b087a08790afa0af90af80af20af10aef0aee0aec05a90aea05a70ae905a605a205a10ae808570855085408530ae30d29084e) (by decide +kernel) (by decide +kernel))
def z326 : Cubes := z313.append 25 z314
theorem z326Ok : Cover pMidSix .post 281 z326 :=
  z313Ok.append z314Ok
def z327 : Cubes := z315.append 256 z316
theorem z327Ok : Cover pMidSix .post 512 z327 :=
  z315Ok.append z316Ok
def z328 : Cubes := z317.append 213 z318
theorem z328Ok : Cover pMidSix .post 395 z328 :=
  z317Ok.append z318Ok
def z329 : Cubes := z319.append 67 z320
theorem z329Ok : Cover pMidSix .post 444 z329 :=
  z319Ok.append z320Ok
def z330 : Cubes := z321.append 284 z322
theorem z330Ok : Cover pMidSix .post 687 z330 :=
  z321Ok.append z322Ok
def z331 : Cubes := z323.append 200 z324
theorem z331Ok : Cover pMidSix .post 381 z331 :=
  z323Ok.append z324Ok
def z332 : Cubes := z326.append 281 z327
theorem z332Ok : Cover pMidSix .post 793 z332 :=
  z326Ok.append z327Ok
def z333 : Cubes := z328.append 395 z329
theorem z333Ok : Cover pMidSix .post 839 z333 :=
  z328Ok.append z329Ok
def z334 : Cubes := z330.append 687 z331
theorem z334Ok : Cover pMidSix .post 1068 z334 :=
  z330Ok.append z331Ok
def z335 : Cubes := z332.append 793 z333
theorem z335Ok : Cover pMidSix .post 1632 z335 :=
  z332Ok.append z333Ok
def z336 : Cubes := z334.append 1068 z325
theorem z336Ok : Cover pMidSix .post 1408 z336 :=
  z334Ok.append z325Ok
def z337 : Cubes := z335.append 1632 z336
theorem z337Ok : Cover pMidSix .post 3040 z337 :=
  z335Ok.append z336Ok
def z338 : Cubes := (q43xInput.drop 213)
theorem z338Ok : Cover pMidSix .post 43 z338 :=
  (q43xDone.slice (a:=213) (m:=43) (by decide +kernel)).cover
def z339 : Cubes := q44xInput
theorem z339Ok : Cover pMidSix .post 256 z339 :=
  q44xDone.cover
def z340 : Cubes := (q45xInput.drop 0)
theorem z340Ok : Cover pMidSix .post 151 z340 :=
  (q45xDone.slice (a:=0) (m:=151) (by decide +kernel)).cover
def z341 : Cubes := (q58xInput.drop 67)
theorem z341Ok : Cover pMidSix .post 189 z341 :=
  (q58xDone.slice (a:=67) (m:=189) (by decide +kernel)).cover
def z342 : Cubes := (q59xInput.drop 0)
theorem z342Ok : Cover pMidSix .post 10 z342 :=
  (q59xDone.slice (a:=0) (m:=10) (by decide +kernel)).cover
def z343 : Cubes := (q65xInput.drop 0)
theorem z343Ok : Cover pMidSix .post 1 z343 :=
  (q65xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z344 : Cubes := (q79xInput.drop 284)
theorem z344Ok : Cover pMidSix .post 228 z344 :=
  (q79xDone.slice (offset:=284) (m:=228) (by decide +kernel)).apply (z337Ok.routeTo (v:=(q79xLeft.drop 284)) (code:=0x07e607e307e107df058007db057e07d807d505780575016c0169016601630161015f015d07d00a1507cb0a12056f0158056d01540152056c014e014b0566014507c80563055d013f013b07c6055a0139013607c507c30556013401310554012d0129012701260124012301210120011e011c011a011807c1040307bf0a0e0116054a07be01120547010d010a0104010000fc00fa00f800f600f400f20a0b03fe03fc053f0a0900ed07b3053d07b0053a00e900e700e5053700e200df00db052f052e0a03052c03f803f503f407a407a2052b052903f307a1079f0528052600c400c200c0079e079c0525052305220520079b079907980796051f051d00b900b7051c051a00b600b4079507930517079200b300b100b000ae00ad00ab051200aa00a800a600a400a2050f00a1009f009e009c009a00950093008e078d078b050b00890087050900850789078700830081007f007c007a00780076007400720070006903f0006803ef006503ee0060005b078404f600570056005400520050004e004c0049004709e109df00430040003e003800350033003200310030002e002c002900280027002600230020001f001c001a00190015001300120010000e000c000a000600020000) (by decide +kernel) (by decide +kernel)) (z337Ok.routeTo (v:=(q79xRight.drop 284)) (code:=0x07e707e407e207e007de07dc07da07d907d605790576016d016a01670164018b0160015e07d10a1607cc0a1305700159056e015501530590014f014c058a014607e507c7055e0140013c07dd055b013a013707d707d40557013501320574012e016b012801680125016501220162011f011d011b011907c2040407c0054e0117054b054901130548010e010b0105010100fd00fb00f900f700f500f307b9054003fd0a0a07b500ee07b4053e07b1053b010c00e800e6053800e300e000dc00d300d007b607a603f903f603fb07b207a3053c052a00c607af07a00539052700c500c300c107ad079d053605240535052107ab079a07a907970533051e00da00b80532051b00d700b507a707940530051600d400b200d200af00d100ac00cf00ce00a900a700a500a300ca00c900a000c8009d009b00960094008f078e078c050c008a0088050a0086078a0788008400820080007d007b00790077007500730071006a03f10500006700660064006104f9078504f70058007e005500530051004f004d004a004809e209e000440041003f00390036005f04fa005c005a002f002d002a04ec04f204eb004b004600450042003d003c0037001400340011000f000d000b000700030001) (by decide +kernel) (by decide +kernel))
def z345 : Cubes := (q80xInput.drop 0)
theorem z345Ok : Cover pMidSix .post 350 z345 :=
  (q80xDone.slice (offset:=0) (m:=350) (by decide +kernel)).apply (z337Ok.routeTo (v:=(q80xLeft.drop 0)) (code:=0x077904e304dc09cf077504ce04cc03df04cb04c803d904c103d403d203cf03cd03cb04b709b909b503c103bd03bb03b904b2076509b109ae03b603b203aa03a804ac0bd703a603a10399038e038c04a304a1099c075a099809960377049b03730371036b048a0bbf0bba035f035703550351034f034d034b034703450487048504830bb1098b0ba60ba3098a0ba00b9e0341033d0731033503330330032e032c032703230317030a0306047204700b8a0b870b830b820b8002fd02f902f302f102ef02ea02e802e602e302df02dc0b6e096c0b6909680b63070a0b5e02c502c302bf02bb02b902b402b2096302ac02a90461029c029a02950293028e0288045e0955094e02670261025f025904520450093f093d069a02400695023c06920239023606910232022f044b0ade0adc0221021d043e0abb0672066f0ab309180915090a065c065909060a9d0655020f090002090203064f04390a990a970a8c064b0a87064a064708f608f408f008ee08ec08e8063d08e508e308e208de0635063408db08da08d9062c062708d101f601f401ec08c208be08b908b508b3060c08b008ac08aa060508a801e3060301e101de01dc0a64042c0a5f08a30a5e0a57089c089a089705f008930890088d05ed088a0887088505e7088308800a4c05e3087608730a4a086a01cf01c701c50424041f0a4308630a3b05cd05cc01b901b7085f085d085b05c9085a05c7085608540a3808520850084f084d084b084a084808470845083f083a08380837083505c0083408330831082e05bd082d082b082a082805bc08260825082305bb05b805b601b505b401b401af01ad01ab01a901a801a6041a01a2019d019b081a019905ad0815081105aa080e080b0a270808080608040802080007ff07fd07fb07f907f705a405a201920190018e018c059f041304100a2307f6059c05930181017f017d07ed058f017c017907ea017607e9) (by decide +kernel) (by decide +kernel)) (z337Ok.routeTo (v:=(q80xRight.drop 0)) (code:=0x09d604e404dd09d0077604cf04cd03e0077104c903da04c203d503d803d703ce03cc04bf09ba03c703c203be03bc03ba076709b309b209af03b703b303ab03a904ad09a603a703a2039a038f038d075f04a2099d099b099909970378049c03740372036c048b0bc20bbb0360036a035603670350034e034c036203460488048604840bb9098e0bb50ba4098d0ba103580342033e073f033603340331032f032d032803240318030b0307047304710b8b0b880b8409740b81031602fa031102f202f002eb02e902e702e402e002dd0b85096d0b7e09720b6402fe0b5f02c602c402c002bc02ba02b502de096402da02aa0462029d029b02960294028f0289045f095d094f026802620260025a045304510940093e024302410696023d0693023a0237023402330230044c0adf0add0222021e0447021b067306700ab409190916065f065d0212065709040a9c02100901020a02040ac9043a0ac1091e0ab802150200066c064808f708f508f108ef0912090f090d090908e4065e065808dd090508dc062d065408d801f9062601f701f501ed08c308bf08ba08b608b408b208b1060708ab060608a901e4060401e201df01dd060204300a6008a408a205fe089d08c10898089608940891088e05ee088b088805e90a4e088408810a4d087705e108740871086b01d001c801db042504200a4405d20a3c05ce05f501ba01b80860085e0a520892088f0859085708550a4f088908510886084e084c08820849087f0846084005e2083908750836087205bf05e00832086e0a34086c082c0869082901ce082705da082401cb05d905b701c605b501c301b001ae01c201aa01c101a7041b01a3019e019c081b019a0817081608120810080f080c0a280809080708050803080105a807fe07fc07fa07f805a505a301930191018f018d0a26041404170a240a220a1e07ef01820198017e07ee07ec058c017a07eb0588080a) (by decide +kernel) (by decide +kernel))
def z346 : Cubes := (q89xInput.drop 200)
theorem z346Ok : Cover pMidSix .post 312 z346 :=
  (q89xDone.slice (offset:=200) (m:=312) (by decide +kernel)).apply (z337Ok.routeTo (v:=(q89xLeft.drop 200)) (code:=0x067d067c021f0ac8067906780ac60920091f0abe0abd06760ab90218021706710ab7066d066b021402130ab20aaf0aae0aad0aac06650664066306620aa50aa40aa3091109100660090c090b09080907065a0a9f0a9e06560a9b020e020d020c020702060205064e064d0a980a950a94064c0a910a900a8b08fb02020a8801ff01fe01fd01fc06490a860a85064506440643064208e90a7f0a7e063e08e708e6063a0639063808e108e00a7a0a790a78063306320631062a0629062808d408d301f10a7606240a7306230a6f08c806210a6c0a6b061f01eb01e701e608c50a6a0a69061d061a08bc08bb0616061508b808b70610060f060e060d060b060a0a65060908a708a60a6306000a5c0a5b0a5a0a5905ff0a5601d801d701d605fa05f801d401d3089905f705f405f305f205f105ef088c05eb05ea05e80a4b087b087a0879087005df05de05d808680a490a470a4605d60866086501c005d30a3e0a3d01bf05d005cf01bb085c05cb05ca085805c605c505c405c305c10841083e083d083c083005be082f05b30a320a2f0a2e0a2d0a2c0a2b0a2a0a2901a101a005b1081905af05ac05a90a25059d0a210a200a1f07f2018a0189018807f00596018701860185059101840183017b058b017507e8058705830582058107d30a1a040a07cf0a18015c015b040607cd015a01570a0f014d0569056401440562055f013e013d054f054d054c011101100a0c00ec00eb00ea0a0600de0a0400cb00c700bc00bb00ba05150514051105100a0009fe050e09fb0098009709f70507050509f609f509f209f10502006c006b04fb04f504f309ed09eb09e909e509e409e309dd003b04ed09db04ea09d909d700170016) (by decide +kernel) (by decide +kernel)) (z337Ok.routeTo (v:=(q89xRight.drop 200)) (code:=0x0acc09260aca04420441044404430921067a0ac30ac20ac50ac40ac00abf0aba06740216021a02190675066e0ab60ab5066a0ab10ab00668066706660aab0aaa0aa9091409130aa80aa70aa6090e06610aa20aa10aa0065b0903065306520902020b06510650043d043c043b0437043604350a9a043808ff0a960a930a920a8a0a890a8f0a8e0a8d0201064601fb01fa08f20a840a8306410a820a8108eb08ea0a800640063f063c063b0a7d0a7c0a7b08df063706360630062f0a77062b08d708d204340433043204310a750a740a700a720a710a6e0a6d01ea01e9062008c6061e01e808c4061c061b06190a680618061706140613061206110a670a6608af08ae060808ad042e042d0a620a61042b042a04290a5d01da05fd0a550a5801d905fb0a5405f901d505f601d201d1089b0a5308950a510a5005ec05e6087e087d087c05e505e4087804280427042604230422042105d70a480a420a4105d40a450a400a3f05d101be086101bd01bc0a3a05c801b608530a3905c20a370844084308420a360a35083b041e041c041904180a3305b20a310a30082101a501a4082005b0019f05ae05ab04160415059e0412041107f5059b059a059907f407f305970a1d0a1c059505940a1b0180058e017805890177058605850174040f040e040d0a19040b04090408040707d20a170a140a100156056a014801470565056101430142040504020401011501140a0d00f100f000ef0a0700e10a05052d03f700bf00be00bd0519051805130a020a0109ff09fd09fc0099050d09f8050805060504050309f409f309f0006f050104fc04f804f404f109ec09ea09e809e709e609de04f004ee09dc002409da09d804e7001b) (by decide +kernel) (by decide +kernel))
def z347 : Cubes := (q90xInput.drop 0)
theorem z347Ok : Cover pMidSix .post 334 z347 :=
  (q90xDone.slice (offset:=0) (m:=334) (by decide +kernel)).apply (z337Ok.routeTo (v:=(q90xLeft.drop 0)) (code:=0x03ec04d304d003e403d6076a0bdb09bb03ca03c803b80bd803a403a30396039103900bd4038a0bd007590bcf0bce0bcd0382037e03790bc90bc80bc70bc60bc50bc40bc3037503700363074907480bc00747035e035d07430bb4034a0349073803440bac0bab0baa0ba90ba80ba70ba50ba20343033f033c03390338072a07290728032a0329072403220b9c0b9b0b9a0b990b930b9203210320031f031303120b910b90071f0b8d030d030903080b8c071d071c097a097603050301030002ff02fb02f502f407130b7a0b790b780b740b730b7202ed02ec071002e202e1070e0b6f02db0b6d0b6c070c0b6b0b6a02d80b6002d702d602d302d202d10708070702ca07060705070402c802c70b5a0b590b58070006ff06fe02be02bd02b702b606fa0b540b530b5202b302af06f702ae02ad02a802a70b510b500b4f095f095e0b4b0b4a02a602a202a106f302a0029f029e0b480b4706ee06ed029706ec06e90b4306e806e7029102900b410b40028d06e3028b06e0028a06df0b3c0b3b0b3a09530b360b3509500283028206da028106d90b2f0280027f027e027a027902780b2d06d506d406d306d206d106d006cf06ce0272027106cd0b260b250b2406c906c806c706c606c506c406bf0b220b21026d026c026b06bd0b20026602650264094b0b1d025e025d025c02570256025506b90b1b0b1a06b806b70b110b100b0f0b0e0b0d06b50b0c0250024f06b2024b024a06b106b0024606ae06ad06ac06ab06aa06a90b060b050b040b030b020b010aff0afe0afd069f069e0afa069c069b0698093b06970af50af4024209370af3023e0af2023802310af10af00aed0aec068f0aeb09300ae6022d068d022a0229068b02270ae30ae206880ad9068506840ad80ad60ad50ad4092a0ad00acf068106800928067f067e09270acb) (by decide +kernel) (by decide +kernel)) (z337Ok.routeTo (v:=(q90xRight.drop 0)) (code:=0x077a04d604d10774076e04bc0bdc04bb076904b507640bd9075e0bd6039b039403930bd5049f049e0bd30bd2075b0bd10757037f037b049a049904970bcc07500bcb0bca074e0bc1036504960495049304920bb80bbe0bbd0bb7073b073a073903480baf0bae07350bb30bb207360bb00bad073407320b9d07330b9f072d072c072b0727072607250325047c047b048204810b970b960b980b950b9403150314072107200b8f0b8e0310030c071e04770476047a0478071a0b860b7d0b7c0b7b071902f802f702f60716071507140b770b760b7502ee0712071102e5070f0b710b70070d046d046c046b046f046e0b660b650b680b6702d90b620b6102ce02cd02cc070902d502d402d002cf0b5d0b5c0b5b07030702070102c202c106fd06fc06fb0b570b560b5502b806f906f802b102b002ab06f6046704660465046404630b4d0b4e0b4c02a306f406f50b4902a502a406f006ef06f206f10299029806eb0b440b460b45029206ea0b4206e606e506e406e206e1028c0460045d045c04590b3f0b3e06de0b3d0b320b310b300b390b380b3706dc0b340b330285028406db06d6027c027b06d806d7027d0b2e027702760275027402730b290b280b270b2c0b2b0b2a06cc06cb06ca06c306c206c10270026f026e06c00b23026a026906be0b1f0b1e026306bc06bb025b06ba0b1c045504580457045604540b150b140b190b18044f0b170b160b130b12025106b30b0b0253025206b4024e024d024c0249024802470b090b0a06af06a80b080b0706a406a306a206a606a50b0006a106a00afc0afb0af90af80af702440af60939023f0694023b0235044e044d0448044a044906900aef0aee0ae80ae70aea0ae9022e0ae5068a068c02280adb0ada0ae10ae0068706860ad7092c0ad30ad20683092b06820ad109290ace0acd) (by decide +kernel) (by decide +kernel))
def z348 : Cubes := (q99xInput.drop 340)
theorem z348Ok : Cover pMidSix .post 172 z348 :=
  (q99xDone.slice (offset:=340) (m:=172) (by decide +kernel)).apply (z337Ok.routeTo (v:=(q99xLeft.drop 340)) (code:=0x097d097c031a031907230722030e071b0b89097709750b7f09730302071702fc096f096e070b096b096a0966096502c9095c095b095909580286095406dd09520951094c025409480947094509430942093c069d06990938093409330931092f0ae40689092d0224022309240922021c067b0ac706770abc091c06690917020808fd08fa08f308ed08d501f808ce08cd01f001ef01ee08ca08c908c708bd01e0060108a1089f089e01cd05db01ca01c901c405d5086201b301b201ac0822081e081c0814080d019701960195019407f1058d057d05770173017201710170016f016e07ce01510150014a0149056001410138013305530130012f012c012b012a010f01090108010701060103010200ff00fe07b705410a0800e400dd00d900d800d600d500cc07a5009200910090008d008c008b006e006d00630062005e005d0059003a0780002b002500220021001e001d001800080004) (by decide +kernel) (by decide +kernel)) (z337Ok.routeTo (v:=(q99xRight.drop 340)) (code:=0x0980097f031e031d031c031b030f04790475097b097904740978030407180303046a04690468097109700969096702cb096209610960095a0287045b045a09570956094d0258094a0949094606b60944094106a70245093a093609350932068e022c022b092e02260225092509230220044604450440043f091d091b091a021108fe08fc08f908f808d6062e08d008cf01f301f2062508cc08cb062208c001e5042f08a508a005fc05dd086f05dc086d01cc0867086405ba05b901b1041d081f081d0818081305a705a605a105a0059805920584057f057c057b057a057305720571040c07ca0a11056b07c905680567055c055907c40558055505520551055007bd07bc07bb054607ba0545054405430542040003ff07b807ae07ac053407aa053107a800cd03fa03f209fa07910790078f09f909ef078604ff04fe09ee04fd07830782078104ef077f077e04e9077d04e8077c00090005) (by decide +kernel) (by decide +kernel))
def z349 : Cubes := (q100xInput.drop 0)
theorem z349Ok : Cover pMidSix .post 124 z349 :=
  (q100xDone.slice (offset:=0) (m:=124) (by decide +kernel)).apply (z337Ok.routeTo (v:=(q100xLeft.drop 0)) (code:=0x03ed077b03eb03ea0778077709d503e809d409d30bdf04d504d403e703e603e509d1077303e203e109cd09cc03de03dd03dc03db076f09c909c809c4076d09c309c203d103d009c1076b09bf09be09bd09bc03c903c603c5076803c003bf076609b40bda09b003b103b003ad03ac09ad076309ab076009aa09a909a809a703a5075d03a0039f039e03980397039209a1075c09a0099f038b099a0385038403830756075507540753037a0752075109950376036f074d074c074b074a0364099309920746099109900bbc03610bb6035c0742035407410740073d073c098c0737033b033a033209880987098603260985098409830982097e) (by decide +kernel) (by decide +kernel)) (z337Ok.routeTo (v:=(q100xRight.drop 0)) (code:=0x04e604e504e204e104e004df04de03e904db04da04d904d804d70bde0bdd09d204d209ce03e30772077004ca04c704c609cb09ca04c504c404c304c009c709c609c503d3076c04be04bd04ba04b904b809c004b609b809b709b603c403c304b404b304b104b003b503b403af03ae04af04ae04ab04aa076204a904a809ac076109a509a409a309a2039d039c039504a704a604a504a404a0099e0386038907580388038703810380037d037c049d0498074f0994036e036d03690368036604910490048f048e048d04940745048c0744098f035b035a035903530352073e04890989034003370730072f072e032b0480047f047e047d0981) (by decide +kernel) (by decide +kernel))
def z350 : Cubes := z338.append 43 z339
theorem z350Ok : Cover pMidSix .post 299 z350 :=
  z338Ok.append z339Ok
def z351 : Cubes := z340.append 151 z341
theorem z351Ok : Cover pMidSix .post 340 z351 :=
  z340Ok.append z341Ok
def z352 : Cubes := z342.append 10 z343
theorem z352Ok : Cover pMidSix .post 11 z352 :=
  z342Ok.append z343Ok
def z353 : Cubes := z344.append 228 z345
theorem z353Ok : Cover pMidSix .post 578 z353 :=
  z344Ok.append z345Ok
def z354 : Cubes := z346.append 312 z347
theorem z354Ok : Cover pMidSix .post 646 z354 :=
  z346Ok.append z347Ok
def z355 : Cubes := z348.append 172 z349
theorem z355Ok : Cover pMidSix .post 296 z355 :=
  z348Ok.append z349Ok
def z356 : Cubes := z350.append 299 z351
theorem z356Ok : Cover pMidSix .post 639 z356 :=
  z350Ok.append z351Ok
def z357 : Cubes := z352.append 11 z353
theorem z357Ok : Cover pMidSix .post 589 z357 :=
  z352Ok.append z353Ok
def z358 : Cubes := z354.append 646 z355
theorem z358Ok : Cover pMidSix .post 942 z358 :=
  z354Ok.append z355Ok
def z359 : Cubes := z356.append 639 z357
theorem z359Ok : Cover pMidSix .post 1228 z359 :=
  z356Ok.append z357Ok
def z360 : Cubes := z359.append 1228 z358
theorem z360Ok : Cover pMidSix .post 2170 z360 :=
  z359Ok.append z358Ok
def z361 : Cubes := (q45xInput.drop 151)
theorem z361Ok : Cover pMidSix .post 105 z361 :=
  (q45xDone.slice (a:=151) (m:=105) (by decide +kernel)).cover
def z362 : Cubes := (q46xInput.drop 0)
theorem z362Ok : Cover pMidSix .post 149 z362 :=
  (q46xDone.slice (a:=0) (m:=149) (by decide +kernel)).cover
def z363 : Cubes := (q59xInput.drop 10)
theorem z363Ok : Cover pMidSix .post 201 z363 :=
  (q59xDone.slice (a:=10) (m:=201) (by decide +kernel)).cover
def z364 : Cubes := (q65xInput.drop 1)
theorem z364Ok : Cover pMidSix .post 2 z364 :=
  (q65xDone.slice (a:=1) (m:=2) (by decide +kernel)).cover
def z365 : Cubes := (q80xInput.drop 350)
theorem z365Ok : Cover pMidSix .post 162 z365 :=
  (q80xDone.slice (offset:=350) (m:=162) (by decide +kernel)).apply (z360Ok.routeTo (v:=(q80xLeft.drop 350)) (code:=0x0598059600db057d05770573056e07a807a600d9055c055a01e105570555055307a3055003cd07a103a100d300d000ce00cc05380535079900c800c601db01d9052c05280791078e00c301d8078b050b0788078607850784078207810780077e00b900b700b300b100b000ae01d1050004fd077b077900a9077700a8077500a700a600a400a200a0009e009c01cf077304f904f7076e076c0090008e076b008b0088008600840081007b04ee04ec02db04ea02d4007302d30071006e02d2006b006901c9076700680765076400660064006304e304e1005d005b076000590057075e005500530051004f04d904d60046028901c501c4004301c30040003f003e075a003d003b003a003804d104d00037003504cf0757003304ce00310027002501c200220020001e001d001b0019001400120010000e000c000a00080006000400010000) (by decide +kernel) (by decide +kernel)) (z360Ok.routeTo (v:=(q80xRight.drop 350)) (code:=0x0599059700dc057e05780574056f07a907a700da07ac055b01e20576055605720552056d03ce07a200d800d500d400cf00cd05390536079a00c900c701dc037c052d05290792078f00c401da0795078a078907870794079307830790078d077f00c200b800be00b200bd00af01d20501077d077c077a03270778032607760325032100a500a300a1009f009d01d0077407710770076f076d0091008f008d008c0089008700850082007c04f604ed008a04eb008300800072007f007e006d006c006a0769076802d1076604e70067006502cc04e404e2005e005c0761005a0058075f00560054005202b204da04d7004701c6004402b802b700420041029f0050075d004e003c004d003904d8075902ae003604d50758003404d4003200450026002400230021001f028f001c001a028a00130011000f000d000b00090007000500020003) (by decide +kernel) (by decide +kernel))
def z366 : Cubes := (q81xInput.drop 0)
theorem z366Ok : Cover pMidSix .post 349 z366 :=
  (q81xDone.slice (offset:=0) (m:=349) (by decide +kernel)).apply (z360Ok.routeTo (v:=(q81xLeft.drop 0)) (code:=0x028602840281027f027b02790876027701bb01b901b702740873087201b30270087001ad026b02690869026401aa086601a704c401a501a3086402600862086001a0019e025e025c085e0257085804bc0199085602530251085408520250024e0748084f084d019304b7084b019104b60190018c024902470847018a04ae084501860843018404ac01820240083f074608370834017c074204a60177023d023b023504a30740082f073a082c082a082907390170016e07380826016d016b01670231022f049d0735073207300820049a081e01620160081c015e015c072d015a0228072b0819072607250494080e0492080c01540723014d0221048c080a021d0720071e04850717080908080714014b0480080708060804014901470145047e047c071307110144014201400710070e013f013d047a013a0217070b07ff07fe070707fc070407fa07f80479013707020700013506fe06fd047806fb012e0477012b06f90476047507f106f406f207ee06ef06ec012706e906e6046a012206e2011e011c020f020d06df06dd07e906da07e806d807e706d606d406d306d106d006ce07e606cc045c06cb06c906c806c606c4011906c106c006be045804560115010f010d020406b406b207e406b007e206ad06ab06a9045106a706a506a3044f06a1069f069d069b044e010a010801050200044c07e007de068f068c0689068606830680067d067a067706740671066e066b00fe0659044407da065507d806530652064f064e064d07d6064b0649064806460645064306420640063f0442063e063d063c063a063906370632062d00fb043c00f800f600f401f606240623061f061e061c061a0618061706150613060f060b00f105ff01f305fb05f907c105f505f205f0042d05ea05e4042300ec00e901ee05ca05c905c605c505c305c205c005bf05be05bc041605b800e600e400e001ec059f059d07b0059a) (by decide +kernel) (by decide +kernel)) (z360Ok.routeTo (v:=(q81xRight.drop 0)) (code:=0x0288028502820280027e027a0877027801bd01ba01b80275087401b501b40271087101ae026f026a086f026501b2086701ac01a601ab01a4086502610863086101a1019f025f025d085f025804be04bd019a085d02560252085c08530255024f08500857084e019404bb084c019201980197018d024a02480848018b0189084601870844018504ad018302410840083b08380835017d08330179017804ab023c0236083104aa083008360172082b07430828017b016f07410827017a016c0168023202300823073607330731072e0164081f01630161081d015f015d081b015b0229072c081a072708110495080f0493080d01550724014e022208180816021e0728071f0719081007160157071501560491047f080b08050153014801460490047d072207120150014301410721070f014f013e014c013b0218070c0800070807fd0706070507fb07f90139013807030701013606ff07f7013006fc012f012d012c06fa06f807f606f507f007ef046f06f006ed012806ea06e70125012306e3011f011d0216021307f406de07ea06f306d906f106d7046e06d506ee06d206eb06cf046b06cd045d06e806ca06e506c706c5012406c206e106bf012106bb0120011b010e020506b506b307e507e306af06ae06ac06aa045206a806a606a4045006a206a0069e069c010c010b0109010602010695069206910690068d068a068706840681067e067b067806750672066f066c00ff069307df068e07d9068b06540688068507d70682064c067f064a067c0647067906440676064106730443067007d5066d063b066a06380633062e010100fa00f900fc00f50437062507cf062007ce061d061b061907cb061606140610060c00f20600043205fc05fa05f805f605f305f107c005eb05e500ee00ed00ea042005f707bd05f407bc05c405ef05c105ee07bf05bd05e905e300e800e500e101ed05a0059e059c059b) (by decide +kernel) (by decide +kernel))
def z367 : Cubes := (q90xInput.drop 334)
theorem z367Ok : Cover pMidSix .post 145 z367 :=
  (q90xDone.slice (offset:=334) (m:=145) (by decide +kernel)).apply (z360Ok.routeTo (v:=(q90xLeft.drop 334)) (code:=0x01bf01be086e086d075001b101b001af074f01a804bf019b074b018f018e084a084908420841083e083d083c01810180017f04a7017e017608320175017401730171016a0169049e01660165072a0729049908130812048d048b0488071a04870481014a013c08020801047207f3047007f207ec07eb0462045e0118011401110110020606b10107044b0694010401030102010000fd0445065107d300f706210436043500f3043400f000ef07c407c200eb00e7041a0419040500e300e2040300df00de07ad00d700d6055e055800d200d1079f00cb037f00c100c000bf078c0357035300bc034900b600b500b4032b00ab031e0772031a030d076a030a030302d602d502c002be0762005f02bc02ba02ac02a902a802a6029a029802960294028d) (by decide +kernel) (by decide +kernel)) (z360Ok.routeTo (v:=(q90xRight.drop 334)) (code:=0x08790878026e026d026c086c086b086a0267086804c0074d085504b504b4024d024c0246024502440243024204a9083a074504a8083904a5023e082e073f073e082d082507370824049c0821022e022d022c0815049702270226048a0220021f048404830803021a021904730214047407f5020c020b04640460045904570455045402080207044d02030202044904480447044607db01fe01f907d4043901f707cd07cc07ca07c9043307c607c507c307be0422041c041b07b807b507b407b303f507ae01e903d607a501e501e303a007a001e007980797035e035d035c01d7035a0356035000ba033503340333032e032801ce01cd031d030e01cc01cb030902d902d702c102bf076302bd01c801c702ad02aa02ab02a7029c029902970295028e) (by decide +kernel) (by decide +kernel))
def z368 : Cubes := (q100xInput.drop 124)
theorem z368Ok : Cover pMidSix .post 388 z368 :=
  (q100xDone.slice (offset:=124) (m:=388) (by decide +kernel)).apply (z360Ok.routeTo (v:=(q100xLeft.drop 124)) (code:=0x0158048f048e071d071c071b04860482070d070a07090132013106f60471046d046c04690466046506e007ed046306dc06db045f045b06bd06bc0113011206b806b706b604530698069707e107dd06640663066207dc06610660065c065b065a065806570656065006310630062f043f0629043e07d107d00628043a062604380622060e060d0606060506040603060107c705fe05fd042f042e05e805e705e605dd05dc05db05da05d9042804260425042405d705d305d205d105d0041e05cd05cc05cb041d05c805c705bb05ba05b905b705b60412040f05b005af05ae05ad05ac040c040b0409040805a805a705a60406040405a307b707b607b207b105910402040107af058c058b058a058903fe03fc0586058503fa03f90582058103f603f300dd0580057f03ee057c057b057a03ed057903eb0571057003e903e6056a0569056803e303e103df03de056603dc03db05620561056003d903d703d503d4055907a403d1055103d003c9054c03c603c503c4054b054a03c103c003bc03bb0547054603ba03b703b603b503b405420541054003ad03ac03a903a803a603a503a403a303a2039d039c053e053d053c079e0537039805330532039603940392079b0530038f038d038c038a0387038503840383038000ca052f037d037a0379052a052705210520051f0376037500c503730371051d036f051c036c036b05190518051703670365036403630360035f0513051205110510050f0358050c03550354034f034e00bb05060505034b050405030345034303420340033f033e033903380337033605020331032f032c032a00ad00ac00aa03230320031b03180316009b009a009903120098009700960095009400930092030803050304030002ff007d02f902f802f702f6007a0079007802f102f000770076007502ed02ec02eb02ea02e702e602e102e002df04ef02de02dd02da00740070006f02ce02cb02ca02c802c504e502c402c200620061006002b902b602b404db02b102af004c004b004a0049004802a102a0029d029b0030002f002e002d002c002b002a002900280018001700160015) (by decide +kernel) (by decide +kernel)) (z360Ok.routeTo (v:=(q100xRight.drop 124)) (code:=0x04960152015102250224022304890718047b021c021b0134013306f70215012a012901260468046706e4020e0212021102100461011a045a06c30117011606ba06b9020a0209069a0699069601ff0669066806670666044a0665065f065e065d01fd01fc01fb01fa0636063506340441062c044007d2062b062a043d0627043b01f806120611060a060906080607060207c801f501f40431043005ed05ec042c05e205e105e005df05de042b042a0429042705d805d605d505d401f2042101f101f001ef041f05cf05ce0418041707bb041507ba0414041305b505b405b305b205b104110410040e040d05ab05aa05a9040a040707b905a505a405a205a105950594059305920590058f058e058d040003ff0588058703fd03fb0584058303f803f703f401eb01ea03f203f101e801e703f003ef057507ab07aa03ec03ea056c056b03e803e703e503e403e2056703e003dd05650564056303da03d801e601e4055f055d03d3055403d203cf03cc03cb054f03ca054e054d03c803c703c303c20549054803bf03be03bd03b903b805450544054303b303b203b103b003af03ae03ab03aa03a7039f039e053f039b01df053b053a039a0534079d039903970395079c053103910393038e0390038b0389038803860382038101de01dd037e037b052e052b0796052605250524052305220378037703740372051e0370036d036e051b051a036a0369036803660362036105160515051401d601d5035b050e0359050d03520351050a0509034d034c05080507034a03480347034603440341033d033c033b033a01d401d303320330032d04ff04fe032903240322031f031c031904fc04fb04fa03170315031403130311031004f8030f01ca030c030b0307030604f50302030102fb02fa02fe02fd02fc02f502f404f404f304f202f302f202ef02ee02e902e802e502e404f104f002e302e202dc02d804e904e802d002cf02cd02c902c704e602c602c304e004df04de02bb04dd02b504dc02b302b004d3075c075b02a502a402a302a2029e04d207560755075404cd04cc02930292029102900753028c0752028b) (by decide +kernel) (by decide +kernel))
def z369 : Cubes := (q101xInput.drop 0)
theorem z369Ok : Cover pMidSix .post 41 z369 :=
  (q101xDone.slice (offset:=0) (m:=41) (by decide +kernel)).apply (z360Ok.routeTo (v:=(q101xLeft.drop 0)) (code:=0x01c101c0075104cb01bc087501b604c904c804c6074e01a904c304c204c1085b085a0859019c0851074a0196019504b804b3074704b00188074404a4073d073c073b04a0049f08220734049b049808170159) (by decide +kernel) (by decide +kernel)) (z360Ok.routeTo (v:=(q101xRight.drop 0)) (code:=0x02870283027d027c04ca0276027302720268026604c704c50263026201a2025b025a0259019d0254074c04ba074904b9024b04b204b104af023f023a02390238023704a204a102340233072f022b022a0814) (by decide +kernel) (by decide +kernel))
def z370 : Cubes := z361.append 105 z362
theorem z370Ok : Cover pMidSix .post 254 z370 :=
  z361Ok.append z362Ok
def z371 : Cubes := z363.append 201 z364
theorem z371Ok : Cover pMidSix .post 203 z371 :=
  z363Ok.append z364Ok
def z372 : Cubes := z365.append 162 z366
theorem z372Ok : Cover pMidSix .post 511 z372 :=
  z365Ok.append z366Ok
def z373 : Cubes := z367.append 145 z368
theorem z373Ok : Cover pMidSix .post 533 z373 :=
  z367Ok.append z368Ok
def z374 : Cubes := z370.append 254 z371
theorem z374Ok : Cover pMidSix .post 457 z374 :=
  z370Ok.append z371Ok
def z375 : Cubes := z372.append 511 z373
theorem z375Ok : Cover pMidSix .post 1044 z375 :=
  z372Ok.append z373Ok
def z376 : Cubes := z374.append 457 z375
theorem z376Ok : Cover pMidSix .post 1501 z376 :=
  z374Ok.append z375Ok
def z377 : Cubes := z376.append 1501 z369
theorem z377Ok : Cover pMidSix .post 1542 z377 :=
  z376Ok.append z369Ok
def z378 : Cubes := (q46xInput.drop 149)
theorem z378Ok : Cover pMidSix .post 107 z378 :=
  (q46xDone.slice (a:=149) (m:=107) (by decide +kernel)).cover
def z379 : Cubes := (q47xInput.drop 0)
theorem z379Ok : Cover pMidSix .post 50 z379 :=
  (q47xDone.slice (a:=0) (m:=50) (by decide +kernel)).cover
def z380 : Cubes := (q59xInput.drop 211)
theorem z380Ok : Cover pMidSix .post 45 z380 :=
  (q59xDone.slice (a:=211) (m:=45) (by decide +kernel)).cover
def z381 : Cubes := (q60xInput.drop 0)
theorem z381Ok : Cover pMidSix .post 192 z381 :=
  (q60xDone.slice (a:=0) (m:=192) (by decide +kernel)).cover
def z382 : Cubes := (q68xInput.drop 0)
theorem z382Ok : Cover pMidSix .post 3 z382 :=
  (q68xDone.slice (a:=0) (m:=3) (by decide +kernel)).cover
def z383 : Cubes := (q81xInput.drop 349)
theorem z383Ok : Cover pMidSix .post 163 z383 :=
  (q81xDone.slice (offset:=349) (m:=163) (by decide +kernel)).apply (z377Ok.routeTo (v:=(q81xLeft.drop 349)) (code:=0x058b0589058101220120057d057b0578057705750573056f056e056c0567056503fc0562056003fb03f9006d011d055e055c055a055805560552054e03f7011b054a0541053b0532026103f40068006700660064052e052d052c0529052605240521051c051a0515051303f00062005f005d05050503050004fb03ed005804ef04e904e604dc03eb0057005500530112010f04d403e904d004ce04cc04ca04c904c503e5023903e403e20235004b0049010b04b804b304b2004404ab04a7021c02190041010503db049c04970495049204900214021203d7020f0480020a003d003b03d4047501f501f403d003ce046d01f300330032003100ff0030002e01e401e001df01dd0464046304610029002701c70024045b045900fe001e001d01d001cf001a01ce0019001801cb0012000f000e000c000a00080007000600050004000200010000) (by decide +kernel) (by decide +kernel)) (z377Ok.routeTo (v:=(q81xRight.drop 349)) (code:=0x058c058a0582012501210401057c0579058d0576057405700588056d0583056604000580056103ff03fa006e011e055f055d055b055905570553054f03f8011c03f60542053c0533006c03f5006b006a006900650549054505430540053d052505220536051b0531051403f100630060005e05060504050104fc03ee005904f004ea04e704dd03ec005c005a00540114011004ec04d304d104e804e504e003e604db04c4023a03ea03e302360052004a010c04b904b403e0004504ac04a8022802250042010603de04aa04a6049604a30491021503d8048202100481003f003e003c047704760201020003d603d5046e0038003700360035003401f8002f01e501e103cb03ca0465046c0462002a002800260025045c045a01da01d901d801d701d6001b03c801d501d401d301d20020001f001c000b000900170015001301c900030010000d) (by decide +kernel) (by decide +kernel))
def z384 : Cubes := (q82xInput.drop 0)
theorem z384Ok : Cover pMidSix .post 125 z384 :=
  (q82xDone.slice (offset:=0) (m:=125) (by decide +kernel)).apply (z377Ok.routeTo (v:=(q82xLeft.drop 0)) (code:=0x01c501c301c101bf01bd00fc01bb00fa01b701b500f501b101ad01aa045701a901a700eb019f00e8045501950452019201900450044f00dd0187018200d7018005f5017a017805f200cb044a00c8016d01680164044400c200bd0162015e015c043c05e705e50439043800ba00b800b60437043500b500b2015805e100af015505de00aa05da00a800a4014b05d905d7042900a205d4009e014805d2042401450142042205cc0096009305c705c605c205c105c005bc0091041605b805b700890135041305b405b105ae008301310130012e05ac05aa040b05a705a605a405a205a0059e0080007c0407059a059805960405059404030077058e) (by decide +kernel) (by decide +kernel)) (z377Ok.routeTo (v:=(q82xRight.drop 0)) (code:=0x01c601c401c201c001be00fd01bc00fb01ba01b600f601b201ae01af045801ac01a800ef01a000e9045601960453019801910454045100e20188018300d8018105f603a4017905f400cc044b00d0016e01690165044500c300be016701630378044305e905e6043a043e00c100bf00b7043d043600bc00b3015905e200b0015605df00ab05db00a900a50151042f05d8042a00a70426009f014905d304250146014305cf05cd0097009405ce042005cb041b05c805bd009502e305b90415008a0136041405b505b205af008401340133012f05b605ab05b305a805b0041005ad05a1040e0085007d0408059b059905970406059504040078058f) (by decide +kernel) (by decide +kernel))
def z385 : Cubes := (q90xInput.drop 479)
theorem z385Ok : Cover pMidSix .post 33 z385 :=
  (q90xDone.slice (offset:=479) (m:=33) (by decide +kernel)).apply (z377Ok.routeTo (v:=(q90xLeft.drop 479)) (code:=0x02130483020802050202047e047b047a047801fd01f9047301f60471046f046a010101f101ef01ee046801ec01e901e8046603cc01e301e2045e045d002c00220011) (by decide +kernel) (by decide +kernel)) (z377Ok.routeTo (v:=(q90xRight.drop 479)) (code:=0x04850484020902060203047f047d047c0479047401fb01fa01f704720470046b01f201c801f00100046901ed01eb002d01ea046701e701e60460045f01dc002301ca) (by decide +kernel) (by decide +kernel))
def z386 : Cubes := (q91xInput.drop 0)
theorem z386Ok : Cover pMidSix .post 256 z386 :=
  (q91xDone.slice (offset:=0) (m:=256) (by decide +kernel)).apply (z377Ok.routeTo (v:=(q91xLeft.drop 0)) (code:=0x01b803c703c600f800f700f400f200f003c303c2060100ee00ed00ea03bc00e603b800e400e3018903b200e000df03ad03ac05f903aa00da00d903a700d603a503a200d500d403a000d200d1039d039c0399039805ef05ee00cf00ce039303920391038d0449044805ec03880387038400c600c504470446037f037c00c0037a03790376037305e30371036c036b00b9036a036900b40366036205e0035f035d035900ae00ad042e035105dc0350034d00a6042b04280343033f033e00a303360335033400a1009c009b032b03270324031f009a0319009903140312030e009805c905c505c4030002ff02f802f700920090008f008e008d008c05bb05ba02de02d2008b008802c9008602bd02b705a905a30082029e059d007f007e059c007b007904020593059205900585058402810075057f057a0571056905680563007300720070006f05540550054c0268054705460544053e0538053705340262052f052b05280523051e051d05170516050e050d050c050b05090508025500610252050703ef04ff04fd04f804f704f404f304f2024d04ed04eb04e204e104de04d804d704d604d504d204cd04cb024204c704c6023f04c004bf023e04bd04bc04bb04ba023404b602320230022d022c022a04b0022704af04ad022204a40220021e03dc021b03da04a103d9049e049d021604990498048f048e0489048804870486) (by decide +kernel) (by decide +kernel)) (z377Ok.routeTo (v:=(q91xRight.drop 0)) (code:=0x01b901b401b300f90605060400f300f101a601a5060301a203bf00ec019e00e7019a00e503b6018c018b03b105fa03af03ae0186018403a900db05f703a6017f017d017c05f303a100d3039f0177017601730172039b039a05f00397039603950394016f0171017005ed05eb05ea038603850383016b016a0380037e037d037b0161015d0375037405e40370036f0372036e036d0368015a0365036303610360035c035a03580355035305dd0352034f034c034a05d60345034405d50340033d033c033b0332032e032c014a03290328032305d105d00317014404230311030905ca013f013e0303030205c3041c02e805bf05be02e7041802e6013b013a02e202d302d102d002cd0087013202bc012d05a502a0029f059f0081029d012a028e007a012801270126059105870586028202800124057e0572056b056a0564027202710071027005550551054d054b011a01190548053f053a05390535053002630117052a05270520051f05190518051205110510050f050a025702560254025301160115050204fe04f904fa04f604f5024f04f104ee011304e404e304df04da04d902480247010e04cf0244024304c80241024004c304c204c1023d04be023c023b010d04b704b50231022f022e022b04b10229022304ae04a904a5022104a2021f021d01070103010404a0049f0102049b049a04940493048d048c048b048a) (by decide +kernel) (by decide +kernel))
def z387 : Cubes := (q101xInput.drop 41)
theorem z387Ok : Cover pMidSix .post 194 z387 :=
  (q101xDone.slice (offset:=41) (m:=194) (by decide +kernel)).apply (z377Ok.routeTo (v:=(q101xLeft.drop 41)) (code:=0x03c503c4060203c103be03bd060003bb03ba03b905fe03b703b503b403b305fd05fb03b000e100dc03ab03a803a3044d039e044c05f10390038f038e038b038900c70381044100c4043f05e8037700bb03670433035e035b03570432043104300354034e042d034b0349042c034803420341033a033303310330032d009d03260322031e031d031a0318031504210310030c030a0308030603050304041f041e02fe02fd02f602f502f302f202ef02ec02eb02ea02e90419041702e502e102dd02db02d902d602d502d402cf02cc02c802c602c402c102c002bf041102be040c02b602b502b202b102ae02ad02a802a702a602a502a402a302a1029c029b040902980296029402920291028f028c028a02880286028502830074027f02790278027703fd027602750273026f026b026a026902660264025e03f2025d025c025902580250005b024b02490056024503e7004f004e004d004c03e100470046022403dd021700430108020e0040020b0039020401ff03d101fc03cd03c9002b002100160014) (by decide +kernel) (by decide +kernel)) (z377Ok.routeTo (v:=(q101xRight.drop 41)) (code:=0x01b001ab01a401a301a103c0019d019c019b05ff0199019701940193018f018e018d05fc018a00de018505f8017e044e017b0175017400cd00ca00c9016c038c038a01660382044204400160015f043b015b0364043400b10157015401530152035600ac0150014f014e014d014c034703460427033903380337032f00a0032a032503210320031c031b014703160313030f030d030b030701410140013d013c041d030102fc02fb02fa02f902f402f102f002ee02ed041a0139013802e402e002df02dc02da02d802d7013702ce02cb02ca02c702c502c302c20412040f040d02bb02ba02b902b802b402b302b002af02ac02ab02aa02a902a2040a012c012b029a029902970295029302900129028d028b02890287028400760123027e027d027c027b03fe027a0274011f026e026d026c02670265011803f30260025f025b025a0251024e024c024a0246011103e80238023700510050023302260048010a03df021a021801090211020d020c003a020703d303d201fe03cf01de01db01d101cd01cc) (by decide +kernel) (by decide +kernel))
def z388 : Cubes := z378.append 107 z379
theorem z388Ok : Cover pMidSix .post 157 z388 :=
  z378Ok.append z379Ok
def z389 : Cubes := z380.append 45 z381
theorem z389Ok : Cover pMidSix .post 237 z389 :=
  z380Ok.append z381Ok
def z390 : Cubes := z382.append 3 z383
theorem z390Ok : Cover pMidSix .post 166 z390 :=
  z382Ok.append z383Ok
def z391 : Cubes := z384.append 125 z385
theorem z391Ok : Cover pMidSix .post 158 z391 :=
  z384Ok.append z385Ok
def z392 : Cubes := z386.append 256 z387
theorem z392Ok : Cover pMidSix .post 450 z392 :=
  z386Ok.append z387Ok
def z393 : Cubes := z388.append 157 z389
theorem z393Ok : Cover pMidSix .post 394 z393 :=
  z388Ok.append z389Ok
def z394 : Cubes := z390.append 166 z391
theorem z394Ok : Cover pMidSix .post 324 z394 :=
  z390Ok.append z391Ok
def z395 : Cubes := z393.append 394 z394
theorem z395Ok : Cover pMidSix .post 718 z395 :=
  z393Ok.append z394Ok
def z396 : Cubes := z395.append 718 z392
theorem z396Ok : Cover pMidSix .post 1168 z396 :=
  z395Ok.append z392Ok
def z397 : Cubes := (q47xInput.drop 50)
theorem z397Ok : Cover pMidSix .post 63 z397 :=
  (q47xDone.slice (a:=50) (m:=63) (by decide +kernel)).cover
def z398 : Cubes := (q60xInput.drop 192)
theorem z398Ok : Cover pMidSix .post 64 z398 :=
  (q60xDone.slice (a:=192) (m:=64) (by decide +kernel)).cover
def z399 : Cubes := (q61xInput.drop 0)
theorem z399Ok : Cover pMidSix .post 117 z399 :=
  (q61xDone.slice (a:=0) (m:=117) (by decide +kernel)).cover
def z400 : Cubes := (q64xInput.drop 0)
theorem z400Ok : Cover pMidSix .post 1 z400 :=
  (q64xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z401 : Cubes := (q65xInput.drop 3)
theorem z401Ok : Cover pMidSix .post 6 z401 :=
  (q65xDone.slice (a:=3) (m:=6) (by decide +kernel)).cover
def z402 : Cubes := (q68xInput.drop 3)
theorem z402Ok : Cover pMidSix .post 6 z402 :=
  (q68xDone.slice (a:=3) (m:=6) (by decide +kernel)).cover
def z403 : Cubes := (q69xInput.drop 0)
theorem z403Ok : Cover pMidSix .post 1 z403 :=
  (q69xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z404 : Cubes := (q82xInput.drop 125)
theorem z404Ok : Cover pMidSix .post 174 z404 :=
  (q82xDone.slice (offset:=125) (m:=174) (by decide +kernel)).apply (z396Ok.routeTo (v:=(q82xLeft.drop 125)) (code:=0x017402ab02aa009c009a0098009503c6014a01430141008c013f013b0133012f012d012a012800810123011f007f011901150111010f047500720070010b0108039a0104039200ff0064006100f900f3046100f000ee00ed00eb045d04590058005500e8036300e200dd00da0440035b0439025404350252035400d800d60432034f00d200cd03460041041000c9033b03380336022d0335003c00c403340037003500be0325031e020a02060030002f002e00b8031d0313031101f7002b0029002700b3030c02fd02fc03ea0022002102fa02f102ef02ed01db03e603e401d8018c001e00ad00ac02df02de02dd02dc03de03dd01ce018a001b001a02d202d002ce02cc01c203d901bf0016001500a800a600a502c202c102c002bf03d301b802be02b802b602b402b201ac01aa02b003d101a700a1009f0012019e03cf03ce02ad009d0011000f000e000d000c000b000a00080006000200010000) (by decide +kernel) (by decide +kernel)) (z396Ok.routeTo (v:=(q82xRight.drop 125)) (code:=0x017902ac016f016e009b0099009603c7014b01440142008d0140013c01340136012e013201290082012401200080011a011c01180110047600730071010c0109039b0105039301000065006200fa00f4046200f200ef00f100ec0460045a0059005600e9036400e500de00db0441035c0255043602530434035500d900d70433035000d500ce04200044033f00ca033c0234033e0232033d003e00c5033a0038003600bf032602110327003400330032003100ba03f303140312002d002c002a002800b4030d0306030503ed00250024030202f202f002ee01dc03e703e501d90020001f01d702ec02e702e602e502e403e203e101d3018b001d001c02d302d102cf02cd03db03da00180017001900a900a703d802c802c702c602c501be01bd03d602b902b702b502b303d201ab02b102af0014001300a001a602ae01a501a403d0009e01960010019301920191018e018d00090007000500040003) (by decide +kernel) (by decide +kernel))
def z405 : Cubes := (q91xInput.drop 256)
theorem z405Ok : Cover pMidSix .post 256 z405 :=
  (q91xDone.slice (offset:=256) (m:=256) (by decide +kernel)).apply (z396Ok.routeTo (v:=(q91xLeft.drop 256)) (code:=0x018601830182017f017e017c017a0177017501710170016c016701610160015601510092014c048c048a0488013904860484008704810480047e008500840083047a028c0079011402890473007700760075007402850470006f006b0284046d028100690068027f00fb038d027b027a0277006700660063027100f6026f0465026e005f005d026c0378026b0375005c005b045c045b04580457045504520262005a026100570450044e044c0362005300510449025a0445035e04440050004f00df00dc02570256043d043c043804370251004c0430042d042c024f034c034b00490047024c042a0428042504240249042204210046004502450244041f041e0419041804170416023f0413023e0345023b0342023a03410043023900cb040f040c0238040a023602330409040603390404022f0337003d022c04020401040003ff03fe03fb02250332022402210220021f032f021c021b0039021903f903f8021602150213032903280210032403f5032303210320031f00b7020403f4020303f003ef0201020001fe01fd031803170316031503ee01f401f303090307002601f003eb01ef030002ff02fe002303e901e701e401e302f901e101e002f602f502f402f302eb01d502e902e802e301d202e102e002d502d401c801c701c002ca02c902c402c301b601b401b101af01ad01a801a201a0019d019b01970194018f) (by decide +kernel) (by decide +kernel)) (z396Ok.routeTo (v:=(q91xRight.drop 256)) (code:=0x01870185018401810180017d017b0178017601730172016d01680163016201570152029f014d048d048b0489013a04870485008804830482047f047d0291047c047b0479007a0116047704740078028802860472010a0471046f006c0106046e046c006a0280010200fd0101046a04690468027602750272038300f80467046604640060005e0463045f045e026a0269026800ea0267026602650456045404530263036b0451025f044f044d044b00540052044a044804470446035d0259025800e100e004420443043f043e043b043a035603530431042f042e042b034d024e024d004800d300d40429042704260423024a02480349024700d100d002430242041d041c041b041a0415041402410240023d023c034403430340041200cc0411040e040d040b0237023500c80408040704050230022e040300c200c1022a02290333022803fd03fc022702260223022203310330021e021d021a00c003fa021803f702170214032a021200bc020f03f6020e020d0322020c00b900b600b5020503f203f10202031c031b01ff031a031901fc01fb01f601f5030b030a030801f100b203ec030301ee030101ed01e901e800b100b001e601e501e203e802f802f701df01de01d603e302ea01d403e003df02e201d102d802d701ca01c901c102cb03d703d503d401b701b500a401b001ae01a901a301a1019f019c019801950190) (by decide +kernel) (by decide +kernel))
def z406 : Cubes := (q101xInput.drop 235)
theorem z406Ok : Cover pMidSix .post 154 z406 :=
  (q101xDone.slice (offset:=235) (m:=154) (by decide +kernel)).apply (z396Ok.routeTo (v:=(q101xLeft.drop 235)) (code:=0x018802a902a802a702a603cd02a502a402a303cc03cb03ca03c9009702a202a1048f03c8009302a0048e029e0090029d029c03c503c403c303c1029b03c0029a03bf03be008a013703bd02970296008903bb0295029403ba03b90292008603b603b5029003b403b303b103b003af007d028d03ae03ad03ab03aa03a8007b028b028a03a703a603a103a0039f039e0287039c039803960394006d028303910390038e027e027d038b038a0388038703860274027302700381037f037d037b026d0379037603730372036e036d036c03690260036803670365025d025c025b035f035803570351004b004a034e034a024603470040003f00c6022b032c032b003a00bb02080207030f030e01f8030401ec01ea01da00ae01cf00aa02db02da01cb02d601c401c301ba01b902ba01b301b200a20199) (by decide +kernel) (by decide +kernel)) (z396Ok.routeTo (v:=(q101xRight.drop 235)) (code:=0x0189016b016a0169016601650164015f015e015d015c015b015a0159015801550154015300940150014f014e00910149014801470146014503c2008f008e013e013d0299008b0138013501310298013003bc012c012b012701260293012503b803b701220121011e028f03b2028e007e011d011b011703ac047803a9007c01130112010e010d03a503a403a303a2039d0107039903970395006e01030282046b038f00fe00fc027c038c0278038902790385038400f703820380037e037c00f5037a03770374026403710370036f036a00e700e6025e036600e400e303610360035a03590352004e004d0250024b00cf03480042023100c700c3032e032d003b00bd020b0209031001fa01f901f202fb01eb01dd00af01d000ab01cd03dc01cc02d901c601c501bc01bb02bc02bd02bb00a3019a) (by decide +kernel) (by decide +kernel))
def z407 : Cubes := z397.append 63 z398
theorem z407Ok : Cover pMidSix .post 127 z407 :=
  z397Ok.append z398Ok
def z408 : Cubes := z399.append 117 z400
theorem z408Ok : Cover pMidSix .post 118 z408 :=
  z399Ok.append z400Ok
def z409 : Cubes := z401.append 6 z402
theorem z409Ok : Cover pMidSix .post 12 z409 :=
  z401Ok.append z402Ok
def z410 : Cubes := z403.append 1 z404
theorem z410Ok : Cover pMidSix .post 175 z410 :=
  z403Ok.append z404Ok
def z411 : Cubes := z405.append 256 z406
theorem z411Ok : Cover pMidSix .post 410 z411 :=
  z405Ok.append z406Ok
def z412 : Cubes := z407.append 127 z408
theorem z412Ok : Cover pMidSix .post 245 z412 :=
  z407Ok.append z408Ok
def z413 : Cubes := z409.append 12 z410
theorem z413Ok : Cover pMidSix .post 187 z413 :=
  z409Ok.append z410Ok
def z414 : Cubes := z412.append 245 z413
theorem z414Ok : Cover pMidSix .post 432 z414 :=
  z412Ok.append z413Ok
def z415 : Cubes := z414.append 432 z411
theorem z415Ok : Cover pMidSix .post 842 z415 :=
  z414Ok.append z411Ok
def z416 : Cubes := (q47xInput.drop 113)
theorem z416Ok : Cover pMidSix .post 36 z416 :=
  (q47xDone.slice (a:=113) (m:=36) (by decide +kernel)).cover
def z417 : Cubes := (q61xInput.drop 117)
theorem z417Ok : Cover pMidSix .post 133 z417 :=
  (q61xDone.slice (a:=117) (m:=133) (by decide +kernel)).cover
def z418 : Cubes := (q64xInput.drop 1)
theorem z418Ok : Cover pMidSix .post 4 z418 :=
  (q64xDone.slice (a:=1) (m:=4) (by decide +kernel)).cover
def z419 : Cubes := (q65xInput.drop 9)
theorem z419Ok : Cover pMidSix .post 11 z419 :=
  (q65xDone.slice (a:=9) (m:=11) (by decide +kernel)).cover
def z420 : Cubes := (q69xInput.drop 1)
theorem z420Ok : Cover pMidSix .post 1 z420 :=
  (q69xDone.slice (a:=1) (m:=1) (by decide +kernel)).cover
def z421 : Cubes := (q82xInput.drop 299)
theorem z421Ok : Cover pMidSix .post 164 z421 :=
  (q82xDone.slice (offset:=299) (m:=164) (by decide +kernel)).apply (z415Ok.routeTo (v:=(q82xLeft.drop 299)) (code:=0x00f200ef00ed00ec00e900e600e400dd02af00da00d800cd003e00c801ab00bf00bd034503440343003b00ba0341033f033d033b01a900a800a600a503360335033400a201a5003703240321029600320031031d029203190290002f0086030f030e030d030c030b028d002b002a0307030503030302028802860193002602fc028002fb02fa027f02f9027e027d0024027b027802f502f302f202f002750273001e007401880187026c02e9026b02e8026a02690071026302e4026202600016017802d8024a02480239023800120232016c0230022e022c022a000e00620169021a01680219021802170214000902cb02030160015f005e005d005c01fa015d02c5014f00ff00fe005402c201d9004f013f013e00fc004e004d01c1012b012a012900fa004a00490118011701b70114004600f800440107000600050042004100020001003f00f5) (by decide +kernel) (by decide +kernel)) (z415Ok.routeTo (v:=(q82xRight.drop 299)) (code:=0x00f300f000ee00f100eb00ea00e500df034900de00d900d100ce00c9003d00c200c0034803470346003c00bb03420340033e033c003a00af00ad00ac033a0339033800a90098009702990328032700350034031e031b031a029100300087031603150314031301990312002d002c030803060304028a028902870029002703010284030002ff028302fe02fd0282002502f8027902f602f4027702f102760274001f00750272027102ee02ed027002ec026f02eb0073026402e502e302610017024c02d9024b0249024302420013023302d10231022f022d022b000f00660221016a0220021f021e021d02cf000d02cc02ca000b000a00610060005f0202020102c6010000580101005b02c301e000500149014800fd02bf02bd01340133013200fb004b01270126011f01bc01bb02b101150045010e01b201060105004300040003010200400000) (by decide +kernel) (by decide +kernel))
def z422 : Cubes := (q92xInput.drop 0)
theorem z422Ok : Cover pMidSix .post 125 z422 :=
  (q92xDone.slice (offset:=0) (m:=125) (by decide +kernel)).apply (z415Ok.routeTo (v:=(q92xLeft.drop 0)) (code:=0x00e700e200e000db00b000aa003900a300380330032f009901a6032d029b003601a4032901a202980090032501a1032300330320031f019e019d031c0293002e0318019a028f03110198028e019701960195028b0194002801910190007a018e00220077007602f70021002002ef02ea001c001a018401830182026602e702e600190018017e02e102df025b025a02dd02db02550254024f017b024d0179001500140172017002450244023d023b023a02d2016d00110010000c0161021202110210000702c70159015701f301f201f10152015002c1014201400137013502ba02b7012c02b5012002b2011900f90110010f0109010800f60103) (by decide +kernel) (by decide +kernel)) (z415Ok.routeTo (v:=(q92xRight.drop 0)) (code:=0x00e800e300e100dc00b300ab033700a4033303320331009b009a032e029c032c032b032a0093029a00920326008e0297032201a0019f0089008802950294019c019b0085031700840083031000820080007f030a03090192007e007d007c007b002300790078018c018b018a01890072001d001b0070006f01860185026501810180017f006e006d02e0025c02de006b02dc025602da017c0068024e017a02d602d500650171016f02d40064023c02d3016e0063016b02d0016302ce0162021302cd000802c8015a015800f40156005602c40151014a02c0014102be013602bb02b8012d02b6012102b3011a0116011102b0010a01b000f70104) (by decide +kernel) (by decide +kernel))
def z423 : Cubes := (q101xInput.drop 389)
theorem z423Ok : Cover pMidSix .post 123 z423 :=
  (q101xDone.slice (offset:=389) (m:=123) (by decide +kernel)).apply (z415Ok.routeTo (v:=(q101xLeft.drop 389)) (code:=0x01af02a602a501ae01ad01ac02a402a301aa02a202a100b500b400b102a0029f01a8029d01a7009d009c01a30094008f008b008a028c018f018d027a026d0267025d02e202590257006a02520250006701750174024602d70240023e023602340227022602230222021b021501650164020d020c0209020802050204015e01ff01fd01fb02c901f801f601f4015b005501ef01ee01eb01ea01e701e60153014e01e501e301e1005101de01dc01da014b014701d601d301d201cf01ce0145014301cc01ca013c01c801c6013a013802b901c301c20130012e004c01bf01bd01240122004701ba011d011b01b80113011201b3010c010b) (by decide +kernel) (by decide +kernel)) (z415Ok.routeTo (v:=(q101xRight.drop 389)) (code:=0x00ca00c700c600c500c400c300c100be00bc00b900b800b700b600b200ae00a7029e00a100a0009f009e009600950091008d008c008102850281027c026e0268025f025e017d0258006c02530251006901770176024701730241023f023702350229022802250224021c021601670166020f020e020b020a02070206005a020001fe01fc005901f901f701f5015c005701f0015501ed01ec01e901e801540053014d01e401e2005201df01dd01db014c01d801d701d501d401d101d00146014401cd01cb013d01c901c7013b013902bc01c501c40131012f012801c001be01250123004802b4011e011c01b901b601b501b4010d01b1) (by decide +kernel) (by decide +kernel))
def z424 : Cubes := (q102xInput.drop 0)
theorem z424Ok : Cover pMidSix .post 9 z424 :=
  (q102xDone.slice (offset:=0) (m:=9) (by decide +kernel)).apply (z415Ok.routeTo (v:=(q102xLeft.drop 0)) (code:=0x02ae02ad02ac02ab00d202aa02a902a802a7) (by decide +kernel) (by decide +kernel)) (z415Ok.routeTo (v:=(q102xRight.drop 0)) (code:=0x00d700d600d500d400d300d000cf00cc00cb) (by decide +kernel) (by decide +kernel))
def z425 : Cubes := z416.append 36 z417
theorem z425Ok : Cover pMidSix .post 169 z425 :=
  z416Ok.append z417Ok
def z426 : Cubes := z418.append 4 z419
theorem z426Ok : Cover pMidSix .post 15 z426 :=
  z418Ok.append z419Ok
def z427 : Cubes := z420.append 1 z421
theorem z427Ok : Cover pMidSix .post 165 z427 :=
  z420Ok.append z421Ok
def z428 : Cubes := z422.append 125 z423
theorem z428Ok : Cover pMidSix .post 248 z428 :=
  z422Ok.append z423Ok
def z429 : Cubes := z425.append 169 z426
theorem z429Ok : Cover pMidSix .post 184 z429 :=
  z425Ok.append z426Ok
def z430 : Cubes := z427.append 165 z428
theorem z430Ok : Cover pMidSix .post 413 z430 :=
  z427Ok.append z428Ok
def z431 : Cubes := z429.append 184 z430
theorem z431Ok : Cover pMidSix .post 597 z431 :=
  z429Ok.append z430Ok
def z432 : Cubes := z431.append 597 z424
theorem z432Ok : Cover pMidSix .post 606 z432 :=
  z431Ok.append z424Ok
def z433 : Cubes := (q47xInput.drop 149)
theorem z433Ok : Cover pMidSix .post 10 z433 :=
  (q47xDone.slice (a:=149) (m:=10) (by decide +kernel)).cover
def z434 : Cubes := (q61xInput.drop 250)
theorem z434Ok : Cover pMidSix .post 6 z434 :=
  (q61xDone.slice (a:=250) (m:=6) (by decide +kernel)).cover
def z435 : Cubes := (q62xInput.drop 0)
theorem z435Ok : Cover pMidSix .post 85 z435 :=
  (q62xDone.slice (a:=0) (m:=85) (by decide +kernel)).cover
def z436 : Cubes := (q64xInput.drop 5)
theorem z436Ok : Cover pMidSix .post 5 z436 :=
  (q64xDone.slice (a:=5) (m:=5) (by decide +kernel)).cover
def z437 : Cubes := (q65xInput.drop 20)
theorem z437Ok : Cover pMidSix .post 15 z437 :=
  (q65xDone.slice (a:=20) (m:=15) (by decide +kernel)).cover
def z438 : Cubes := (q82xInput.drop 463)
theorem z438Ok : Cover pMidSix .post 49 z438 :=
  (q82xDone.slice (offset:=463) (m:=49) (by decide +kernel)).apply (z432Ok.routeTo (v:=(q82xLeft.drop 463)) (code:=0x021b021902170178021202110210020f020b020902070171017000d9002b0201020001ff01fe002a01fb01f901f7016e016d01f101f001ed01eb0169016800cd00cb01e600b101e201df016401da0160015f0027002600be00bd00bc00af002400b9) (by decide +kernel) (by decide +kernel)) (z432Ok.routeTo (v:=(q82xRight.drop 463)) (code:=0x021c021a021800e60216021502140213020c020a02080176017500df002c020502040203020200d501fc01fa01f8016f00d601f401f3016a01ec016c016b00d201e801e701e301650167016601dc016201610029002800c000bf015d002500ba00bb) (by decide +kernel) (by decide +kernel))
def z439 : Cubes := (q83xInput.drop 0)
theorem z439Ok : Cover pMidSix .post 78 z439 :=
  (q83xDone.slice (offset:=0) (m:=78) (by decide +kernel)).apply (z432Ok.routeTo (v:=(q83xLeft.drop 0)) (code:=0x009e009d0098015b015a0093008c00880087008400810079025c0077025a00230072006f025602550067025200620021005f024d024a01d5024501d201d1024201cf01cd01cb01c901c5023d01c401c301c2023b004c01bf01bd01bb001401b501b401b101af000f01aa0238004301a701a601a202350233022f022e003b02290189003a003900340226022502230221017e00ef000000b8002d021f) (by decide +kernel) (by decide +kernel)) (z432Ok.routeTo (v:=(q83xRight.drop 0)) (code:=0x00a200a1009c009b015c0094008d008f008e00860085007a025d0078025b007e007500740258025700680253006a00220061024e024b0247024601d401d3024301d001ce01cc01ca023f023e01c801c701c6023c004d01c001be01bc001501b801b701b201b0001001ac0239004401a8023701a30236023402320231022d022a018a003d003c00350228022702240222017f000100330038002e0220) (by decide +kernel) (by decide +kernel))
def z440 : Cubes := (q92xInput.drop 125)
theorem z440Ok : Cover pMidSix .post 96 z440 :=
  (q92xDone.slice (offset:=125) (m:=96) (by decide +kernel)).apply (z432Ok.routeTo (v:=(q92xLeft.drop 125)) (code:=0x0099009600950090014f00650250014d014c014a005a002002490248014501430055001f0140013f013d0244001e024102400139004e001a01c1013600190018013201300017001601b901b6012c012a01b3023a01240122001101ad01ab011c011a01170116000e000d01130111010e010d000c010b000800b60007022b0003018801870184000201810180002f00b4021d017d00e400e200e0017700dc00da00b300d701f500d301ee01e900ce00b201e401e000c7016301dd01db015e00ad) (by decide +kernel) (by decide +kernel)) (z432Ok.routeTo (v:=(q92xRight.drop 125)) (code:=0x009a0097015901570069006602510060005e014b005b014800580057014601440056014200530052013e013c013b0050004f013a001c001b013801370135013401330131012f01ba012e004a012d012b0048004701250123011e00b700ac011d011b01190118011501a9011401120110010f010c00420009004000fd022c000400ab0037003600f600b500aa003000ee021e00e700e500e300e1020e020600db00d801fd01f600d401ef01ea00cf00cc01e501e100c800c601de00c200c100ae) (by decide +kernel) (by decide +kernel))
def z441 : Cubes := (q102xInput.drop 9)
theorem z441Ok : Cover pMidSix .post 80 z441 :=
  (q102xDone.slice (offset:=9) (m:=80) (by decide +kernel)).apply (z432Ok.routeTo (v:=(q102xLeft.drop 9)) (code:=0x00a700a500a3009f015801d9015601d801d70155015401d60153007c0152025900710151006d02540150024f014e0149024c01470141001d0049012801260012012001ae004501a4010801070105010301a0000a019f019e019b019a010000fe019801970195019302300191018f0005018c018b00fb00f90185018200f7003100f400f200f000ec00ea00e8017a017900dd0173017201f200d000c900c400c3) (by decide +kernel) (by decide +kernel)) (z432Ok.routeTo (v:=(q102xRight.drop 9)) (code:=0x00a800a600a400a000920091008b008a0089008300820080007f007d007b007600730070006e006c006b00640063005d005c005900540051004b0129012700130121011f004601a5010a01090106010401a1000b01020041019d019c010100ff0199003f01960194003e019201900006018e018d00fc00fa0186018300f8003200f500f300f100ed00eb00e9017c017b00de0174020d00d100a900ca00c500b0) (by decide +kernel) (by decide +kernel))
def z442 : Cubes := z433.append 10 z434
theorem z442Ok : Cover pMidSix .post 16 z442 :=
  z433Ok.append z434Ok
def z443 : Cubes := z435.append 85 z436
theorem z443Ok : Cover pMidSix .post 90 z443 :=
  z435Ok.append z436Ok
def z444 : Cubes := z437.append 15 z438
theorem z444Ok : Cover pMidSix .post 64 z444 :=
  z437Ok.append z438Ok
def z445 : Cubes := z439.append 78 z440
theorem z445Ok : Cover pMidSix .post 174 z445 :=
  z439Ok.append z440Ok
def z446 : Cubes := z442.append 16 z443
theorem z446Ok : Cover pMidSix .post 106 z446 :=
  z442Ok.append z443Ok
def z447 : Cubes := z444.append 64 z445
theorem z447Ok : Cover pMidSix .post 238 z447 :=
  z444Ok.append z445Ok
def z448 : Cubes := z446.append 106 z447
theorem z448Ok : Cover pMidSix .post 344 z448 :=
  z446Ok.append z447Ok
def z449 : Cubes := z448.append 344 z441
theorem z449Ok : Cover pMidSix .post 424 z449 :=
  z448Ok.append z441Ok
def z450 : Cubes := (q47xInput.drop 159)
theorem z450Ok : Cover pMidSix .post 4 z450 :=
  (q47xDone.slice (a:=159) (m:=4) (by decide +kernel)).cover
def z451 : Cubes := (q62xInput.drop 85)
theorem z451Ok : Cover pMidSix .post 74 z451 :=
  (q62xDone.slice (a:=85) (m:=74) (by decide +kernel)).cover
def z452 : Cubes := (q64xInput.drop 10)
theorem z452Ok : Cover pMidSix .post 5 z452 :=
  (q64xDone.slice (a:=10) (m:=5) (by decide +kernel)).cover
def z453 : Cubes := (q65xInput.drop 35)
theorem z453Ok : Cover pMidSix .post 3 z453 :=
  (q65xDone.slice (a:=35) (m:=3) (by decide +kernel)).cover
def z454 : Cubes := (q83xInput.drop 78)
theorem z454Ok : Cover pMidSix .post 63 z454 :=
  (q83xDone.slice (offset:=78) (m:=63) (by decide +kernel)).apply (z449Ok.routeTo (v:=(q83xLeft.drop 78)) (code:=0x005a00550054004c0049003f0156002f01980026014a01470146013f00c9018b0132001f012e012900c1001c0017017c017a011c0013017301720171016e00b7011800b40115016a0010011200b000af0111000b016000a7010d015d009f0109010800930105008d01020101008600fe015800fa008100f9006b000a007a) (by decide +kernel) (by decide +kernel)) (z449Ok.routeTo (v:=(q83xRight.drop 78)) (code:=0x005b005900580052004b004201570034019b0029014b014d014c01400004002101330020012f012a0185001d0018017d017b017e0019017601750174016f011a017001170116016b0168011300b2011400b5000c0161010f010e015e00a2010a010b00970106008f01030104008800ff015900fb00fd00fc0080007f007c) (by decide +kernel) (by decide +kernel))
def z455 : Cubes := (q92xInput.drop 221)
theorem z455Ok : Cover pMidSix .post 100 z455 :=
  (q92xDone.slice (offset:=221) (m:=100) (by decide +kernel)).apply (z449Ok.routeTo (v:=(q92xLeft.drop 221)) (code:=0x00780077007600750074007300720071007001a701a601a501a40046006f0040003b0155003901a30035015401a10032019f019e00ed019c019900ea00e9002b002a019500e4019301520151019100270008006e0150014f014e018f018e0149018d0143000500d700d200d100cc01890003018600c4006d011e000101820180017f0178017700160014011b00ba016c00b8001100b3016600b100ad0110016300aa00a800a6015f00a300a0009d01070098009400910090008e008b010000840082007d007b00f8) (by decide +kernel) (by decide +kernel)) (z449Ok.routeTo (v:=(q92xRight.drop 221)) (code:=0x00640063006200610060005f005e005d005c00530051004a004800f600430041003c00f3003a00f2003601a200f1003301a000ee002e019d019a00ec00eb002c000900e600e5019400e300e2019200e100e00025006800df00de0190002400dd006700db018c00d8002300d300ce018a01880187012b001e018400020183018100bd017900bc00000015001200bb016d011900b601690167016500ae00ac0164016200a9010c00a500a400a1009e009c009900950092015c015b008c008a00850083007e006a0079) (by decide +kernel) (by decide +kernel))
def z456 : Cubes := (q102xInput.drop 89)
theorem z456Ok : Cover pMidSix .post 49 z456 :=
  (q102xDone.slice (offset:=89) (m:=49) (by decide +kernel)).apply (z449Ok.routeTo (v:=(q102xLeft.drop 89)) (code:=0x0056004f004d00f7004400f500f4003700f000ef00e8019701960153014800060144014200d900d500d4013c00cf013a013800cd00ca0136013400c7013000c5012c00c201270125012300bf0121011f001a00be00b900ab000d009a0096015a0087) (by decide +kernel) (by decide +kernel)) (z449Ok.routeTo (v:=(q102xRight.drop 89)) (code:=0x00570050004e00470045003e003d003800310030002d006900e7002800dc0007014500da014100d6013e013d00d0013b0139002200cb0137013500c8013100c6012d00c301280126012400c001220120001b011d006c000f000e009b006600890065) (by decide +kernel) (by decide +kernel))
def z457 : Cubes := z450.append 4 z451
theorem z457Ok : Cover pMidSix .post 78 z457 :=
  z450Ok.append z451Ok
def z458 : Cubes := z452.append 5 z453
theorem z458Ok : Cover pMidSix .post 8 z458 :=
  z452Ok.append z453Ok
def z459 : Cubes := z454.append 63 z455
theorem z459Ok : Cover pMidSix .post 163 z459 :=
  z454Ok.append z455Ok
def z460 : Cubes := z457.append 78 z458
theorem z460Ok : Cover pMidSix .post 86 z460 :=
  z457Ok.append z458Ok
def z461 : Cubes := z459.append 163 z456
theorem z461Ok : Cover pMidSix .post 212 z461 :=
  z459Ok.append z456Ok
def z462 : Cubes := z460.append 86 z461
theorem z462Ok : Cover pMidSix .post 298 z462 :=
  z460Ok.append z461Ok
def z463 : Cubes := (q62xInput.drop 159)
theorem z463Ok : Cover pMidSix .post 87 z463 :=
  (q62xDone.slice (a:=159) (m:=87) (by decide +kernel)).cover
def z464 : Cubes := (q64xInput.drop 15)
theorem z464Ok : Cover pMidSix .post 4 z464 :=
  (q64xDone.slice (a:=15) (m:=4) (by decide +kernel)).cover
def z465 : Cubes := (q65xInput.drop 38)
theorem z465Ok : Cover pMidSix .post 6 z465 :=
  (q65xDone.slice (a:=38) (m:=6) (by decide +kernel)).cover
def z466 : Cubes := (q83xInput.drop 141)
theorem z466Ok : Cover pMidSix .post 52 z466 :=
  (q83xDone.slice (offset:=141) (m:=52) (by decide +kernel)).apply (z462Ok.routeTo (v:=(q83xLeft.drop 141)) (code:=0x003f003e00390035003100ee00ec002600e8001d001c00e200e100e000db00da00d400d300d2011b0114010d00bf00be0000000d000c000b010200bc005500b700b600b400b100b000ad00ac00ab0004006a00a7006700a300a200fb009f009c009b00f900980096) (by decide +kernel) (by decide +kernel)) (z462Ok.routeTo (v:=(q83xRight.drop 141)) (code:=0x00430042003c003a003400ef00ed002d00e90122001e00e500e400e300de00dd00d700d600d500cb00c6011100c100c00010000f000e001101060105000700b900b80101007700b2007100ae00af006b00a900a800a500a400a600fc00a0009d009e00fa00990097) (by decide +kernel) (by decide +kernel))
def z467 : Cubes := (q92xInput.drop 321)
theorem z467Ok : Cover pMidSix .post 66 z467 :=
  (q92xDone.slice (offset:=321) (m:=66) (by decide +kernel)).apply (z462Ok.routeTo (v:=(q92xLeft.drop 321)) (code:=0x00f800f700f600f500f400f300f200f10044004000f00094012900360032009000ea008f00220123001f0120001b011f0017011d011c001600cf00ce00ca0003001300c80117011500120112010e0001010b010900bd01070103007f00ba007c00b500b3007800760074006d00aa0068006500a100620060009a005d005b005900950053) (by decide +kernel) (by decide +kernel)) (z462Ok.routeTo (v:=(q92xRight.drop 321)) (code:=0x004d004c004b004a004900480047004600450041003d003b003800920033002c002500240023012400200121008d008c0018011e0052008b001500510050011a0014004f0118011600020113010f0086010c010a000a0108010400bb0100007d007b007a007900ff0075006e006c00690066006400630061005f005e005c005a00560054) (by decide +kernel) (by decide +kernel))
def z468 : Cubes := (q102xInput.drop 138)
theorem z468Ok : Cover pMidSix .post 31 z468 :=
  (q102xDone.slice (offset:=138) (m:=31) (by decide +kernel)).apply (z462Ok.routeTo (v:=(q102xLeft.drop 138)) (code:=0x0093012801270091002a012600eb012500e700e600df00dc00d800d000cc00c9008800c700c500c300c20084008200810080007e0072006f00fe00fd0057) (by decide +kernel) (by decide +kernel)) (z462Ok.routeTo (v:=(q102xRight.drop 138)) (code:=0x00370030002f002e002b002900280027008e0021001a001900d900d100cd008a00890119008700c401100085008300090008004e00730070000600050058) (by decide +kernel) (by decide +kernel))
def z469 : Cubes := z463.append 87 z464
theorem z469Ok : Cover pMidSix .post 91 z469 :=
  z463Ok.append z464Ok
def z470 : Cubes := z465.append 6 z466
theorem z470Ok : Cover pMidSix .post 58 z470 :=
  z465Ok.append z466Ok
def z471 : Cubes := z467.append 66 z468
theorem z471Ok : Cover pMidSix .post 97 z471 :=
  z467Ok.append z468Ok
def z472 : Cubes := z469.append 91 z470
theorem z472Ok : Cover pMidSix .post 149 z472 :=
  z469Ok.append z470Ok
def z473 : Cubes := z472.append 149 z471
theorem z473Ok : Cover pMidSix .post 246 z473 :=
  z472Ok.append z471Ok
def z474 : Cubes := (q62xInput.drop 246)
theorem z474Ok : Cover pMidSix .post 10 z474 :=
  (q62xDone.slice (a:=246) (m:=10) (by decide +kernel)).cover
def z475 : Cubes := (q63xInput.drop 0)
theorem z475Ok : Cover pMidSix .post 113 z475 :=
  (q63xDone.slice (a:=0) (m:=113) (by decide +kernel)).cover
def z476 : Cubes := (q64xInput.drop 19)
theorem z476Ok : Cover pMidSix .post 10 z476 :=
  (q64xDone.slice (a:=19) (m:=10) (by decide +kernel)).cover
def z477 : Cubes := (q65xInput.drop 44)
theorem z477Ok : Cover pMidSix .post 2 z477 :=
  (q65xDone.slice (a:=44) (m:=2) (by decide +kernel)).cover
def z478 : Cubes := (q83xInput.drop 193)
theorem z478Ok : Cover pMidSix .post 39 z478 :=
  (q83xDone.slice (offset:=193) (m:=39) (by decide +kernel)).apply (z473Ok.routeTo (v:=(q83xLeft.drop 193)) (code:=0x0030002200cd00940093002100ca00ee001300c100c000bb00e6000400e300b3008000b200e100b000df00ad007c007b007a00dd00aa007600a700a600a300da00a100d8005e009e009b0098005c) (by decide +kernel) (by decide +kernel)) (z473Ok.routeTo (v:=(q83xRight.drop 193)) (code:=0x0031002500ce00280027002600cb00f2001700ec00c200be00e7000500e400b400b700b600e200b100e000ae00030002000100de00ab00dc00a800a900a400db00a200d90000009f009c009900d7) (by decide +kernel) (by decide +kernel))
def z479 : Cubes := (q92xInput.drop 387)
theorem z479Ok : Cover pMidSix .post 70 z479 :=
  (q92xDone.slice (offset:=387) (m:=70) (by decide +kernel)).apply (z473Ok.routeTo (v:=(q92xLeft.drop 387)) (code:=0x0055005300d60050004e00d5004b004900d40046004400d30041003f00d2003c003a00d10037003500d00032002e00cf0029002300cc0092001d0090008f00f300f1008e00ef00c600c400c30089000e00eb00ea00e900bd00bc00e8000800ba00b800e500b500af007d00ac0077007400a50071006f00a0006b0069009d00660065009a0063009700960095) (by decide +kernel) (by decide +kernel)) (z473Ok.routeTo (v:=(q92xRight.drop 387)) (code:=0x0056005400520051004f004d004c004a004800470045004300420040003e003d003b00390038003600340033002f002d002a00240020001f001e001600c800f4001500c700f00012001100c5008b000f000b000a00bf0060005a008200090007005900810058007f007e007900780075007300720070006e006c006a00680067005d0064005700620061005b) (by decide +kernel) (by decide +kernel))
def z480 : Cubes := (q102xInput.drop 169)
theorem z480Ok : Cover pMidSix .post 14 z480 :=
  (q102xDone.slice (offset:=169) (m:=14) (by decide +kernel)).apply (z473Ok.routeTo (v:=(q102xLeft.drop 169)) (code:=0x002b00f500c900910018008d00ed008a0087000c0085008300b9006d) (by decide +kernel) (by decide +kernel)) (z473Ok.routeTo (v:=(q102xRight.drop 169)) (code:=0x002c001c001b001a00190014008c00100088000d008600840006005f) (by decide +kernel) (by decide +kernel))
def z481 : Cubes := z474.append 10 z475
theorem z481Ok : Cover pMidSix .post 123 z481 :=
  z474Ok.append z475Ok
def z482 : Cubes := z476.append 10 z477
theorem z482Ok : Cover pMidSix .post 12 z482 :=
  z476Ok.append z477Ok
def z483 : Cubes := z478.append 39 z479
theorem z483Ok : Cover pMidSix .post 109 z483 :=
  z478Ok.append z479Ok
def z484 : Cubes := z481.append 123 z482
theorem z484Ok : Cover pMidSix .post 135 z484 :=
  z481Ok.append z482Ok
def z485 : Cubes := z483.append 109 z480
theorem z485Ok : Cover pMidSix .post 123 z485 :=
  z483Ok.append z480Ok
def z486 : Cubes := z484.append 135 z485
theorem z486Ok : Cover pMidSix .post 258 z486 :=
  z484Ok.append z485Ok
def z487 : Cubes := (q63xInput.drop 113)
theorem z487Ok : Cover pMidSix .post 45 z487 :=
  (q63xDone.slice (a:=113) (m:=45) (by decide +kernel)).cover
def z488 : Cubes := (q64xInput.drop 29)
theorem z488Ok : Cover pMidSix .post 2 z488 :=
  (q64xDone.slice (a:=29) (m:=2) (by decide +kernel)).cover
def z489 : Cubes := (q65xInput.drop 46)
theorem z489Ok : Cover pMidSix .post 2 z489 :=
  (q65xDone.slice (a:=46) (m:=2) (by decide +kernel)).cover
def z490 : Cubes := (q83xInput.drop 232)
theorem z490Ok : Cover pMidSix .post 17 z490 :=
  (q83xDone.slice (offset:=232) (m:=17) (by decide +kernel)).apply (z486Ok.routeTo (v:=(q83xLeft.drop 232)) (code:=0x003400ad0019001200d300d200d100f900a000bf00bc00b900f4007b00b600b30086) (by decide +kernel) (by decide +kernel)) (z486Ok.routeTo (v:=(q83xRight.drop 232)) (code:=0x0037002b001d001a00d600d500d400fb00c100c000bd00ba008c008b00b700b400b1) (by decide +kernel) (by decide +kernel))
def z491 : Cubes := (q92xInput.drop 457)
theorem z491Ok : Cover pMidSix .post 55 z491 :=
  (q92xDone.slice (offset:=457) (m:=55) (by decide +kernel)).apply (z486Ok.routeTo (v:=(q92xLeft.drop 457)) (code:=0x005600e8004b00e5004000e2003300df0026002500dc001b00db00ac00ab00d900d700a700ff00fd00fc000b00d000cf00ce00fa00cd00a300f800cb00ca00c900c800c600c5000300c400c2009e009c009a0098009600be0093009100bb008f008e00b800b500b200b000af00ae) (by decide +kernel) (by decide +kernel)) (z486Ok.routeTo (v:=(q92xRight.drop 457)) (code:=0x0057004f004c0044004100390035002c00280027001e001c0101001800da000f000c00d8010000fe00a600a50006008400830082008100a400cc0080007f00f7007e00f600a20004000200a1009f009d009b009900970095009400920090007d007c008d008a0089008800870085) (by decide +kernel) (by decide +kernel))
def z492 : Cubes := (q93xInput.drop 0)
theorem z492Ok : Cover pMidSix .post 6 z492 :=
  (q93xDone.slice (offset:=0) (m:=6) (by decide +kernel)).apply (z486Ok.routeTo (v:=(q93xLeft.drop 0)) (code:=0x007700f1006c00ee006100eb) (by decide +kernel) (by decide +kernel)) (z486Ok.routeTo (v:=(q93xRight.drop 0)) (code:=0x00780070006d00650062005a) (by decide +kernel) (by decide +kernel))
def z493 : Cubes := (q102xInput.drop 183)
theorem z493Ok : Cover pMidSix .post 51 z493 :=
  (q102xDone.slice (offset:=183) (m:=51) (by decide +kernel)).apply (z486Ok.routeTo (v:=(q102xLeft.drop 183)) (code:=0x00f300f200750073007100f000ef006a0068006600ed00ec005f005d005b00ea00e900540052005000e700e600490047004500e400e3003e003c003a00e100e00031002f002d00de00dd00230021001f00aa00a900a800130010000d0009000700c700f500c3) (by decide +kernel) (by decide +kernel)) (z486Ok.routeTo (v:=(q102xRight.drop 183)) (code:=0x007a0079007600740072006f006e006b00690067006400630060005e005c00590058005500530051004e004d004a0048004600430042003f003d003b0038003600320030002e002a002900240022002000170016001500140011000e000a0008000500010000) (by decide +kernel) (by decide +kernel))
def z494 : Cubes := z487.append 45 z488
theorem z494Ok : Cover pMidSix .post 47 z494 :=
  z487Ok.append z488Ok
def z495 : Cubes := z489.append 2 z490
theorem z495Ok : Cover pMidSix .post 19 z495 :=
  z489Ok.append z490Ok
def z496 : Cubes := z491.append 55 z492
theorem z496Ok : Cover pMidSix .post 61 z496 :=
  z491Ok.append z492Ok
def z497 : Cubes := z494.append 47 z495
theorem z497Ok : Cover pMidSix .post 66 z497 :=
  z494Ok.append z495Ok
def z498 : Cubes := z496.append 61 z493
theorem z498Ok : Cover pMidSix .post 112 z498 :=
  z496Ok.append z493Ok
def z499 : Cubes := z497.append 66 z498
theorem z499Ok : Cover pMidSix .post 178 z499 :=
  z497Ok.append z498Ok
def z500 : Cubes := (q63xInput.drop 158)
theorem z500Ok : Cover pMidSix .post 16 z500 :=
  (q63xDone.slice (a:=158) (m:=16) (by decide +kernel)).cover
def z501 : Cubes := (q64xInput.drop 31)
theorem z501Ok : Cover pMidSix .post 4 z501 :=
  (q64xDone.slice (a:=31) (m:=4) (by decide +kernel)).cover
def z502 : Cubes := (q65xInput.drop 48)
theorem z502Ok : Cover pMidSix .post 1 z502 :=
  (q65xDone.slice (a:=48) (m:=1) (by decide +kernel)).cover
def z503 : Cubes := (q83xInput.drop 249)
theorem z503Ok : Cover pMidSix .post 28 z503 :=
  (q83xDone.slice (offset:=249) (m:=28) (by decide +kernel)).apply (z499Ok.routeTo (v:=(q83xLeft.drop 249)) (code:=0x00b000ab00a600a1009c00970092008d006b006a00030001003b0064005f005e005a008100570056007f00520030004f0038004b00480034) (by decide +kernel) (by decide +kernel)) (z499Ok.routeTo (v:=(q83xRight.drop 249)) (code:=0x00b100ac00a700a2009d00980093008e006d006c008400020066006500610060005b00580059005c00800053000000500051004c00490035) (by decide +kernel) (by decide +kernel))
def z504 : Cubes := (q93xInput.drop 6)
theorem z504Ok : Cover pMidSix .post 42 z504 :=
  (q93xDone.slice (offset:=6) (m:=42) (by decide +kernel)).apply (z499Ok.routeTo (v:=(q93xLeft.drop 6)) (code:=0x00ae0028007d00a90023007b00a4001e0079009f00190077009a001400750095000f00730090000b00710009008b0006006e003f008800860004006900830062005d0054004d004a004700460045004400430042) (by decide +kernel) (by decide +kernel)) (z499Ok.routeTo (v:=(q93xRight.drop 6)) (code:=0x00af002900ad00aa002400a800a5001f00a300a0001a009e009b001500990096001000940091000c008f000a008c0007008a000500890087003e008500630082003a0055004e00370036003300320031002d002f) (by decide +kernel) (by decide +kernel))
def z505 : Cubes := (q102xInput.drop 234)
theorem z505Ok : Cover pMidSix .post 19 z505 :=
  (q102xDone.slice (offset:=234) (m:=19) (by decide +kernel)).apply (z499Ok.routeTo (v:=(q102xLeft.drop 234)) (code:=0x002b007e0026007c0021007a001c00780017007600120074000d00720040006f0067003c0039) (by decide +kernel) (by decide +kernel)) (z499Ok.routeTo (v:=(q102xRight.drop 234)) (code:=0x002c002a0027002500220020001d001b0018001600130011000e0041000800700068003d002e) (by decide +kernel) (by decide +kernel))
def z506 : Cubes := z500.append 16 z501
theorem z506Ok : Cover pMidSix .post 20 z506 :=
  z500Ok.append z501Ok
def z507 : Cubes := z502.append 1 z503
theorem z507Ok : Cover pMidSix .post 29 z507 :=
  z502Ok.append z503Ok
def z508 : Cubes := z504.append 42 z505
theorem z508Ok : Cover pMidSix .post 61 z508 :=
  z504Ok.append z505Ok
def z509 : Cubes := z506.append 20 z507
theorem z509Ok : Cover pMidSix .post 49 z509 :=
  z506Ok.append z507Ok
def z510 : Cubes := z509.append 49 z508
theorem z510Ok : Cover pMidSix .post 110 z510 :=
  z509Ok.append z508Ok
def z511 : Cubes := (q64xInput.drop 35)
theorem z511Ok : Cover pMidSix .post 5 z511 :=
  (q64xDone.slice (a:=35) (m:=5) (by decide +kernel)).cover
def z512 : Cubes := (q67xInput.drop 0)
theorem z512Ok : Cover pMidSix .post 10 z512 :=
  (q67xDone.slice (a:=0) (m:=10) (by decide +kernel)).cover
def z513 : Cubes := (q83xInput.drop 277)
theorem z513Ok : Cover pMidSix .post 5 z513 :=
  (q83xDone.slice (offset:=277) (m:=5) (by decide +kernel)).apply (z510Ok.routeTo (v:=(q83xLeft.drop 277)) (code:=0x001f001e005b00130019) (by decide +kernel) (by decide +kernel)) (z510Ok.routeTo (v:=(q83xRight.drop 277)) (code:=0x0020003a001c001a001b) (by decide +kernel) (by decide +kernel))
def z514 : Cubes := (q93xInput.drop 48)
theorem z514Ok : Cover pMidSix .post 46 z514 :=
  (q93xDone.slice (offset:=48) (m:=46) (by decide +kernel)).apply (z510Ok.routeTo (v:=(q93xLeft.drop 48)) (code:=0x000e0030005a0058000c002f00570055000a002e005400520008002d0051004f0006002c004e004c0004002b004b00490002002a00480046002900440042003f003d005d005c0023003b003900380037003600350034003300320031) (by decide +kernel) (by decide +kernel)) (z510Ok.routeTo (v:=(q93xRight.drop 48)) (code:=0x000f006d006c0059000d006b006a0056000b0069006800530009006700660050000700650064004d000500630062004a0003006100600047005f005e00430040003e002600250024003c001d00180017001600150012001100100014) (by decide +kernel) (by decide +kernel))
def z515 : Cubes := (q102xInput.drop 253)
theorem z515Ok : Cover pMidSix .post 4 z515 :=
  (q102xDone.slice (offset:=253) (m:=4) (by decide +kernel)).apply (z510Ok.routeTo (v:=(q102xLeft.drop 253)) (code:=0x0045004100270021) (by decide +kernel) (by decide +kernel)) (z510Ok.routeTo (v:=(q102xRight.drop 253)) (code:=0x0001000000280022) (by decide +kernel) (by decide +kernel))
def z516 : Cubes := z511.append 5 z512
theorem z516Ok : Cover pMidSix .post 15 z516 :=
  z511Ok.append z512Ok
def z517 : Cubes := z513.append 5 z514
theorem z517Ok : Cover pMidSix .post 51 z517 :=
  z513Ok.append z514Ok
def z518 : Cubes := z516.append 15 z517
theorem z518Ok : Cover pMidSix .post 66 z518 :=
  z516Ok.append z517Ok
def z519 : Cubes := z518.append 66 z515
theorem z519Ok : Cover pMidSix .post 70 z519 :=
  z518Ok.append z515Ok
def z520 : Cubes := (q63xInput.drop 174)
theorem z520Ok : Cover pMidSix .post 2 z520 :=
  (q63xDone.slice (a:=174) (m:=2) (by decide +kernel)).cover
def z521 : Cubes := (q64xInput.drop 40)
theorem z521Ok : Cover pMidSix .post 2 z521 :=
  (q64xDone.slice (a:=40) (m:=2) (by decide +kernel)).cover
def z522 : Cubes := (q67xInput.drop 10)
theorem z522Ok : Cover pMidSix .post 5 z522 :=
  (q67xDone.slice (a:=10) (m:=5) (by decide +kernel)).cover
def z523 : Cubes := (q83xInput.drop 282)
theorem z523Ok : Cover pMidSix .post 4 z523 :=
  (q83xDone.slice (offset:=282) (m:=4) (by decide +kernel)).apply (z519Ok.routeTo (v:=(q83xLeft.drop 282)) (code:=0x001f001300100015) (by decide +kernel) (by decide +kernel)) (z519Ok.routeTo (v:=(q83xRight.drop 282)) (code:=0x0020004200110016) (by decide +kernel) (by decide +kernel))
def z524 : Cubes := (q93xInput.drop 94)
theorem z524Ok : Cover pMidSix .post 26 z524 :=
  (q93xDone.slice (offset:=94) (m:=26) (by decide +kernel)).apply (z519Ok.routeTo (v:=(q93xLeft.drop 94)) (code:=0x0040003e003c003a00380036003400320030002e002c002a002800260025002300430021001d001c001b001a0019001800170014) (by decide +kernel) (by decide +kernel)) (z519Ok.routeTo (v:=(q93xRight.drop 94)) (code:=0x0041003f003d003b00390037003500330031002f002d002b002900270045002400440022001e0012000f00040003000200010000) (by decide +kernel) (by decide +kernel))
def z525 : Cubes := (q102xInput.drop 257)
theorem z525Ok : Cover pMidSix .post 5 z525 :=
  (q102xDone.slice (offset:=257) (m:=5) (by decide +kernel)).apply (z519Ok.routeTo (v:=(q102xLeft.drop 257)) (code:=0x000d000b000900070005) (by decide +kernel) (by decide +kernel)) (z519Ok.routeTo (v:=(q102xRight.drop 257)) (code:=0x000e000c000a00080006) (by decide +kernel) (by decide +kernel))
def z526 : Cubes := z520.append 2 z521
theorem z526Ok : Cover pMidSix .post 4 z526 :=
  z520Ok.append z521Ok
def z527 : Cubes := z522.append 5 z523
theorem z527Ok : Cover pMidSix .post 9 z527 :=
  z522Ok.append z523Ok
def z528 : Cubes := z524.append 26 z525
theorem z528Ok : Cover pMidSix .post 31 z528 :=
  z524Ok.append z525Ok
def z529 : Cubes := z526.append 4 z527
theorem z529Ok : Cover pMidSix .post 13 z529 :=
  z526Ok.append z527Ok
def z530 : Cubes := z529.append 13 z528
theorem z530Ok : Cover pMidSix .post 44 z530 :=
  z529Ok.append z528Ok
def z531 : Cubes := (q63xInput.drop 176)
theorem z531Ok : Cover pMidSix .post 3 z531 :=
  (q63xDone.slice (a:=176) (m:=3) (by decide +kernel)).cover
def z532 : Cubes := (q64xInput.drop 42)
theorem z532Ok : Cover pMidSix .post 7 z532 :=
  (q64xDone.slice (a:=42) (m:=7) (by decide +kernel)).cover
def z533 : Cubes := (q83xInput.drop 286)
theorem z533Ok : Cover pMidSix .post 2 z533 :=
  (q83xDone.slice (offset:=286) (m:=2) (by decide +kernel)).apply (z530Ok.routeTo (v:=(q83xLeft.drop 286)) (code:=0x0010000e) (by decide +kernel) (by decide +kernel)) (z530Ok.routeTo (v:=(q83xRight.drop 286)) (code:=0x0011000f) (by decide +kernel) (by decide +kernel))
def z534 : Cubes := (q93xInput.drop 120)
theorem z534Ok : Cover pMidSix .post 19 z534 :=
  (q93xDone.slice (offset:=120) (m:=19) (by decide +kernel)).apply (z530Ok.routeTo (v:=(q93xLeft.drop 120)) (code:=0x002b0025002a0023002900210028001f0027001d001b0019001700150014001300120009000d) (by decide +kernel) (by decide +kernel)) (z530Ok.routeTo (v:=(q93xRight.drop 120)) (code:=0x000800260007002400060022000500200004001e001c001a00180016000c000b000a00030002) (by decide +kernel) (by decide +kernel))
def z535 : Cubes := (q102xInput.drop 262)
theorem z535Ok : Cover pMidSix .post 1 z535 :=
  (q102xDone.slice (offset:=262) (m:=1) (by decide +kernel)).apply (z530Ok.routeTo (v:=(q102xLeft.drop 262)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z530Ok.routeTo (v:=(q102xRight.drop 262)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z536 : Cubes := z531.append 3 z532
theorem z536Ok : Cover pMidSix .post 10 z536 :=
  z531Ok.append z532Ok
def z537 : Cubes := z533.append 2 z534
theorem z537Ok : Cover pMidSix .post 21 z537 :=
  z533Ok.append z534Ok
def z538 : Cubes := z536.append 10 z537
theorem z538Ok : Cover pMidSix .post 31 z538 :=
  z536Ok.append z537Ok
def z539 : Cubes := z538.append 31 z535
theorem z539Ok : Cover pMidSix .post 32 z539 :=
  z538Ok.append z535Ok
def z540 : Cubes := (q64xInput.drop 49)
theorem z540Ok : Cover pMidSix .post 11 z540 :=
  (q64xDone.slice (a:=49) (m:=11) (by decide +kernel)).cover
def z541 : Cubes := (q66xInput.drop 0)
theorem z541Ok : Cover pMidSix .post 3 z541 :=
  (q66xDone.slice (a:=0) (m:=3) (by decide +kernel)).cover
def z542 : Cubes := (q67xInput.drop 15)
theorem z542Ok : Cover pMidSix .post 2 z542 :=
  (q67xDone.slice (a:=15) (m:=2) (by decide +kernel)).cover
def z543 : Cubes := (q93xInput.drop 139)
theorem z543Ok : Cover pMidSix .post 16 z543 :=
  (q93xDone.slice (offset:=139) (m:=16) (by decide +kernel)).apply (z539Ok.routeTo (v:=(q93xLeft.drop 139)) (code:=0x001d001b00190017001500140013001200110010000f000e000b000a000d000c) (by decide +kernel) (by decide +kernel)) (z539Ok.routeTo (v:=(q93xRight.drop 139)) (code:=0x001e001c001a00180016001f0002000100000009000800070006000500040003) (by decide +kernel) (by decide +kernel))
def z544 : Cubes := z540.append 11 z541
theorem z544Ok : Cover pMidSix .post 14 z544 :=
  z540Ok.append z541Ok
def z545 : Cubes := z542.append 2 z543
theorem z545Ok : Cover pMidSix .post 18 z545 :=
  z542Ok.append z543Ok
def z546 : Cubes := z544.append 14 z545
theorem z546Ok : Cover pMidSix .post 32 z546 :=
  z544Ok.append z545Ok
def z547 : Cubes := (q64xInput.drop 60)
theorem z547Ok : Cover pMidSix .post 11 z547 :=
  (q64xDone.slice (a:=60) (m:=11) (by decide +kernel)).cover
def z548 : Cubes := (q66xInput.drop 3)
theorem z548Ok : Cover pMidSix .post 5 z548 :=
  (q66xDone.slice (a:=3) (m:=5) (by decide +kernel)).cover
def z549 : Cubes := (q93xInput.drop 155)
theorem z549Ok : Cover pMidSix .post 16 z549 :=
  (q93xDone.slice (offset:=155) (m:=16) (by decide +kernel)).apply (z546Ok.routeTo (v:=(q93xLeft.drop 155)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z546Ok.routeTo (v:=(q93xRight.drop 155)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z550 : Cubes := z547.append 11 z548
theorem z550Ok : Cover pMidSix .post 16 z550 :=
  z547Ok.append z548Ok
def z551 : Cubes := z550.append 16 z549
theorem z551Ok : Cover pMidSix .post 32 z551 :=
  z550Ok.append z549Ok
def z552 : Cubes := (q64xInput.drop 71)
theorem z552Ok : Cover pMidSix .post 11 z552 :=
  (q64xDone.slice (a:=71) (m:=11) (by decide +kernel)).cover
def z553 : Cubes := (q66xInput.drop 8)
theorem z553Ok : Cover pMidSix .post 5 z553 :=
  (q66xDone.slice (a:=8) (m:=5) (by decide +kernel)).cover
def z554 : Cubes := (q93xInput.drop 171)
theorem z554Ok : Cover pMidSix .post 16 z554 :=
  (q93xDone.slice (offset:=171) (m:=16) (by decide +kernel)).apply (z551Ok.routeTo (v:=(q93xLeft.drop 171)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z551Ok.routeTo (v:=(q93xRight.drop 171)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z555 : Cubes := z552.append 11 z553
theorem z555Ok : Cover pMidSix .post 16 z555 :=
  z552Ok.append z553Ok
def z556 : Cubes := z555.append 16 z554
theorem z556Ok : Cover pMidSix .post 32 z556 :=
  z555Ok.append z554Ok
def z557 : Cubes := (q64xInput.drop 82)
theorem z557Ok : Cover pMidSix .post 11 z557 :=
  (q64xDone.slice (a:=82) (m:=11) (by decide +kernel)).cover
def z558 : Cubes := (q66xInput.drop 13)
theorem z558Ok : Cover pMidSix .post 5 z558 :=
  (q66xDone.slice (a:=13) (m:=5) (by decide +kernel)).cover
def z559 : Cubes := (q93xInput.drop 187)
theorem z559Ok : Cover pMidSix .post 16 z559 :=
  (q93xDone.slice (offset:=187) (m:=16) (by decide +kernel)).apply (z556Ok.routeTo (v:=(q93xLeft.drop 187)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z556Ok.routeTo (v:=(q93xRight.drop 187)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z560 : Cubes := z557.append 11 z558
theorem z560Ok : Cover pMidSix .post 16 z560 :=
  z557Ok.append z558Ok
def z561 : Cubes := z560.append 16 z559
theorem z561Ok : Cover pMidSix .post 32 z561 :=
  z560Ok.append z559Ok
def z562 : Cubes := (q64xInput.drop 93)
theorem z562Ok : Cover pMidSix .post 11 z562 :=
  (q64xDone.slice (a:=93) (m:=11) (by decide +kernel)).cover
def z563 : Cubes := (q66xInput.drop 18)
theorem z563Ok : Cover pMidSix .post 5 z563 :=
  (q66xDone.slice (a:=18) (m:=5) (by decide +kernel)).cover
def z564 : Cubes := (q93xInput.drop 203)
theorem z564Ok : Cover pMidSix .post 16 z564 :=
  (q93xDone.slice (offset:=203) (m:=16) (by decide +kernel)).apply (z561Ok.routeTo (v:=(q93xLeft.drop 203)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z561Ok.routeTo (v:=(q93xRight.drop 203)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z565 : Cubes := z562.append 11 z563
theorem z565Ok : Cover pMidSix .post 16 z565 :=
  z562Ok.append z563Ok
def z566 : Cubes := z565.append 16 z564
theorem z566Ok : Cover pMidSix .post 32 z566 :=
  z565Ok.append z564Ok
def z567 : Cubes := (q93xInput.drop 219)
theorem z567Ok : Cover pMidSix .post 16 z567 :=
  (q93xDone.slice (offset:=219) (m:=16) (by decide +kernel)).apply (z566Ok.routeTo (v:=(q93xLeft.drop 219)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z566Ok.routeTo (v:=(q93xRight.drop 219)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z568 : Cubes := (q83xInput.drop 288)
theorem z568Ok : Cover pMidSix .post 8 z568 :=
  (q83xDone.slice (offset:=288) (m:=8) (by decide +kernel)).apply (z567Ok.routeTo (v:=(q83xLeft.drop 288)) (code:=0x000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z567Ok.routeTo (v:=(q83xRight.drop 288)) (code:=0x000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z569 : Cubes := (q83xInput.drop 296)
theorem z569Ok : Cover pMidSix .post 4 z569 :=
  (q83xDone.slice (offset:=296) (m:=4) (by decide +kernel)).apply (z568Ok.routeTo (v:=(q83xLeft.drop 296)) (code:=0x0006000400020000) (by decide +kernel) (by decide +kernel)) (z568Ok.routeTo (v:=(q83xRight.drop 296)) (code:=0x0007000500030001) (by decide +kernel) (by decide +kernel))
def z570 : Cubes := (q83xInput.drop 300)
theorem z570Ok : Cover pMidSix .post 2 z570 :=
  (q83xDone.slice (offset:=300) (m:=2) (by decide +kernel)).apply (z569Ok.routeTo (v:=(q83xLeft.drop 300)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z569Ok.routeTo (v:=(q83xRight.drop 300)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z571 : Cubes := (q83xInput.drop 302)
theorem z571Ok : Cover pMidSix .post 1 z571 :=
  (q83xDone.slice (offset:=302) (m:=1) (by decide +kernel)).apply (z570Ok.routeTo (v:=(q83xLeft.drop 302)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z570Ok.routeTo (v:=(q83xRight.drop 302)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
theorem complete : Certified pMidSix .post (start pMidSix .post) :=
  z571Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenSixPost
