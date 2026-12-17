import FreeOrder.FullInfo.MidTenPost.B0001
import FreeOrder.FullInfo.MidTenPost.B0002
import FreeOrder.FullInfo.MidTenPost.B0003
import FreeOrder.FullInfo.MidTenPost.B0004
import FreeOrder.FullInfo.MidTenPost.B0005
import FreeOrder.FullInfo.MidTenPost.B0006
import FreeOrder.FullInfo.MidTenPost.B0007
import FreeOrder.FullInfo.MidTenPost.B0008
import FreeOrder.FullInfo.MidTenPost.B0009
import FreeOrder.FullInfo.MidTenPost.B0010
import FreeOrder.FullInfo.MidTenPost.B0011
import FreeOrder.FullInfo.MidTenPost.B0012
import FreeOrder.FullInfo.MidTenPost.B0013
import FreeOrder.FullInfo.MidTenPost.B0014
import FreeOrder.FullInfo.MidTenPost.B0015
import FreeOrder.FullInfo.MidTenPost.B0016
import FreeOrder.FullInfo.MidTenPost.B0017
import FreeOrder.FullInfo.MidTenPost.B0018
import FreeOrder.FullInfo.MidTenPost.B0019
import FreeOrder.FullInfo.MidTenPost.B0020
import FreeOrder.FullInfo.MidTenPost.B0021
import FreeOrder.FullInfo.MidTenPost.B0022
import FreeOrder.FullInfo.MidTenPost.B0023
import FreeOrder.FullInfo.MidTenPost.B0024
import FreeOrder.FullInfo.MidTenPost.B0025
import FreeOrder.FullInfo.MidTenPost.B0026
import FreeOrder.FullInfo.MidTenPost.B0027
import FreeOrder.FullInfo.MidTenPost.B0028
import FreeOrder.FullInfo.MidTenPost.B0029
import FreeOrder.FullInfo.MidTenPost.B0030
import FreeOrder.FullInfo.MidTenPost.B0031
import FreeOrder.FullInfo.MidTenPost.B0032
import FreeOrder.FullInfo.MidTenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidTenPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q1xInput.drop 0)
theorem z1Ok : Solved pMidTen .post 69 11 z1 :=
  (q1xDone.slice (a:=0) (m:=11) (by decide +kernel)).of_first
def z2 : Cubes := (q10xInput.drop 0)
theorem z2Ok : Solved pMidTen .post 69 11 z2 :=
  (q10xDone.slice (a:=0) (m:=11) (by decide +kernel)).of_first
def z3 : Cubes := z1.append 11 z2
theorem z3Ok : Solved pMidTen .post 69 22 z3 :=
  z1Ok.append z2Ok
def z4 : Cubes := (q1xInput.drop 11)
theorem z4Ok : Solved pMidTen .post 70 37 z4 :=
  (q1xDone.slice (a:=11) (m:=37) (by decide +kernel)).of_first
def z5 : Cubes := (q10xInput.drop 11)
theorem z5Ok : Solved pMidTen .post 70 28 z5 :=
  (q10xDone.slice (a:=11) (m:=28) (by decide +kernel)).of_first
def z6 : Cubes := (q20xInput.drop 0)
theorem z6Ok : Solved pMidTen .post 70 1 z6 :=
  (q20xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z3Ok.routeTo (v:=(q20xLeft.drop 0)) (code:=0x0011) (by decide +kernel) (by decide +kernel)) (z3Ok.routeTo (v:=(q20xRight.drop 0)) (code:=0x0008) (by decide +kernel) (by decide +kernel))
def z7 : Cubes := (q28xInput.drop 0)
theorem z7Ok : Solved pMidTen .post 70 10 z7 :=
  (q28xDone.slice (offset:=0) (m:=10) (by decide +kernel)).apply (z3Ok.routeTo (v:=(q28xLeft.drop 0)) (code:=0x00150014001300120010000f000e000d000c000b) (by decide +kernel) (by decide +kernel)) (z3Ok.routeTo (v:=(q28xRight.drop 0)) (code:=0x000a000900070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z8 : Cubes := z4.append 37 z5
theorem z8Ok : Solved pMidTen .post 70 65 z8 :=
  z4Ok.append z5Ok
def z9 : Cubes := z6.append 1 z7
theorem z9Ok : Solved pMidTen .post 70 11 z9 :=
  z6Ok.append z7Ok
def z10 : Cubes := z8.append 65 z9
theorem z10Ok : Solved pMidTen .post 70 76 z10 :=
  z8Ok.append z9Ok
def z11 : Cubes := (q1xInput.drop 48)
theorem z11Ok : Solved pMidTen .post 71 46 z11 :=
  (q1xDone.slice (a:=48) (m:=46) (by decide +kernel)).of_first
def z12 : Cubes := (q10xInput.drop 39)
theorem z12Ok : Solved pMidTen .post 71 34 z12 :=
  (q10xDone.slice (a:=39) (m:=34) (by decide +kernel)).of_first
def z13 : Cubes := (q20xInput.drop 1)
theorem z13Ok : Solved pMidTen .post 71 27 z13 :=
  (q20xDone.slice (offset:=1) (m:=27) (by decide +kernel)).apply (z10Ok.routeTo (v:=(q20xLeft.drop 1)) (code:=0x0040003f003e003d003b003a00390038004a0037003600350032003100300047004600450044002f002e002d002b002a002900270042) (by decide +kernel) (by decide +kernel)) (z10Ok.routeTo (v:=(q20xRight.drop 1)) (code:=0x002200210020001f003c004b001c001b001a001e001d0019004900480016001500140010000f000e000d000c002c0043000900080007) (by decide +kernel) (by decide +kernel))
def z14 : Cubes := (q24xInput.drop 0)
theorem z14Ok : Solved pMidTen .post 71 11 z14 :=
  (q24xDone.slice (offset:=0) (m:=11) (by decide +kernel)).apply (z10Ok.routeTo (v:=(q24xLeft.drop 0)) (code:=0x00230017001200330011000a00050004002500020000) (by decide +kernel) (by decide +kernel)) (z10Ok.routeTo (v:=(q24xRight.drop 0)) (code:=0x00240018001300340041000b00060028002600030001) (by decide +kernel) (by decide +kernel))
def z15 : Cubes := z11.append 46 z12
theorem z15Ok : Solved pMidTen .post 71 80 z15 :=
  z11Ok.append z12Ok
def z16 : Cubes := z13.append 27 z14
theorem z16Ok : Solved pMidTen .post 71 38 z16 :=
  z13Ok.append z14Ok
def z17 : Cubes := z15.append 80 z16
theorem z17Ok : Solved pMidTen .post 71 118 z17 :=
  z15Ok.append z16Ok
def z18 : Cubes := (q1xInput.drop 94)
theorem z18Ok : Solved pMidTen .post 72 58 z18 :=
  (q1xDone.slice (a:=94) (m:=58) (by decide +kernel)).of_first
def z19 : Cubes := (q10xInput.drop 73)
theorem z19Ok : Solved pMidTen .post 72 53 z19 :=
  (q10xDone.slice (a:=73) (m:=53) (by decide +kernel)).of_first
def z20 : Cubes := (q20xInput.drop 28)
theorem z20Ok : Solved pMidTen .post 72 17 z20 :=
  (q20xDone.slice (offset:=28) (m:=17) (by decide +kernel)).apply (z17Ok.routeTo (v:=(q20xLeft.drop 28)) (code:=0x004f004e004d0075004c004b003e003d003c00370036006e00340031006b002f002e) (by decide +kernel) (by decide +kernel)) (z17Ok.routeTo (v:=(q20xRight.drop 28)) (code:=0x002d002c002b002a0029002800140070000f0038006f0009006d006c000500020001) (by decide +kernel) (by decide +kernel))
def z21 : Cubes := (q24xInput.drop 11)
theorem z21Ok : Solved pMidTen .post 72 25 z21 :=
  (q24xDone.slice (offset:=11) (m:=25) (by decide +kernel)).apply (z17Ok.routeTo (v:=(q24xLeft.drop 11)) (code:=0x0069002700240022001f001e00660064006200460060001b00170015005e005c005a00580012005600110053000e00510008) (by decide +kernel) (by decide +kernel)) (z17Ok.routeTo (v:=(q24xRight.drop 11)) (code:=0x006a00680067002600250023004a0065006300470061001c005f00160042005d005b00590013005700550054001000520050) (by decide +kernel) (by decide +kernel))
def z22 : Cubes := (q28xInput.drop 10)
theorem z22Ok : Solved pMidTen .post 72 17 z22 :=
  (q28xDone.slice (offset:=10) (m:=17) (by decide +kernel)).apply (z17Ok.routeTo (v:=(q28xLeft.drop 10)) (code:=0x00490048007400440043007300410040003f003b003a003900350033003200300000) (by decide +kernel) (by decide +kernel)) (z17Ok.routeTo (v:=(q28xRight.drop 10)) (code:=0x00210020001d001a00190018004500720071000d000c000b000a0007000600040003) (by decide +kernel) (by decide +kernel))
def z23 : Cubes := z18.append 58 z19
theorem z23Ok : Solved pMidTen .post 72 111 z23 :=
  z18Ok.append z19Ok
def z24 : Cubes := z20.append 17 z21
theorem z24Ok : Solved pMidTen .post 72 42 z24 :=
  z20Ok.append z21Ok
def z25 : Cubes := z23.append 111 z24
theorem z25Ok : Solved pMidTen .post 72 153 z25 :=
  z23Ok.append z24Ok
def z26 : Cubes := z25.append 153 z22
theorem z26Ok : Solved pMidTen .post 72 170 z26 :=
  z25Ok.append z22Ok
def z27 : Cubes := (q1xInput.drop 152)
theorem z27Ok : Solved pMidTen .post 73 24 z27 :=
  (q1xDone.slice (a:=152) (m:=24) (by decide +kernel)).of_first
def z28 : Cubes := (q2xInput.drop 0)
theorem z28Ok : Solved pMidTen .post 73 89 z28 :=
  (q2xDone.slice (a:=0) (m:=89) (by decide +kernel)).of_first
def z29 : Cubes := (q10xInput.drop 126)
theorem z29Ok : Solved pMidTen .post 73 50 z29 :=
  (q10xDone.slice (a:=126) (m:=50) (by decide +kernel)).of_first
def z30 : Cubes := (q11xInput.drop 0)
theorem z30Ok : Solved pMidTen .post 73 86 z30 :=
  (q11xDone.slice (a:=0) (m:=86) (by decide +kernel)).of_first
def z31 : Cubes := (q20xInput.drop 45)
theorem z31Ok : Solved pMidTen .post 73 38 z31 :=
  (q20xDone.slice (offset:=45) (m:=38) (by decide +kernel)).apply (z26Ok.routeTo (v:=(q20xLeft.drop 45)) (code:=0x006c00680061005f005e005d005c00590058002100a600a500a400200056005500540053005100500014004d004c004b004a0049009d000a009c009b0009004600450040003e003d0000003a) (by decide +kernel) (by decide +kernel)) (z26Ok.routeTo (v:=(q20xRight.drop 45)) (code:=0x0033006900620060002a00a900a800280027002600a700250024002200a3005700a200a1001d001c001a001100a00013004e009f009e000b0010000f000e009a009900080007000600020001) (by decide +kernel) (by decide +kernel))
def z32 : Cubes := (q28xInput.drop 27)
theorem z32Ok : Solved pMidTen .post 73 47 z32 :=
  (q28xDone.slice (offset:=27) (m:=47) (by decide +kernel)).apply (z26Ok.routeTo (v:=(q28xLeft.drop 27)) (code:=0x006e006d007f007e007d007c006b006a00980097006700660064006300950094009200910090005b005a008d008a008900880087008600520078004f00830077001700810080001200480047007300720071004300420041003f003c003b) (by decide +kernel) (by decide +kernel)) (z26Ok.routeTo (v:=(q28xRight.drop 27)) (code:=0x003900380037003600350034007b007a003200310030002f00650096002e002d0093002c002b008f008e0029008c008b0023001f001e0079001b0085008400190018008200160015007600750074000d000c00440070006f000500040003) (by decide +kernel) (by decide +kernel))
def z33 : Cubes := z27.append 24 z28
theorem z33Ok : Solved pMidTen .post 73 113 z33 :=
  z27Ok.append z28Ok
def z34 : Cubes := z29.append 50 z30
theorem z34Ok : Solved pMidTen .post 73 136 z34 :=
  z29Ok.append z30Ok
def z35 : Cubes := z31.append 38 z32
theorem z35Ok : Solved pMidTen .post 73 85 z35 :=
  z31Ok.append z32Ok
def z36 : Cubes := z33.append 113 z34
theorem z36Ok : Solved pMidTen .post 73 249 z36 :=
  z33Ok.append z34Ok
def z37 : Cubes := z36.append 249 z35
theorem z37Ok : Solved pMidTen .post 73 334 z37 :=
  z36Ok.append z35Ok
def z38 : Cubes := (q2xInput.drop 89)
theorem z38Ok : Solved pMidTen .post 74 87 z38 :=
  (q2xDone.slice (a:=89) (m:=87) (by decide +kernel)).of_first
def z39 : Cubes := (q3xInput.drop 0)
theorem z39Ok : Solved pMidTen .post 74 47 z39 :=
  (q3xDone.slice (a:=0) (m:=47) (by decide +kernel)).of_first
def z40 : Cubes := (q11xInput.drop 86)
theorem z40Ok : Solved pMidTen .post 74 90 z40 :=
  (q11xDone.slice (a:=86) (m:=90) (by decide +kernel)).of_first
def z41 : Cubes := (q12xInput.drop 0)
theorem z41Ok : Solved pMidTen .post 74 49 z41 :=
  (q12xDone.slice (a:=0) (m:=49) (by decide +kernel)).of_first
def z42 : Cubes := (q20xInput.drop 83)
theorem z42Ok : Solved pMidTen .post 74 34 z42 :=
  (q20xDone.slice (offset:=83) (m:=34) (by decide +kernel)).apply (z37Ok.routeTo (v:=(q20xLeft.drop 83)) (code:=0x014501440143014200d600d5013f0056013e005200c7013a01390137013601350134013301320131009b009a012e012d0129012801270126012501210029008400830081) (by decide +kernel) (by decide +kernel)) (z37Ok.routeTo (v:=(q20xRight.drop 83)) (code:=0x006200610060005f01410140005a005900580057013d013c013b0138004e004d00470046004500440130012f00420041012c012b012a00370036002d002c0120011f0021) (by decide +kernel) (by decide +kernel))
def z43 : Cubes := (q24xInput.drop 36)
theorem z43Ok : Solved pMidTen .post 74 122 z43 :=
  (q24xDone.slice (offset:=36) (m:=122) (by decide +kernel)).apply (z37Ok.routeTo (v:=(q24xLeft.drop 36)) (code:=0x006f00f7006d006a014c00f400f100ee00eb006800670065014a01480063011e00e7014600e600e400e300e100e0011d00de00dc00db00d900d7005d005b00d300d100d0011b00cd00cb0054005000c9011900c200bf00bc00ba00b600b3004f011701150114011200b1004a00af00ae0110010f010d00ac00ab00a900a800a600a500a400a200a1009f0043010b009c003f003d00980108010500390038010300330102003101010030009100fe01240122008f008e00fd008a00280027008700850024002200fa001d007e007c00790019001800170015001400120011000f0075000c0074000a000900080006000400020000) (by decide +kernel) (by decide +kernel)) (z37Ok.routeTo (v:=(q24xRight.drop 36)) (code:=0x007000f8006e006b014d00f500f200ef00ec006c00690066014b0149006400e800f6014700f300e500f000e200ed00df00ea00dd00e900da00d8005e005c00d400d2011c00cf00ce00cc0055005100ca00c800c300c000bd00bb00b700b40053011a01160118011300c6011100b000c500ad00c4010e00c100be00aa00b900a700b800b500a300b200a0009e010c009d0040010a009900970106003e003c010900340107003201040100009400ff0093012300900092008d008b00fc00fb0088008600250023008200f9007f007d007a001e001c001a0016007b0013007800100077000d0076000b007200710007000500030001) (by decide +kernel) (by decide +kernel))
def z44 : Cubes := (q28xInput.drop 74)
theorem z44Ok : Solved pMidTen .post 74 11 z44 :=
  (q28xDone.slice (offset:=74) (m:=11) (by decide +kernel)).apply (z37Ok.routeTo (v:=(q28xLeft.drop 74)) (code:=0x0049004800960095002e008c008900260080001b0073) (by decide +kernel) (by decide +kernel)) (z37Ok.routeTo (v:=(q28xRight.drop 74)) (code:=0x004c004b003b003a0035002f002b002a0020001f000e) (by decide +kernel) (by decide +kernel))
def z45 : Cubes := z38.append 87 z39
theorem z45Ok : Solved pMidTen .post 74 134 z45 :=
  z38Ok.append z39Ok
def z46 : Cubes := z40.append 90 z41
theorem z46Ok : Solved pMidTen .post 74 139 z46 :=
  z40Ok.append z41Ok
def z47 : Cubes := z42.append 34 z43
theorem z47Ok : Solved pMidTen .post 74 156 z47 :=
  z42Ok.append z43Ok
def z48 : Cubes := z45.append 134 z46
theorem z48Ok : Solved pMidTen .post 74 273 z48 :=
  z45Ok.append z46Ok
def z49 : Cubes := z47.append 156 z44
theorem z49Ok : Solved pMidTen .post 74 167 z49 :=
  z47Ok.append z44Ok
def z50 : Cubes := z48.append 273 z49
theorem z50Ok : Solved pMidTen .post 74 440 z50 :=
  z48Ok.append z49Ok
def z51 : Cubes := (q3xInput.drop 47)
theorem z51Ok : Solved pMidTen .post 75 97 z51 :=
  (q3xDone.slice (a:=47) (m:=97) (by decide +kernel)).of_first
def z52 : Cubes := (q12xInput.drop 49)
theorem z52Ok : Solved pMidTen .post 75 127 z52 :=
  (q12xDone.slice (a:=49) (m:=127) (by decide +kernel)).of_first
def z53 : Cubes := (q13xInput.drop 0)
theorem z53Ok : Solved pMidTen .post 75 28 z53 :=
  (q13xDone.slice (a:=0) (m:=28) (by decide +kernel)).of_first
def z54 : Cubes := (q20xInput.drop 117)
theorem z54Ok : Solved pMidTen .post 75 22 z54 :=
  (q20xDone.slice (offset:=117) (m:=22) (by decide +kernel)).apply (z50Ok.routeTo (v:=(q20xLeft.drop 117)) (code:=0x01050104010101a800fa00f701a0019f00f0019d00ed00ec00bf00bc00b300af0157015600a40150008b0088) (by decide +kernel) (by decide +kernel)) (z50Ok.routeTo (v:=(q20xRight.drop 117)) (code:=0x01ac0106010301aa01a900f901a3007f01a201a1019c019b016500be016000b20159015801550154008d0017) (by decide +kernel) (by decide +kernel))
def z55 : Cubes := (q24xInput.drop 158)
theorem z55Ok : Solved pMidTen .post 75 84 z55 :=
  (q24xDone.slice (offset:=158) (m:=84) (by decide +kernel)).apply (z50Ok.routeTo (v:=(q24xLeft.drop 158)) (code:=0x008200800131012f012d012b012901270076007400720125012301b7006f006c0121011f006a011d00c000670065011b0061011901b5005d005c005b0117005901b300570056005400a901b20051004f004e004d004b01b0011200a1009f004800460045004201af003c003b003a0038009600360095003500320030002e002c002a0028002700250022001f001c0019001500130011000e000d000b000900080006000400020000) (by decide +kernel) (by decide +kernel)) (z50Ok.routeTo (v:=(q24xRight.drop 158)) (code:=0x0085008101320130012e012c012a0128007a007900730126012400d701b6006d01220120006b011e00c100680066011c0062011a00b40064006300600118011601b40058005f005500b000a80052005001150114004c01b1011300a200a00049004701110043009b0044004101ae003900990037009801ad00330031002f002d002b00290090002600230020001d001a00160014008a001b00180012000a00100007000f00030001) (by decide +kernel) (by decide +kernel))
def z56 : Cubes := (q28xInput.drop 85)
theorem z56Ok : Solved pMidTen .post 75 114 z56 :=
  (q28xDone.slice (offset:=85) (m:=114) (by decide +kernel)).apply (z50Ok.routeTo (v:=(q28xLeft.drop 85)) (code:=0x010f010e010d010b0109010700ff01ab00fd00fb01a701a601a501a400f200f1019e019a01990198019701960195019401930192019100e10190018f00e0018d018c018b018a0189018800d80187018500d5018301820180017f017e00d0017d0075017c017b00cf017601730172017100ce0170016f016e016d016b016a0169016800c400c3016600c200ba00b800b600b50163016100b100ac00ab015e015b015a0152015100a700a600a3014e014d009d009c014a01490145009a00970144003e013e013d013a0139009400930092013700910136008e008c00210133008900050086) (by decide +kernel) (by decide +kernel)) (z50Ok.routeTo (v:=(q28xRight.drop 85)) (code:=0x008400830110010c010a01080102010000fe00fc00f800f600f500f400f3007e007d00ef00ee00eb00ea00e900e800e700e600e500e400e300e2007c018e00df00de00dd00dc00db00da00d9007b0186018400d600d4018100d300d200d1007800770071007001780177017a01790175017400cd00cc00cb00ca016c00c900c800c700c600c5006e016700bd00bb00b900b700690164016200ae00ad005e015f005a015d015c00aa015300a50053014f014c009e004a014b0148014701460040003f0143003d01420141013c013b0140013f013800340135008f0024001e0134000c0087) (by decide +kernel) (by decide +kernel))
def z57 : Cubes := z51.append 97 z52
theorem z57Ok : Solved pMidTen .post 75 224 z57 :=
  z51Ok.append z52Ok
def z58 : Cubes := z53.append 28 z54
theorem z58Ok : Solved pMidTen .post 75 50 z58 :=
  z53Ok.append z54Ok
def z59 : Cubes := z55.append 84 z56
theorem z59Ok : Solved pMidTen .post 75 198 z59 :=
  z55Ok.append z56Ok
def z60 : Cubes := z57.append 224 z58
theorem z60Ok : Solved pMidTen .post 75 274 z60 :=
  z57Ok.append z58Ok
def z61 : Cubes := z60.append 274 z59
theorem z61Ok : Solved pMidTen .post 75 472 z61 :=
  z60Ok.append z59Ok
def z62 : Cubes := (q3xInput.drop 144)
theorem z62Ok : Solved pMidTen .post 76 32 z62 :=
  (q3xDone.slice (a:=144) (m:=32) (by decide +kernel)).of_first
def z63 : Cubes := (q4xInput.drop 0)
theorem z63Ok : Solved pMidTen .post 76 122 z63 :=
  (q4xDone.slice (a:=0) (m:=122) (by decide +kernel)).of_first
def z64 : Cubes := (q13xInput.drop 28)
theorem z64Ok : Solved pMidTen .post 76 140 z64 :=
  (q13xDone.slice (a:=28) (m:=140) (by decide +kernel)).of_first
def z65 : Cubes := (q20xInput.drop 139)
theorem z65Ok : Solved pMidTen .post 76 117 z65 :=
  (q20xDone.slice (offset:=139) (m:=117) (by decide +kernel)).apply (z61Ok.routeTo (v:=(q20xLeft.drop 139)) (code:=0x019f004100b800b500b400b300b2019c019b00af00ae0198019700ab00aa00a700a6003d0193015100a1009f009d0191018f009b0099018d014b0098009600950092018b0090008f008d01880187014501440143014201840183008c008b008800870086008300820080013e013b01800137007f007e007d002b017c0132007c007a01790079002701780177012f012e012d012c017201710170016f007600750073007200710070012801270123016c006f006d006b01210019011e0169011c006a006800140119000f000e011801170166000b00670112006500640063000800050062006100020000) (by decide +kernel) (by decide +kernel)) (z61Ok.routeTo (v:=(q20xRight.drop 139)) (code:=0x01a10043004201a401a300b700b6019e019d00b100b0019a019900ad00ac01960195004001940153003c00a0009e01920190009c009a018e014d0039018c009700930094018a0091008e01890035014800360034003301860185014101400089008a01820085008400810032002f0181013a0138017e017f002d017d01350133017a017b007b002a0026002500240023013000210174017301760175012b012a0078016e00740077001d00200125016d0124016b006e001a001b0120016a011f0168011b0015001200110013011a00100167000d01160115011401130066000900070006000400030001) (by decide +kernel) (by decide +kernel))
def z66 : Cubes := (q21xInput.drop 0)
theorem z66Ok : Solved pMidTen .post 76 66 z66 :=
  (q21xDone.slice (offset:=0) (m:=66) (by decide +kernel)).apply (z61Ok.routeTo (v:=(q21xLeft.drop 0)) (code:=0x00fa00f800f600f400f301d500f200f001d300ee00ed00ea00e901d001ce00e7005600e501cc00e301ca00e200e00051005000df00de00dd01c401c300da00d901c001bf00d600d501bc01bb00d300d000cf01b900ce01b700cc01b500ca01b300c800c601b000c401ae004900c100c001ac00be01aa00bc00ba01a601a50158015701a0) (by decide +kernel) (by decide +kernel)) (z61Ok.routeTo (v:=(q21xRight.drop 0)) (code:=0x00fb00f900f700f501d701d6005c00f101d400ef01d200ec00eb01d101cf00e8005700e601cd00e401cb01c900e10053005201c801c7004f01c601c500dc00db01c201c100d800d701be01bd00d400d200d101ba004d01b800cd01b600cb01b400c901b201b1004b01af004a00c300c201ad00bf01ab00bd01a901a801a70045004401a2) (by decide +kernel) (by decide +kernel))
def z67 : Cubes := (q24xInput.drop 242)
theorem z67Ok : Solved pMidTen .post 76 6 z67 :=
  (q24xDone.slice (offset:=242) (m:=6) (by decide +kernel)).apply (z61Ok.routeTo (v:=(q24xLeft.drop 242)) (code:=0x00bb00b900a800a400a20016) (by decide +kernel) (by decide +kernel)) (z61Ok.routeTo (v:=(q24xRight.drop 242)) (code:=0x00c700c500a900a500a30017) (by decide +kernel) (by decide +kernel))
def z68 : Cubes := (q28xInput.drop 199)
theorem z68Ok : Solved pMidTen .post 76 47 z68 :=
  (q28xDone.slice (offset:=199) (m:=47) (by decide +kernel)).apply (z61Ok.routeTo (v:=(q28xLeft.drop 199)) (code:=0x005f01650164005a0111010f010e010c010b010a01070106016301610160015e015d0046015a015901560155015201040150014f014c0102014a0147014600ff00fe013f013c0139002c0134013100220129001c0122006c011d0069000a) (by decide +kernel) (by decide +kernel)) (z61Ok.routeTo (v:=(q28xRight.drop 199)) (code:=0x0060005e005d005b005901100058010d0055005401090108004e0162004c015f00480047015c015b003f003e01540105003b003a014e01030038014900370101010000310030013d002e013600290028001f001e012600fd001800fc000c) (by decide +kernel) (by decide +kernel))
def z69 : Cubes := z62.append 32 z63
theorem z69Ok : Solved pMidTen .post 76 154 z69 :=
  z62Ok.append z63Ok
def z70 : Cubes := z64.append 140 z65
theorem z70Ok : Solved pMidTen .post 76 257 z70 :=
  z64Ok.append z65Ok
def z71 : Cubes := z66.append 66 z67
theorem z71Ok : Solved pMidTen .post 76 72 z71 :=
  z66Ok.append z67Ok
def z72 : Cubes := z69.append 154 z70
theorem z72Ok : Solved pMidTen .post 76 411 z72 :=
  z69Ok.append z70Ok
def z73 : Cubes := z71.append 72 z68
theorem z73Ok : Solved pMidTen .post 76 119 z73 :=
  z71Ok.append z68Ok
def z74 : Cubes := z72.append 411 z73
theorem z74Ok : Solved pMidTen .post 76 530 z74 :=
  z72Ok.append z73Ok
def z75 : Cubes := (q4xInput.drop 122)
theorem z75Ok : Solved pMidTen .post 77 54 z75 :=
  (q4xDone.slice (a:=122) (m:=54) (by decide +kernel)).of_first
def z76 : Cubes := (q5xInput.drop 0)
theorem z76Ok : Solved pMidTen .post 77 173 z76 :=
  (q5xDone.slice (a:=0) (m:=173) (by decide +kernel)).of_first
def z77 : Cubes := (q13xInput.drop 168)
theorem z77Ok : Solved pMidTen .post 77 8 z77 :=
  (q13xDone.slice (a:=168) (m:=8) (by decide +kernel)).of_first
def z78 : Cubes := (q14xInput.drop 0)
theorem z78Ok : Solved pMidTen .post 77 50 z78 :=
  (q14xDone.slice (a:=0) (m:=50) (by decide +kernel)).of_first
def z79 : Cubes := (q15xInput.drop 0)
theorem z79Ok : Solved pMidTen .post 77 16 z79 :=
  (q15xDone.slice (a:=0) (m:=16) (by decide +kernel)).of_first
def z80 : Cubes := (q21xInput.drop 66)
theorem z80Ok : Solved pMidTen .post 77 69 z80 :=
  (q21xDone.slice (offset:=66) (m:=69) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q21xLeft.drop 66)) (code:=0x009102110210020f020e008000790078010c006c006b020401060064006302020103005f01ff01fe00fd00fc01fc018801fa01f8017f01f600e500e401f500510175017401f201f100cf00ce004b01f001ee004801ec00bc00bb01eb01ea00ac00ab003e003a01e8014301e600360033002e013c01e4002b00280027002600220135002101e3001e0000) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q21xRight.drop 66)) (code:=0x0092008d0089008800850082007d007c010d006f006e02050107006700660203010400600201020000ff00fe005c01fd01fb005901f901f700e800e6005500540053005201f401f300d300d0004e004d01ef004a01ed00bf00bd0042004100b000ad003f003c003901e901e7003700350031002f01e5002d002a002c01dd0029002500240020001f0001) (by decide +kernel) (by decide +kernel))
def z81 : Cubes := (q24xInput.drop 248)
theorem z81Ok : Solved pMidTen .post 77 8 z81 :=
  (q24xDone.slice (offset:=248) (m:=8) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q24xLeft.drop 248)) (code:=0x001400120011000c000a000800060002) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q24xRight.drop 248)) (code:=0x0018009c0017000d000b000900070003) (by decide +kernel) (by decide +kernel))
def z82 : Cubes := (q25xInput.drop 0)
theorem z82Ok : Solved pMidTen .post 77 109 z82 :=
  (q25xDone.slice (offset:=0) (m:=109) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q25xLeft.drop 0)) (code:=0x00980096012501240123008c01db008b01da008a01d9011f008601d701d601d4011c01d2011a01d00081020b01cc01cb020a01ca01c901c8011201c7011101c6007a020801c401c2020601bf01bd01bb01b901b701b601b401aa01a801a601a401a301a201a1010201a0019e019a019601920190018e018c00fa018a00f8017c017a017901780177017600ea00e900e7016e00e10169016700dd00d800d600d400d1015d015a015900c400c300c200c100c000be0155014f014d0149014800b500b300b100ae013a00a700a60131012c001d009f009d00160015) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q25xRight.drop 0)) (code:=0x00990097009500940093009001dc008f0122008e01210120008701d8011e01d5011d01d3011b01d10084020d00830117020c01cf011601ce011501cd01140113007b020901c501c3020701c001be01bc01ba01b8010b01b501b301b101b001af01ae01ad01ac010501ab019f019b019701930191018f018d00fb018b00f901850184018301820181018000f100f000ef016f016b016a016800de016600d700d500d201630160015f00cc00cb00c800c700c600c501560150014e014a00ba00b600b400b200af014100aa00a9013200a400a300a0009e001a0019) (by decide +kernel) (by decide +kernel))
def z83 : Cubes := (q28xInput.drop 246)
theorem z83Ok : Solved pMidTen .post 77 10 z83 :=
  (q28xDone.slice (offset:=246) (m:=10) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q28xLeft.drop 246)) (code:=0x00a200a1001b012a01280013009a000f000e0004) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q28xRight.drop 246)) (code:=0x012e012d001c012b01290127009b012600100005) (by decide +kernel) (by decide +kernel))
def z84 : Cubes := (q29xInput.drop 0)
theorem z84Ok : Solved pMidTen .post 77 69 z84 :=
  (q29xDone.slice (offset:=0) (m:=69) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q29xLeft.drop 0)) (code:=0x0118007e00750074011001c1010f010e0109006a01b20108006201a901a501e10100019d019c0195019401df01de0189018700f600f400f20057017e017b00ed00eb01730172016d016c00e000df00da00d90165016200cd00c90047015c01580044004301540153014c014b00b800b7003b0145014401400032013e013d013900a5013701360130012f) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q29xRight.drop 0)) (code:=0x0119007f007700760073007200710070010a006d006900680065006101a701e20101005e005d0199019801e000f7005b005a018600f500f300580056017d00ee00ec0050004f0171017000e300e200dc00db004c0164016100ca0049015e015b00460045004001570152015100b90147003d00380146014200340030013f013b00a80138002301340133) (by decide +kernel) (by decide +kernel))
def z85 : Cubes := z75.append 54 z76
theorem z85Ok : Solved pMidTen .post 77 227 z85 :=
  z75Ok.append z76Ok
def z86 : Cubes := z77.append 8 z78
theorem z86Ok : Solved pMidTen .post 77 58 z86 :=
  z77Ok.append z78Ok
def z87 : Cubes := z79.append 16 z80
theorem z87Ok : Solved pMidTen .post 77 85 z87 :=
  z79Ok.append z80Ok
def z88 : Cubes := z81.append 8 z82
theorem z88Ok : Solved pMidTen .post 77 117 z88 :=
  z81Ok.append z82Ok
def z89 : Cubes := z83.append 10 z84
theorem z89Ok : Solved pMidTen .post 77 79 z89 :=
  z83Ok.append z84Ok
def z90 : Cubes := z85.append 227 z86
theorem z90Ok : Solved pMidTen .post 77 285 z90 :=
  z85Ok.append z86Ok
def z91 : Cubes := z87.append 85 z88
theorem z91Ok : Solved pMidTen .post 77 202 z91 :=
  z87Ok.append z88Ok
def z92 : Cubes := z90.append 285 z91
theorem z92Ok : Solved pMidTen .post 77 487 z92 :=
  z90Ok.append z91Ok
def z93 : Cubes := z92.append 487 z89
theorem z93Ok : Solved pMidTen .post 77 566 z93 :=
  z92Ok.append z89Ok
def z94 : Cubes := (q5xInput.drop 173)
theorem z94Ok : Solved pMidTen .post 78 3 z94 :=
  (q5xDone.slice (a:=173) (m:=3) (by decide +kernel)).of_first
def z95 : Cubes := (q6xInput.drop 0)
theorem z95Ok : Solved pMidTen .post 78 173 z95 :=
  (q6xDone.slice (a:=0) (m:=173) (by decide +kernel)).of_first
def z96 : Cubes := (q14xInput.drop 50)
theorem z96Ok : Solved pMidTen .post 78 22 z96 :=
  (q14xDone.slice (a:=50) (m:=22) (by decide +kernel)).of_first
def z97 : Cubes := (q15xInput.drop 16)
theorem z97Ok : Solved pMidTen .post 78 19 z97 :=
  (q15xDone.slice (a:=16) (m:=19) (by decide +kernel)).of_first
def z98 : Cubes := (q17xInput.drop 0)
theorem z98Ok : Solved pMidTen .post 78 4 z98 :=
  (q17xDone.slice (a:=0) (m:=4) (by decide +kernel)).of_first
def z99 : Cubes := (q21xInput.drop 135)
theorem z99Ok : Solved pMidTen .post 78 83 z99 :=
  (q21xDone.slice (offset:=135) (m:=83) (by decide +kernel)).apply (z93Ok.routeTo (v:=(q21xLeft.drop 135)) (code:=0x00e100df00dd00db00d900d700d500d300d100cf00cd00cb00c900c7012c012b012a0129012801270126012501240123012201210120011f011e011d00ad00ab00a301e5009300850118008301d001ce0074007301c401c201120111006b0069011002250064006301a8021f010c010a021e02190109004d01060044004301050103010100ff00fd00fb003d00fa00f800f601fc01f8002800260021001e00e8001700e40000) (by decide +kernel) (by decide +kernel)) (z93Ok.routeTo (v:=(q21xRight.drop 135)) (code:=0x00e200e000de00dc00da00d800d600d400d200d000ce00cc00ca00c800c600c500c400c300c200c100c000bf00be00bd00bc00bb00ba00b900b800b700af00ac00a601e6009400860235008401d201d10075011501c601c50113022d006c006a01b30226010f010e01aa0220010d010b0056004f01a10108010700480047019801040102018f00fe00fc003f018600f900f701fd01f9002a00290022002000ea001801720002) (by decide +kernel) (by decide +kernel))
def z100 : Cubes := (q25xInput.drop 109)
theorem z100Ok : Solved pMidTen .post 78 118 z100 :=
  (q25xDone.slice (offset:=109) (m:=118) (by decide +kernel)).apply (z93Ok.routeTo (v:=(q25xLeft.drop 109)) (code:=0x00b500ae00a40099009800970170009600950091008f008d016e008b00890087007a007900780077016c00760234011701160071006f006d016a02320230022e01690066006501640163022901620228022701610061005f005e005c015e02230221015c005300520050004e01580157021801560217021602150045015201500213014e0211020f020d00410040014802080147020702060100003a00380036020401430202020001fe0034013901f70138013701f601f500f10135002c01f30130012e01f101ef00ee001f001d001c001b001a001901eb01ea01e800150012001100070005000400030001) (by decide +kernel) (by decide +kernel)) (z93Ok.routeTo (v:=(q25xRight.drop 109)) (code:=0x00b600b000a5009e009d009c0171009b009a00920090008e016f008c008a0088008200810080007f016d007e007d007c007b00720070006e016b02330231022f01140068006701680167022c0166022b022a0165006200600160005d015f02240222015d005a005900570055015b015a021d0159021c021b021a0046015301510214014f02120210020e0042014b014a020c0149020b020a0209003b00390037020501440203020101ff013f013e01fb013d013c01fa00f500f4002e002d01f40131012f01f201f000ef0027002501ee0024002301ed01ec00ec01e90016001301e7000e000c000b000a0009) (by decide +kernel) (by decide +kernel))
def z101 : Cubes := (q29xInput.drop 69)
theorem z101Ok : Solved pMidTen .post 78 82 z101 :=
  (q29xDone.slice (offset:=69) (m:=82) (by decide +kernel)).apply (z93Ok.routeTo (v:=(q29xLeft.drop 69)) (code:=0x00b300b1011c011b00a701e401e301e2011a01e001de01dc01db01d901d701d501d301cd01cb01c901c701c101bf01bd01bb01b901b701b501b201b001ae01ac01a90058005101a501a401a2019f0154004a0049019c019b01990196014c019301920190018d0145003c018a01890187018401410035013a018100f200f001360030002f0132002b017e017c00ed0179017700eb00e70014017300e600e3000f000d0006) (by decide +kernel) (by decide +kernel)) (z93Ok.routeTo (v:=(q29xRight.drop 69)) (code:=0x00b400b200aa00a900a800a200a100a0009f01e101df01dd011901da01d801d601d401cf01cc01ca01c801c301c001be01bc01ba01b801b601b401b101af01ad01ab005b005401a701a601a301a00155004c004b019e019d019a0197014d019501940191018e0146003e018c018b0188018501420140013b0183018200f3003300320031013401330180017f017d017b017a017800e901760175017400e50010012d0008) (by decide +kernel) (by decide +kernel))
def z102 : Cubes := z94.append 3 z95
theorem z102Ok : Solved pMidTen .post 78 176 z102 :=
  z94Ok.append z95Ok
def z103 : Cubes := z96.append 22 z97
theorem z103Ok : Solved pMidTen .post 78 41 z103 :=
  z96Ok.append z97Ok
def z104 : Cubes := z98.append 4 z99
theorem z104Ok : Solved pMidTen .post 78 87 z104 :=
  z98Ok.append z99Ok
def z105 : Cubes := z100.append 118 z101
theorem z105Ok : Solved pMidTen .post 78 200 z105 :=
  z100Ok.append z101Ok
def z106 : Cubes := z102.append 176 z103
theorem z106Ok : Solved pMidTen .post 78 217 z106 :=
  z102Ok.append z103Ok
def z107 : Cubes := z104.append 87 z105
theorem z107Ok : Solved pMidTen .post 78 287 z107 :=
  z104Ok.append z105Ok
def z108 : Cubes := z106.append 217 z107
theorem z108Ok : Solved pMidTen .post 78 504 z108 :=
  z106Ok.append z107Ok
def z109 : Cubes := (q6xInput.drop 173)
theorem z109Ok : Solved pMidTen .post 79 3 z109 :=
  (q6xDone.slice (a:=173) (m:=3) (by decide +kernel)).of_first
def z110 : Cubes := (q7xInput.drop 0)
theorem z110Ok : Solved pMidTen .post 79 133 z110 :=
  (q7xDone.slice (a:=0) (m:=133) (by decide +kernel)).of_first
def z111 : Cubes := (q14xInput.drop 72)
theorem z111Ok : Solved pMidTen .post 79 3 z111 :=
  (q14xDone.slice (a:=72) (m:=3) (by decide +kernel)).of_first
def z112 : Cubes := (q15xInput.drop 35)
theorem z112Ok : Solved pMidTen .post 79 11 z112 :=
  (q15xDone.slice (a:=35) (m:=11) (by decide +kernel)).of_first
def z113 : Cubes := q18xInput
theorem z113Ok : Solved pMidTen .post 79 3 z113 :=
  q18xDone.of_first
def z114 : Cubes := q19xInput
theorem z114Ok : Solved pMidTen .post 79 1 z114 :=
  q19xDone.of_first
def z115 : Cubes := (q21xInput.drop 218)
theorem z115Ok : Solved pMidTen .post 79 38 z115 :=
  (q21xDone.slice (offset:=218) (m:=38) (by decide +kernel)).apply (z108Ok.routeTo (v:=(q21xLeft.drop 218)) (code:=0x0032016301cc016101ca002c015b01c7015901c500c3015301c1015101bf00c1014b01ba014900bf014301b2014100ba013d013c013b01af013901ad013701ab013501a9013100b000c800c6) (by decide +kernel) (by decide +kernel)) (z108Ok.routeTo (v:=(q21xRight.drop 218)) (code:=0x0033016501cd016201cb00c5015d01c8015a01c600c4015501c2015201c000c2014e01bb014a01b9014601b3014201b10140013f013e01b0013a01ae013801ac013601aa0132013000c900c7) (by decide +kernel) (by decide +kernel))
def z116 : Cubes := (q22xInput.drop 0)
theorem z116Ok : Solved pMidTen .post 79 75 z116 :=
  (q22xDone.slice (offset:=0) (m:=75) (by decide +kernel)).apply (z108Ok.routeTo (v:=(q22xLeft.drop 0)) (code:=0x011501140113011200aa00a800a600a400a200a0009e009c00d800d700d600d500d400d300d200d100d000cf008c008a00840082007c01f6007a007800ce0071006f01f4006d006c0065006301f1006101ef005c019e01ed005901eb019801e9019601e7004d004c0192018f01e5018d01e3018a018701e1018501df0184017e01dd017c01db017601d9017401d7016b01d3016901d1) (by decide +kernel) (by decide +kernel)) (z108Ok.routeTo (v:=(q22xRight.drop 0)) (code:=0x00af00ae00ad00ac00ab00a900a700a500a300a1009f009d009b009a00990098009700960095009400930092008d008b00850083007d01f7007b007900760072007001f5006e01f30066006401f2006201f0005d01a001ee019d01ec019a01ea019701e8004f004e0194019001e6018e01e4018c018801e2018601e0003e018001de017d01dc017801da017501d8016d01d4016a01d2) (by decide +kernel) (by decide +kernel))
def z117 : Cubes := (q25xInput.drop 227)
theorem z117Ok : Solved pMidTen .post 79 29 z117 :=
  (q25xDone.slice (offset:=227) (m:=29) (by decide +kernel)).apply (z108Ok.routeTo (v:=(q25xLeft.drop 227)) (code:=0x01be00e800e700cc001801bc001700e500d901b7001501b400bb00b900b800b70010000f000d000c000a00de00b300b200b10008000701a600ca) (by decide +kernel) (by decide +kernel)) (z108Ok.routeTo (v:=(q25xRight.drop 227)) (code:=0x01c400ec00eb0022001a01bd001900e6001601b801b601b500c000be00bd00bc001200e3000e00df000b00e000b600b500b401a8000901a70003) (by decide +kernel) (by decide +kernel))
def z118 : Cubes := (q26xInput.drop 0)
theorem z118Ok : Solved pMidTen .post 79 56 z118 :=
  (q26xDone.slice (offset:=0) (m:=56) (by decide +kernel)).apply (z108Ok.routeTo (v:=(q26xLeft.drop 0)) (code:=0x012e012c012a01280126012401220120011e011c011a01180116007700680060005f005a00540051010c010b0050010a00490044004201030102010101000041003700fb00fa00f900f800360035003401d500f6002f01ce002d00f100f001c900ef00ee002b0024002300db001d00e9) (by decide +kernel) (by decide +kernel)) (z108Ok.routeTo (v:=(q26xRight.drop 0)) (code:=0x012f012d012b01290127012501230121011f011d011b0119011700810069006b006a005e005500520058010d00570056004b0045004301070106004800470046003800ff00fe00fd00fc003b003a003901d600f7003001cf002e00f200f501d000f400f3003100280027002001c300ed) (by decide +kernel) (by decide +kernel))
def z119 : Cubes := (q29xInput.drop 151)
theorem z119Ok : Solved pMidTen .post 79 54 z119 :=
  (q29xDone.slice (offset:=151) (m:=54) (by decide +kernel)).apply (z108Ok.routeTo (v:=(q29xLeft.drop 151)) (code:=0x0090008e00880086007f01a5007401a4011001a3010e01a2019f019c019901950191010801890104003f003c0182017f017a017701730171016f016c0167016400290025015f015c001f001e001c01570154001b014f014c014701440013001100e101330005000400020000) (by decide +kernel) (by decide +kernel)) (z108Ok.routeTo (v:=(q29xRight.drop 151)) (code:=0x0091008f008900870080007e0075007301110067010f005b01a10053019b004a01930109018b01050040003d01830181017b017900cd01720170016e01680166002a00260160015e002100dc00ea0158015600da0150014d01480145001400e400e20134000600dd00cb0001) (by decide +kernel) (by decide +kernel))
def z120 : Cubes := z109.append 3 z110
theorem z120Ok : Solved pMidTen .post 79 136 z120 :=
  z109Ok.append z110Ok
def z121 : Cubes := z111.append 3 z112
theorem z121Ok : Solved pMidTen .post 79 14 z121 :=
  z111Ok.append z112Ok
def z122 : Cubes := z113.append 3 z114
theorem z122Ok : Solved pMidTen .post 79 4 z122 :=
  z113Ok.append z114Ok
def z123 : Cubes := z115.append 38 z116
theorem z123Ok : Solved pMidTen .post 79 113 z123 :=
  z115Ok.append z116Ok
def z124 : Cubes := z117.append 29 z118
theorem z124Ok : Solved pMidTen .post 79 85 z124 :=
  z117Ok.append z118Ok
def z125 : Cubes := z120.append 136 z121
theorem z125Ok : Solved pMidTen .post 79 150 z125 :=
  z120Ok.append z121Ok
def z126 : Cubes := z122.append 4 z123
theorem z126Ok : Solved pMidTen .post 79 117 z126 :=
  z122Ok.append z123Ok
def z127 : Cubes := z124.append 85 z119
theorem z127Ok : Solved pMidTen .post 79 139 z127 :=
  z124Ok.append z119Ok
def z128 : Cubes := z125.append 150 z126
theorem z128Ok : Solved pMidTen .post 79 267 z128 :=
  z125Ok.append z126Ok
def z129 : Cubes := z128.append 267 z127
theorem z129Ok : Solved pMidTen .post 79 406 z129 :=
  z128Ok.append z127Ok
def z130 : Cubes := (q7xInput.drop 133)
theorem z130Ok : Solved pMidTen .post 80 43 z130 :=
  (q7xDone.slice (a:=133) (m:=43) (by decide +kernel)).of_first
def z131 : Cubes := (q8xInput.drop 0)
theorem z131Ok : Solved pMidTen .post 80 109 z131 :=
  (q8xDone.slice (a:=0) (m:=109) (by decide +kernel)).of_first
def z132 : Cubes := (q15xInput.drop 46)
theorem z132Ok : Solved pMidTen .post 80 8 z132 :=
  (q15xDone.slice (a:=46) (m:=8) (by decide +kernel)).of_first
def z133 : Cubes := (q17xInput.drop 4)
theorem z133Ok : Solved pMidTen .post 80 1 z133 :=
  (q17xDone.slice (a:=4) (m:=1) (by decide +kernel)).of_first
def z134 : Cubes := (q22xInput.drop 75)
theorem z134Ok : Solved pMidTen .post 80 100 z134 :=
  (q22xDone.slice (offset:=75) (m:=100) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q22xLeft.drop 75)) (code:=0x00860084015f0081007f015e007c007a015d00770075015c00720070015b006d006b015a006800660159006300610158005e005c0157015601550154015300f800f70053005100f6004e004a004800f500420040003f00370194009900300192002a019000ec018f00eb018d00e6018b0095014e0189014c01870094018600d6018400d1018200130093017e017c01390092017a0136017801320176012f012e00910172016d0126012500900120016a011c0168011901180110010f010c0163008e010b0160008b) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q22xRight.drop 75)) (code:=0x00870085008300820080007e007d007b007900780076007400730071006f006e006c006a006900670065006400620060005f005d005b005a00590058005700560055005400520050004f004b0049004500440043004100390195003400320193002c0191002400230022018e0020018c001b0019018a0017018800160015014701850146018301400012017f017d013a0138017b013701790134017701310130012d0173016e0128012701240122016b011e0169011b011a01120111010e01640088008d0161008c) (by decide +kernel) (by decide +kernel))
def z135 : Cubes := (q26xInput.drop 56)
theorem z135Ok : Solved pMidTen .post 80 70 z135 :=
  (q26xDone.slice (offset:=56) (m:=70) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q26xLeft.drop 56)) (code:=0x0109010701050103010100ff00fd00fb00f900470046003600f4003500f300f000ef00ee00ed00e500e400e300e200dc00db00da00d900d000cf00ce00cd00100180000c000a00c700c600c500c400be00bd00bc00bb00ba017400080170016f00b400b300b200b100b0008f00ab00aa00a900a800970006016500a100a0009f009e008a009b0001009a0000) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q26xRight.drop 56)) (code:=0x010a0108010601040102010000fe00fc00fa004d004c003e003d003c003b002f00f2002e00f100ea00e900e800e700e000df00de00dd00d500d400d300d200110181000d000b00cb00ca00c900c800c300c200c100c000bf017500090171000700b900b800b700b600b5016c00af00ae00ad00ac00980167016600a500a400a300a20096009d0162009c0089) (by decide +kernel) (by decide +kernel))
def z136 : Cubes := (q29xInput.drop 205)
theorem z136Ok : Solved pMidTen .post 80 33 z136 :=
  (q29xDone.slice (offset:=205) (m:=33) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q29xLeft.drop 205)) (code:=0x00380031002b0152002700250151014f001e001c00e1014d014a014800d701450143014100cc013f013d013b0133012b01290121011d011600a6000301150113010d) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q29xRight.drop 205)) (code:=0x003a0033002d00290028002600210150001f001d001a0018014b014900d8001401440142000f000e013e013c0135012c012a0123011f011700a70005000401140002) (by decide +kernel) (by decide +kernel))
def z137 : Cubes := z130.append 43 z131
theorem z137Ok : Solved pMidTen .post 80 152 z137 :=
  z130Ok.append z131Ok
def z138 : Cubes := z132.append 8 z133
theorem z138Ok : Solved pMidTen .post 80 9 z138 :=
  z132Ok.append z133Ok
def z139 : Cubes := z134.append 100 z135
theorem z139Ok : Solved pMidTen .post 80 170 z139 :=
  z134Ok.append z135Ok
def z140 : Cubes := z137.append 152 z138
theorem z140Ok : Solved pMidTen .post 80 161 z140 :=
  z137Ok.append z138Ok
def z141 : Cubes := z139.append 170 z136
theorem z141Ok : Solved pMidTen .post 80 203 z141 :=
  z139Ok.append z136Ok
def z142 : Cubes := z140.append 161 z141
theorem z142Ok : Solved pMidTen .post 80 364 z142 :=
  z140Ok.append z141Ok
def z143 : Cubes := (q8xInput.drop 109)
theorem z143Ok : Solved pMidTen .post 81 67 z143 :=
  (q8xDone.slice (a:=109) (m:=67) (by decide +kernel)).of_first
def z144 : Cubes := (q9xInput.drop 0)
theorem z144Ok : Solved pMidTen .post 81 45 z144 :=
  (q9xDone.slice (a:=0) (m:=45) (by decide +kernel)).of_first
def z145 : Cubes := (q15xInput.drop 54)
theorem z145Ok : Solved pMidTen .post 81 6 z145 :=
  (q15xDone.slice (a:=54) (m:=6) (by decide +kernel)).of_first
def z146 : Cubes := (q16xInput.drop 0)
theorem z146Ok : Solved pMidTen .post 81 6 z146 :=
  (q16xDone.slice (a:=0) (m:=6) (by decide +kernel)).of_first
def z147 : Cubes := (q22xInput.drop 175)
theorem z147Ok : Solved pMidTen .post 81 81 z147 :=
  (q22xDone.slice (offset:=175) (m:=81) (by decide +kernel)).apply (z142Ok.routeTo (v:=(q22xLeft.drop 175)) (code:=0x008500f90082008000f6007d007b00f30078007600f00073007100ed006e006c00ea0069006700e90064006200e8005f005d00e7005a005800e600550053014a0050004e0149004b004901480046004401470041003f0146003c003a0145003700350144003200300143002d002b01420024001a00100008000501670163015e015a012a0128015600b4011d011b00af009e010e014f014c009d0106010500990098) (by decide +kernel) (by decide +kernel)) (z142Ok.routeTo (v:=(q22xRight.drop 175)) (code:=0x0086008400830081007f007e007c007a007900770075007400720070006f006d006b006a006800660065006300610060005e005c005b005900570056005400520051004f004d004c004a004800470045004300420040003e003d003b003900380036003400330031002f002e002c002a0025001b00110009000601680164015f015b012b01290157011f011e011c01160110010f0150014d010901080107009b009a) (by decide +kernel) (by decide +kernel))
def z148 : Cubes := (q23xInput.drop 0)
theorem z148Ok : Solved pMidTen .post 81 10 z148 :=
  (q23xDone.slice (offset:=0) (m:=10) (by decide +kernel)).apply (z142Ok.routeTo (v:=(q23xLeft.drop 0)) (code:=0x0096009401020091008f00ff008c008a00fc0087) (by decide +kernel) (by decide +kernel)) (z142Ok.routeTo (v:=(q23xRight.drop 0)) (code:=0x00970095009300920090008e008d008b00890088) (by decide +kernel) (by decide +kernel))
def z149 : Cubes := (q26xInput.drop 126)
theorem z149Ok : Solved pMidTen .post 81 61 z149 :=
  (q26xDone.slice (offset:=126) (m:=61) (by decide +kernel)).apply (z142Ok.routeTo (v:=(q26xLeft.drop 126)) (code:=0x0103010000fd00fa00f700f400f100ee00eb002700260021002000e40017001600e2000c00df00de000700dd016b00d900d8016900d400d3016600d2016500ce00cd016000c900c8015d00c70002015c00c300c2015800be00bd00bc009f015500b800b7015300b200a0015100ac00ab0000009c00a300a200a1) (by decide +kernel) (by decide +kernel)) (z142Ok.routeTo (v:=(q26xRight.drop 126)) (code:=0x0104010100fe00fb00f800f500f200ef00ec002900280023002200e50019001800e3000e000d00e0000f00e100dc00db00da016a00d600d5000400d700d100d000cf016100cb00ca016200cc000300c600c500c4015900bf00c100c0000100bb00ba00b9015400b30115015200ae00ad014e014b00a600a500a4) (by decide +kernel) (by decide +kernel))
def z150 : Cubes := (q29xInput.drop 238)
theorem z150Ok : Solved pMidTen .post 81 18 z150 :=
  (q29xDone.slice (offset:=238) (m:=18) (by decide +kernel)).apply (z142Ok.routeTo (v:=(q29xLeft.drop 238)) (code:=0x01320130012e012c012601240122012000b50119011700b00113011100a9010c010a00a7) (by decide +kernel) (by decide +kernel)) (z142Ok.routeTo (v:=(q29xRight.drop 238)) (code:=0x01330131012f012d012701250123012100b6011a011800b10114011200aa010d010b00a8) (by decide +kernel) (by decide +kernel))
def z151 : Cubes := (q30xInput.drop 0)
theorem z151Ok : Solved pMidTen .post 81 12 z151 :=
  (q30xDone.slice (offset:=0) (m:=12) (by decide +kernel)).apply (z142Ok.routeTo (v:=(q30xLeft.drop 0)) (code:=0x001e001c0014001201410140013e013c013a013801360134) (by decide +kernel) (by decide +kernel)) (z142Ok.routeTo (v:=(q30xRight.drop 0)) (code:=0x001f001d00150013000b000a013f013d013b013901370135) (by decide +kernel) (by decide +kernel))
def z152 : Cubes := z143.append 67 z144
theorem z152Ok : Solved pMidTen .post 81 112 z152 :=
  z143Ok.append z144Ok
def z153 : Cubes := z145.append 6 z146
theorem z153Ok : Solved pMidTen .post 81 12 z153 :=
  z145Ok.append z146Ok
def z154 : Cubes := z147.append 81 z148
theorem z154Ok : Solved pMidTen .post 81 91 z154 :=
  z147Ok.append z148Ok
def z155 : Cubes := z149.append 61 z150
theorem z155Ok : Solved pMidTen .post 81 79 z155 :=
  z149Ok.append z150Ok
def z156 : Cubes := z152.append 112 z153
theorem z156Ok : Solved pMidTen .post 81 124 z156 :=
  z152Ok.append z153Ok
def z157 : Cubes := z154.append 91 z155
theorem z157Ok : Solved pMidTen .post 81 170 z157 :=
  z154Ok.append z155Ok
def z158 : Cubes := z156.append 124 z157
theorem z158Ok : Solved pMidTen .post 81 294 z158 :=
  z156Ok.append z157Ok
def z159 : Cubes := z158.append 294 z151
theorem z159Ok : Solved pMidTen .post 81 306 z159 :=
  z158Ok.append z151Ok
def z160 : Cubes := (q9xInput.drop 45)
theorem z160Ok : Solved pMidTen .post 82 42 z160 :=
  (q9xDone.slice (a:=45) (m:=42) (by decide +kernel)).of_first
def z161 : Cubes := (q15xInput.drop 60)
theorem z161Ok : Solved pMidTen .post 82 1 z161 :=
  (q15xDone.slice (a:=60) (m:=1) (by decide +kernel)).of_first
def z162 : Cubes := (q16xInput.drop 6)
theorem z162Ok : Solved pMidTen .post 82 44 z162 :=
  (q16xDone.slice (a:=6) (m:=44) (by decide +kernel)).of_first
def z163 : Cubes := (q23xInput.drop 10)
theorem z163Ok : Solved pMidTen .post 82 83 z163 :=
  (q23xDone.slice (offset:=10) (m:=83) (by decide +kernel)).apply (z159Ok.routeTo (v:=(q23xLeft.drop 10)) (code:=0x00d400d100ce0068006600cb0064006200c80060005e00c5005c005a00c20058005600bf0054005200bc0050004e00b9004b004900b60046004400b30041003f00b0003c003a00ad0037003500aa0032003000a7002d002b00a40028002600a100230021009e001e001c009b0019001700980012000e0095000901300106012e012c00fe012a012800f60126012400ee012200e8012000e6011e00e0011b0118011500740070) (by decide +kernel) (by decide +kernel)) (z159Ok.routeTo (v:=(q23xRight.drop 10)) (code:=0x01130112011100690067011000650063010f0061005f010e005d005b010d00590057010c00550053010b0051004f004d004c004a004800470045004300420040003e003d003b003900380036003400330031002f002e002c002a002900270025002400220020001f001d001b001a001800160013000f000d000a01310006012f012d00ff012b012900f70127012500ef012300e9012100e7011f00e1011c0119011600d70071) (by decide +kernel) (by decide +kernel))
def z164 : Cubes := (q26xInput.drop 187)
theorem z164Ok : Solved pMidTen .post 82 36 z164 :=
  (q26xDone.slice (offset:=187) (m:=36) (by decide +kernel)).apply (z159Ok.routeTo (v:=(q26xLeft.drop 187)) (code:=0x00d500d200cf00cc00c900c600c300c000bd00ba00b700b400b100ae00ab00a800a500a2009f009c0099009600930091008f008d008a00890086011a008500db0081011400800072) (by decide +kernel) (by decide +kernel)) (z159Ok.routeTo (v:=(q26xRight.drop 187)) (code:=0x00d600d300d000cd00ca00c700c400c100be00bb00b800b500b200af00ac00a900a600a300a0009d009a0097009400920090008e008b008c0087011d008800830082011700840073) (by decide +kernel) (by decide +kernel))
def z165 : Cubes := (q30xInput.drop 12)
theorem z165Ok : Solved pMidTen .post 82 28 z165 :=
  (q30xDone.slice (offset:=12) (m:=28) (by decide +kernel)).apply (z159Ok.routeTo (v:=(q30xLeft.drop 12)) (code:=0x00140010010a010901080107010501030102010000fd00fb00fa00f800f500f300f200f000ec00ea00e400e200de00dc00da00d8007e007c) (by decide +kernel) (by decide +kernel)) (z159Ok.routeTo (v:=(q30xRight.drop 12)) (code:=0x00150011000c000b000800070005010400040101000300fc000200f9000100f4000000f100ed00eb00e500e300df00dd007500d9007f007d) (by decide +kernel) (by decide +kernel))
def z166 : Cubes := (q31xInput.drop 0)
theorem z166Ok : Solved pMidTen .post 82 6 z166 :=
  (q31xDone.slice (offset:=0) (m:=6) (by decide +kernel)).apply (z159Ok.routeTo (v:=(q31xLeft.drop 0)) (code:=0x006f006e006d006c006b006a) (by decide +kernel) (by decide +kernel)) (z159Ok.routeTo (v:=(q31xRight.drop 0)) (code:=0x007b007a0079007800770076) (by decide +kernel) (by decide +kernel))
def z167 : Cubes := z160.append 42 z161
theorem z167Ok : Solved pMidTen .post 82 43 z167 :=
  z160Ok.append z161Ok
def z168 : Cubes := z162.append 44 z163
theorem z168Ok : Solved pMidTen .post 82 127 z168 :=
  z162Ok.append z163Ok
def z169 : Cubes := z164.append 36 z165
theorem z169Ok : Solved pMidTen .post 82 64 z169 :=
  z164Ok.append z165Ok
def z170 : Cubes := z167.append 43 z168
theorem z170Ok : Solved pMidTen .post 82 170 z170 :=
  z167Ok.append z168Ok
def z171 : Cubes := z169.append 64 z166
theorem z171Ok : Solved pMidTen .post 82 70 z171 :=
  z169Ok.append z166Ok
def z172 : Cubes := z170.append 170 z171
theorem z172Ok : Solved pMidTen .post 82 240 z172 :=
  z170Ok.append z171Ok
def z173 : Cubes := (q15xInput.drop 61)
theorem z173Ok : Solved pMidTen .post 83 2 z173 :=
  (q15xDone.slice (a:=61) (m:=2) (by decide +kernel)).of_first
def z174 : Cubes := (q23xInput.drop 93)
theorem z174Ok : Solved pMidTen .post 83 63 z174 :=
  (q23xDone.slice (offset:=93) (m:=63) (by decide +kernel)).apply (z172Ok.routeTo (v:=(q23xLeft.drop 93)) (code:=0x00a900a800a700a400a1009e009b009800950092008f00280026008c0024002200890020001e0086001c001a008300180016008000140012007d0010000e007a000c000a007700080006007400040002007100e900e8006e00e600e4006b00e200e0006800de00dc006500da00d8006200d6005e00d400af00d200ab00d0) (by decide +kernel) (by decide +kernel)) (z172Ok.routeTo (v:=(q23xRight.drop 93)) (code:=0x00cd00cc00cb00ca00c900c800c700c600c500c400c30029002700c20025002300c10021001f00c0001d001b00bf0019001700be0015001300bd0011000f00bc000d000b00bb0009000700ba0005000300b90001000000b800e700e500b700e300e100b600df00dd00b500db00d900b400d700b200d500b000d300ac00d1) (by decide +kernel) (by decide +kernel))
def z175 : Cubes := (q26xInput.drop 223)
theorem z175Ok : Solved pMidTen .post 83 28 z175 :=
  (q26xDone.slice (offset:=223) (m:=28) (by decide +kernel)).apply (z172Ok.routeTo (v:=(q26xLeft.drop 223)) (code:=0x00a500a2009f009c0099009600930090008d008a008700840081007e007b007800750072006f006c006900660063005f005b005900ce0057) (by decide +kernel) (by decide +kernel)) (z172Ok.routeTo (v:=(q26xRight.drop 223)) (code:=0x00a600a300a0009d009a009700940091008e008b008800850082007f007c0079007600730070006d006a006700640061005d005a00cf0058) (by decide +kernel) (by decide +kernel))
def z176 : Cubes := (q30xInput.drop 40)
theorem z176Ok : Solved pMidTen .post 83 4 z176 :=
  (q30xDone.slice (offset:=40) (m:=4) (by decide +kernel)).apply (z172Ok.routeTo (v:=(q30xLeft.drop 40)) (code:=0x0060005c00ad00aa) (by decide +kernel) (by decide +kernel)) (z172Ok.routeTo (v:=(q30xRight.drop 40)) (code:=0x00b300b100ae002a) (by decide +kernel) (by decide +kernel))
def z177 : Cubes := (q31xInput.drop 6)
theorem z177Ok : Solved pMidTen .post 83 22 z177 :=
  (q31xDone.slice (offset:=6) (m:=22) (by decide +kernel)).apply (z172Ok.routeTo (v:=(q31xLeft.drop 6)) (code:=0x005500530051004f004d004b00490047004500430041003f003d003b00390037003500330031002f002d002b) (by decide +kernel) (by decide +kernel)) (z172Ok.routeTo (v:=(q31xRight.drop 6)) (code:=0x0056005400520050004e004c004a00480046004400420040003e003c003a00380036003400320030002e002c) (by decide +kernel) (by decide +kernel))
def z178 : Cubes := (q32xInput.drop 0)
theorem z178Ok : Solved pMidTen .post 83 3 z178 :=
  (q32xDone.slice (offset:=0) (m:=3) (by decide +kernel)).apply (z172Ok.routeTo (v:=(q32xLeft.drop 0)) (code:=0x00ee00ec00ea) (by decide +kernel) (by decide +kernel)) (z172Ok.routeTo (v:=(q32xRight.drop 0)) (code:=0x00ef00ed00eb) (by decide +kernel) (by decide +kernel))
def z179 : Cubes := z173.append 2 z174
theorem z179Ok : Solved pMidTen .post 83 65 z179 :=
  z173Ok.append z174Ok
def z180 : Cubes := z175.append 28 z176
theorem z180Ok : Solved pMidTen .post 83 32 z180 :=
  z175Ok.append z176Ok
def z181 : Cubes := z177.append 22 z178
theorem z181Ok : Solved pMidTen .post 83 25 z181 :=
  z177Ok.append z178Ok
def z182 : Cubes := z179.append 65 z180
theorem z182Ok : Solved pMidTen .post 83 97 z182 :=
  z179Ok.append z180Ok
def z183 : Cubes := z182.append 97 z181
theorem z183Ok : Solved pMidTen .post 83 122 z183 :=
  z182Ok.append z181Ok
def z184 : Cubes := (q15xInput.drop 63)
theorem z184Ok : Solved pMidTen .post 84 3 z184 :=
  (q15xDone.slice (a:=63) (m:=3) (by decide +kernel)).of_first
def z185 : Cubes := (q23xInput.drop 156)
theorem z185Ok : Solved pMidTen .post 84 28 z185 :=
  (q23xDone.slice (offset:=156) (m:=28) (by decide +kernel)).apply (z183Ok.routeTo (v:=(q23xLeft.drop 156)) (code:=0x003d003c003b003a003900380037003600330030002d002a002700240021001e001b001800150012000f000c000900070005000300410000) (by decide +kernel) (by decide +kernel)) (z183Ok.routeTo (v:=(q23xRight.drop 156)) (code:=0x005c005b005a0059005800570056005500540053005200510050004f004e004d004c004b004a004900480047004600450044004300420001) (by decide +kernel) (by decide +kernel))
def z186 : Cubes := (q26xInput.drop 251)
theorem z186Ok : Solved pMidTen .post 84 5 z186 :=
  (q26xDone.slice (offset:=251) (m:=5) (by decide +kernel)).apply (z183Ok.routeTo (v:=(q26xLeft.drop 251)) (code:=0x000a0060005f005e005d) (by decide +kernel) (by decide +kernel)) (z183Ok.routeTo (v:=(q26xRight.drop 251)) (code:=0x000b0008000600040002) (by decide +kernel) (by decide +kernel))
def z187 : Cubes := (q27xInput.drop 0)
theorem z187Ok : Solved pMidTen .post 84 14 z187 :=
  (q27xDone.slice (offset:=0) (m:=14) (by decide +kernel)).apply (z183Ok.routeTo (v:=(q27xLeft.drop 0)) (code:=0x00340031002e002b002800250022001f001c0019001600130010000d) (by decide +kernel) (by decide +kernel)) (z183Ok.routeTo (v:=(q27xRight.drop 0)) (code:=0x00350032002f002c0029002600230020001d001a001700140011000e) (by decide +kernel) (by decide +kernel))
def z188 : Cubes := (q31xInput.drop 28)
theorem z188Ok : Solved pMidTen .post 84 3 z188 :=
  (q31xDone.slice (offset:=28) (m:=3) (by decide +kernel)).apply (z183Ok.routeTo (v:=(q31xLeft.drop 28)) (code:=0x0040003f003e) (by decide +kernel) (by decide +kernel)) (z183Ok.routeTo (v:=(q31xRight.drop 28)) (code:=0x007900780077) (by decide +kernel) (by decide +kernel))
def z189 : Cubes := (q32xInput.drop 3)
theorem z189Ok : Solved pMidTen .post 84 11 z189 :=
  (q32xDone.slice (offset:=3) (m:=11) (by decide +kernel)).apply (z183Ok.routeTo (v:=(q32xLeft.drop 3)) (code:=0x007500730071006f006d006b00690067006500630061) (by decide +kernel) (by decide +kernel)) (z183Ok.routeTo (v:=(q32xRight.drop 3)) (code:=0x0076007400720070006e006c006a0068006600640062) (by decide +kernel) (by decide +kernel))
def z190 : Cubes := z184.append 3 z185
theorem z190Ok : Solved pMidTen .post 84 31 z190 :=
  z184Ok.append z185Ok
def z191 : Cubes := z186.append 5 z187
theorem z191Ok : Solved pMidTen .post 84 19 z191 :=
  z186Ok.append z187Ok
def z192 : Cubes := z188.append 3 z189
theorem z192Ok : Solved pMidTen .post 84 14 z192 :=
  z188Ok.append z189Ok
def z193 : Cubes := z190.append 31 z191
theorem z193Ok : Solved pMidTen .post 84 50 z193 :=
  z190Ok.append z191Ok
def z194 : Cubes := z193.append 50 z192
theorem z194Ok : Solved pMidTen .post 84 64 z194 :=
  z193Ok.append z192Ok
def z195 : Cubes := (q23xInput.drop 184)
theorem z195Ok : Solved pMidTen .post 85 21 z195 :=
  (q23xDone.slice (offset:=184) (m:=21) (by decide +kernel)).apply (z194Ok.routeTo (v:=(q23xLeft.drop 184)) (code:=0x0016001500140013001200110010000f000e000d000c000b000a00090008000700060005000400030000) (by decide +kernel) (by decide +kernel)) (z194Ok.routeTo (v:=(q23xRight.drop 184)) (code:=0x00310030002f002e002d002c002b002a0029002800270026002500240023002200210020001f00020001) (by decide +kernel) (by decide +kernel))
def z196 : Cubes := (q31xInput.drop 31)
theorem z196Ok : Solved pMidTen .post 85 11 z196 :=
  (q31xDone.slice (offset:=31) (m:=11) (by decide +kernel)).apply (z194Ok.routeTo (v:=(q31xLeft.drop 31)) (code:=0x003400330032001e001d001c001b001a001900180017) (by decide +kernel) (by decide +kernel)) (z194Ok.routeTo (v:=(q31xRight.drop 31)) (code:=0x003f003e003d003c003b003a00390038003700360035) (by decide +kernel) (by decide +kernel))
def z197 : Cubes := z195.append 21 z196
theorem z197Ok : Solved pMidTen .post 85 32 z197 :=
  z195Ok.append z196Ok
def z198 : Cubes := (q27xInput.drop 14)
theorem z198Ok : Solved pMidTen .post 86 10 z198 :=
  (q27xDone.slice (offset:=14) (m:=10) (by decide +kernel)).apply (z197Ok.routeTo (v:=(q27xLeft.drop 14)) (code:=0x00120010000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z197Ok.routeTo (v:=(q27xRight.drop 14)) (code:=0x00130011000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z199 : Cubes := (q32xInput.drop 14)
theorem z199Ok : Solved pMidTen .post 86 6 z199 :=
  (q32xDone.slice (offset:=14) (m:=6) (by decide +kernel)).apply (z197Ok.routeTo (v:=(q32xLeft.drop 14)) (code:=0x001e001c001a001800160014) (by decide +kernel) (by decide +kernel)) (z197Ok.routeTo (v:=(q32xRight.drop 14)) (code:=0x001f001d001b001900170015) (by decide +kernel) (by decide +kernel))
def z200 : Cubes := z198.append 10 z199
theorem z200Ok : Solved pMidTen .post 86 16 z200 :=
  z198Ok.append z199Ok
def z201 : Cubes := (q27xInput.drop 24)
theorem z201Ok : Solved pMidTen .post 87 5 z201 :=
  (q27xDone.slice (offset:=24) (m:=5) (by decide +kernel)).apply (z200Ok.routeTo (v:=(q27xLeft.drop 24)) (code:=0x00080006000400020000) (by decide +kernel) (by decide +kernel)) (z200Ok.routeTo (v:=(q27xRight.drop 24)) (code:=0x00090007000500030001) (by decide +kernel) (by decide +kernel))
def z202 : Cubes := (q32xInput.drop 20)
theorem z202Ok : Solved pMidTen .post 87 3 z202 :=
  (q32xDone.slice (offset:=20) (m:=3) (by decide +kernel)).apply (z200Ok.routeTo (v:=(q32xLeft.drop 20)) (code:=0x000e000c000a) (by decide +kernel) (by decide +kernel)) (z200Ok.routeTo (v:=(q32xRight.drop 20)) (code:=0x000f000d000b) (by decide +kernel) (by decide +kernel))
def z203 : Cubes := z201.append 5 z202
theorem z203Ok : Solved pMidTen .post 87 8 z203 :=
  z201Ok.append z202Ok
def z204 : Cubes := (q27xInput.drop 29)
theorem z204Ok : Solved pMidTen .post 88 2 z204 :=
  (q27xDone.slice (offset:=29) (m:=2) (by decide +kernel)).apply (z203Ok.routeTo (v:=(q27xLeft.drop 29)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z203Ok.routeTo (v:=(q27xRight.drop 29)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z205 : Cubes := (q32xInput.drop 23)
theorem z205Ok : Solved pMidTen .post 88 2 z205 :=
  (q32xDone.slice (offset:=23) (m:=2) (by decide +kernel)).apply (z203Ok.routeTo (v:=(q32xLeft.drop 23)) (code:=0x00060004) (by decide +kernel) (by decide +kernel)) (z203Ok.routeTo (v:=(q32xRight.drop 23)) (code:=0x00070005) (by decide +kernel) (by decide +kernel))
def z206 : Cubes := z204.append 2 z205
theorem z206Ok : Solved pMidTen .post 88 4 z206 :=
  z204Ok.append z205Ok
def z207 : Cubes := (q27xInput.drop 31)
theorem z207Ok : Solved pMidTen .post 89 1 z207 :=
  (q27xDone.slice (offset:=31) (m:=1) (by decide +kernel)).apply (z206Ok.routeTo (v:=(q27xLeft.drop 31)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z206Ok.routeTo (v:=(q27xRight.drop 31)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z208 : Cubes := (q32xInput.drop 25)
theorem z208Ok : Solved pMidTen .post 89 1 z208 :=
  (q32xDone.slice (offset:=25) (m:=1) (by decide +kernel)).apply (z206Ok.routeTo (v:=(q32xLeft.drop 25)) (code:=0x0002) (by decide +kernel) (by decide +kernel)) (z206Ok.routeTo (v:=(q32xRight.drop 25)) (code:=0x0003) (by decide +kernel) (by decide +kernel))
def z209 : Cubes := z207.append 1 z208
theorem z209Ok : Solved pMidTen .post 89 2 z209 :=
  z207Ok.append z208Ok
def z210 : Cubes := (q32xInput.drop 26)
theorem z210Ok : Solved pMidTen .post 90 1 z210 :=
  (q32xDone.slice (offset:=26) (m:=1) (by decide +kernel)).apply (z209Ok.routeTo (v:=(q32xLeft.drop 26)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z209Ok.routeTo (v:=(q32xRight.drop 26)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
theorem complete : search make pMidTen .post (start pMidTen .post) 90 = none :=
  z210Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenMidTenPost
