import FreeOrder.FullInfo.ThreePost.B0001
import FreeOrder.FullInfo.ThreePost.B0002
import FreeOrder.FullInfo.ThreePost.B0003
import FreeOrder.FullInfo.ThreePost.B0004
import FreeOrder.FullInfo.ThreePost.B0005
import FreeOrder.FullInfo.ThreePost.B0006
import FreeOrder.FullInfo.ThreePost.B0007
import FreeOrder.FullInfo.ThreePost.B0008
import FreeOrder.FullInfo.ThreePost.B0009
import FreeOrder.FullInfo.ThreePost.B0010
import FreeOrder.FullInfo.ThreePost.B0011
import FreeOrder.FullInfo.ThreePost.B0012
import FreeOrder.FullInfo.ThreePost.B0013
import FreeOrder.FullInfo.ThreePost.B0014
import FreeOrder.FullInfo.ThreePost.B0015
import FreeOrder.FullInfo.ThreePost.B0016
import FreeOrder.FullInfo.ThreePost.B0017
import FreeOrder.FullInfo.ThreePost.B0018
import FreeOrder.FullInfo.ThreePost.B0019
import FreeOrder.FullInfo.ThreePost.B0020
import FreeOrder.FullInfo.ThreePost.B0021
import FreeOrder.FullInfo.ThreePost.B0022
import FreeOrder.FullInfo.ThreePost.B0023
import FreeOrder.FullInfo.ThreePost.B0024
import FreeOrder.FullInfo.ThreePost.B0025
import FreeOrder.FullInfo.ThreePost.B0026
import FreeOrder.FullInfo.ThreePost.B0027
import FreeOrder.FullInfo.ThreePost.B0028
import FreeOrder.FullInfo.ThreePost.B0029
import FreeOrder.FullInfo.ThreePost.B0030
import FreeOrder.FullInfo.ThreePost.B0031
import FreeOrder.FullInfo.ThreePost.B0032
import FreeOrder.FullInfo.ThreePost.B0033
import FreeOrder.FullInfo.ThreePost.B0034
import FreeOrder.FullInfo.ThreePost.B0035
import FreeOrder.FullInfo.ThreePost.B0036
import FreeOrder.FullInfo.ThreePost.B0037
import FreeOrder.FullInfo.ThreePost.B0038
import FreeOrder.FullInfo.ThreePost.B0039
import FreeOrder.FullInfo.ThreePost.B0040
import FreeOrder.FullInfo.ThreePost.B0041
import FreeOrder.FullInfo.ThreePost.B0042
import FreeOrder.FullInfo.ThreePost.B0043
import FreeOrder.FullInfo.ThreePost.B0044
import FreeOrder.FullInfo.ThreePost.B0045
import FreeOrder.FullInfo.ThreePost.Raw000
import FreeOrder.FullInfo.ThreePost.Raw001
import FreeOrder.FullInfo.MiddleThree
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenThreePost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q1xInput.drop 0)
theorem z1Ok : Cover pMiddleThree .post 6 z1 :=
  (q1xDone.slice (a:=0) (m:=6) (by decide +kernel)).cover
def z2 : Cubes := (q24xInput.drop 0)
theorem z2Ok : Cover pMiddleThree .post 8 z2 :=
  (q24xDone.slice (a:=0) (m:=8) (by decide +kernel)).cover
def z3 : Cubes := z1.append 6 z2
theorem z3Ok : Cover pMiddleThree .post 14 z3 :=
  z1Ok.append z2Ok
def z4 : Cubes := (q1xInput.drop 6)
theorem z4Ok : Cover pMiddleThree .post 17 z4 :=
  (q1xDone.slice (a:=6) (m:=17) (by decide +kernel)).cover
def z5 : Cubes := (q24xInput.drop 8)
theorem z5Ok : Cover pMiddleThree .post 12 z5 :=
  (q24xDone.slice (a:=8) (m:=12) (by decide +kernel)).cover
def z6 : Cubes := (q46xInput.drop 0)
theorem z6Ok : Cover pMiddleThree .post 1 z6 :=
  (q46xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z3Ok.routeTo (v:=(q46xLeft.drop 0)) (code:=0x0009) (by decide +kernel) (by decide +kernel)) (z3Ok.routeTo (v:=(q46xRight.drop 0)) (code:=0x000a) (by decide +kernel) (by decide +kernel))
def z7 : Cubes := (q53xInput.drop 0)
theorem z7Ok : Cover pMiddleThree .post 5 z7 :=
  (q53xDone.slice (offset:=0) (m:=5) (by decide +kernel)).apply (z3Ok.routeTo (v:=(q53xLeft.drop 0)) (code:=0x00050003000200010000) (by decide +kernel) (by decide +kernel)) (z3Ok.routeTo (v:=(q53xRight.drop 0)) (code:=0x000c000b000800070006) (by decide +kernel) (by decide +kernel))
def z8 : Cubes := (q58xInput.drop 0)
theorem z8Ok : Cover pMiddleThree .post 1 z8 :=
  (q58xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z3Ok.routeTo (v:=(q58xLeft.drop 0)) (code:=0x0004) (by decide +kernel) (by decide +kernel)) (z3Ok.routeTo (v:=(q58xRight.drop 0)) (code:=0x000d) (by decide +kernel) (by decide +kernel))
def z9 : Cubes := z4.append 17 z5
theorem z9Ok : Cover pMiddleThree .post 29 z9 :=
  z4Ok.append z5Ok
def z10 : Cubes := z6.append 1 z7
theorem z10Ok : Cover pMiddleThree .post 6 z10 :=
  z6Ok.append z7Ok
def z11 : Cubes := z9.append 29 z10
theorem z11Ok : Cover pMiddleThree .post 35 z11 :=
  z9Ok.append z10Ok
def z12 : Cubes := z11.append 35 z8
theorem z12Ok : Cover pMiddleThree .post 36 z12 :=
  z11Ok.append z8Ok
def z13 : Cubes := (q1xInput.drop 23)
theorem z13Ok : Cover pMiddleThree .post 33 z13 :=
  (q1xDone.slice (a:=23) (m:=33) (by decide +kernel)).cover
def z14 : Cubes := (q24xInput.drop 20)
theorem z14Ok : Cover pMiddleThree .post 19 z14 :=
  (q24xDone.slice (a:=20) (m:=19) (by decide +kernel)).cover
def z15 : Cubes := (q46xInput.drop 1)
theorem z15Ok : Cover pMiddleThree .post 6 z15 :=
  (q46xDone.slice (offset:=1) (m:=6) (by decide +kernel)).apply (z12Ok.routeTo (v:=(q46xLeft.drop 1)) (code:=0x000e00230018001600140001) (by decide +kernel) (by decide +kernel)) (z12Ok.routeTo (v:=(q46xRight.drop 1)) (code:=0x000f000d0019001700150002) (by decide +kernel) (by decide +kernel))
def z16 : Cubes := (q53xInput.drop 5)
theorem z16Ok : Cover pMiddleThree .post 3 z16 :=
  (q53xDone.slice (offset:=5) (m:=3) (by decide +kernel)).apply (z12Ok.routeTo (v:=(q53xLeft.drop 5)) (code:=0x001000040003) (by decide +kernel) (by decide +kernel)) (z12Ok.routeTo (v:=(q53xRight.drop 5)) (code:=0x001c00130012) (by decide +kernel) (by decide +kernel))
def z17 : Cubes := (q58xInput.drop 1)
theorem z17Ok : Cover pMiddleThree .post 9 z17 :=
  (q58xDone.slice (offset:=1) (m:=9) (by decide +kernel)).apply (z12Ok.routeTo (v:=(q58xLeft.drop 1)) (code:=0x000c000b000a000900080007000600050000) (by decide +kernel) (by decide +kernel)) (z12Ok.routeTo (v:=(q58xRight.drop 1)) (code:=0x001b0022001a0021001d0020001f001e0011) (by decide +kernel) (by decide +kernel))
def z18 : Cubes := z13.append 33 z14
theorem z18Ok : Cover pMiddleThree .post 52 z18 :=
  z13Ok.append z14Ok
def z19 : Cubes := z15.append 6 z16
theorem z19Ok : Cover pMiddleThree .post 9 z19 :=
  z15Ok.append z16Ok
def z20 : Cubes := z18.append 52 z19
theorem z20Ok : Cover pMiddleThree .post 61 z20 :=
  z18Ok.append z19Ok
def z21 : Cubes := z20.append 61 z17
theorem z21Ok : Cover pMiddleThree .post 70 z21 :=
  z20Ok.append z17Ok
def z22 : Cubes := (q1xInput.drop 56)
theorem z22Ok : Cover pMiddleThree .post 40 z22 :=
  (q1xDone.slice (a:=56) (m:=40) (by decide +kernel)).cover
def z23 : Cubes := (q24xInput.drop 39)
theorem z23Ok : Cover pMiddleThree .post 21 z23 :=
  (q24xDone.slice (a:=39) (m:=21) (by decide +kernel)).cover
def z24 : Cubes := (q46xInput.drop 7)
theorem z24Ok : Cover pMiddleThree .post 10 z24 :=
  (q46xDone.slice (offset:=7) (m:=10) (by decide +kernel)).apply (z21Ok.routeTo (v:=(q46xLeft.drop 7)) (code:=0x0033002f001d003800430042003f003e00230021) (by decide +kernel) (by decide +kernel)) (z21Ok.routeTo (v:=(q46xRight.drop 7)) (code:=0x00200030001e001b004400120040000a003d0000) (by decide +kernel) (by decide +kernel))
def z25 : Cubes := (q53xInput.drop 8)
theorem z25Ok : Cover pMiddleThree .post 11 z25 :=
  (q53xDone.slice (offset:=8) (m:=11) (by decide +kernel)).apply (z21Ok.routeTo (v:=(q53xLeft.drop 8)) (code:=0x001f0039001a00160013000c000b0008000200340001) (by decide +kernel) (by decide +kernel)) (z21Ok.routeTo (v:=(q53xRight.drop 8)) (code:=0x00320031002b0017002a002700110009002500240022) (by decide +kernel) (by decide +kernel))
def z26 : Cubes := (q58xInput.drop 10)
theorem z26Ok : Cover pMiddleThree .post 14 z26 :=
  (q58xDone.slice (offset:=10) (m:=14) (by decide +kernel)).apply (z21Ok.routeTo (v:=(q58xLeft.drop 10)) (code:=0x001c00190018001500140010000f000e000d00070006000500040003) (by decide +kernel) (by decide +kernel)) (z21Ok.routeTo (v:=(q58xRight.drop 10)) (code:=0x003c002e002d0045002c003700290041003600350028003b0026003a) (by decide +kernel) (by decide +kernel))
def z27 : Cubes := z22.append 40 z23
theorem z27Ok : Cover pMiddleThree .post 61 z27 :=
  z22Ok.append z23Ok
def z28 : Cubes := z24.append 10 z25
theorem z28Ok : Cover pMiddleThree .post 21 z28 :=
  z24Ok.append z25Ok
def z29 : Cubes := z27.append 61 z28
theorem z29Ok : Cover pMiddleThree .post 82 z29 :=
  z27Ok.append z28Ok
def z30 : Cubes := z29.append 82 z26
theorem z30Ok : Cover pMiddleThree .post 96 z30 :=
  z29Ok.append z26Ok
def z31 : Cubes := (q1xInput.drop 96)
theorem z31Ok : Cover pMiddleThree .post 48 z31 :=
  (q1xDone.slice (a:=96) (m:=48) (by decide +kernel)).cover
def z32 : Cubes := (q24xInput.drop 60)
theorem z32Ok : Cover pMiddleThree .post 34 z32 :=
  (q24xDone.slice (a:=60) (m:=34) (by decide +kernel)).cover
def z33 : Cubes := (q46xInput.drop 17)
theorem z33Ok : Cover pMiddleThree .post 11 z33 :=
  (q46xDone.slice (offset:=17) (m:=11) (by decide +kernel)).apply (z30Ok.routeTo (v:=(q46xLeft.drop 17)) (code:=0x00380021005d004e00310059002e004b004a00550000) (by decide +kernel) (by decide +kernel)) (z30Ok.routeTo (v:=(q46xRight.drop 17)) (code:=0x003b0022005e001a004d005a004c0010000e00560001) (by decide +kernel) (by decide +kernel))
def z34 : Cubes := (q53xInput.drop 19)
theorem z34Ok : Cover pMiddleThree .post 18 z34 :=
  (q53xDone.slice (offset:=19) (m:=18) (by decide +kernel)).apply (z30Ok.routeTo (v:=(q53xLeft.drop 19)) (code:=0x0026002500240023001f001b0019005c005b005800570011000f00540053000a00080007) (by decide +kernel) (by decide +kernel)) (z30Ok.routeTo (v:=(q53xRight.drop 19)) (code:=0x003a003900370046005f00330042003500340030002f002d0040002c002b0052003d0029) (by decide +kernel) (by decide +kernel))
def z35 : Cubes := (q58xInput.drop 24)
theorem z35Ok : Cover pMiddleThree .post 19 z35 :=
  (q58xDone.slice (offset:=24) (m:=19) (by decide +kernel)).apply (z30Ok.routeTo (v:=(q58xLeft.drop 24)) (code:=0x00270020001e001d004f001800170015001400130012000d000b004700060005000400030002) (by decide +kernel) (by decide +kernel)) (z30Ok.routeTo (v:=(q58xRight.drop 24)) (code:=0x003c005100500045003600440043001c003200160041003f000c002a00490048003e00090028) (by decide +kernel) (by decide +kernel))
def z36 : Cubes := z31.append 48 z32
theorem z36Ok : Cover pMiddleThree .post 82 z36 :=
  z31Ok.append z32Ok
def z37 : Cubes := z33.append 11 z34
theorem z37Ok : Cover pMiddleThree .post 29 z37 :=
  z33Ok.append z34Ok
def z38 : Cubes := z36.append 82 z37
theorem z38Ok : Cover pMiddleThree .post 111 z38 :=
  z36Ok.append z37Ok
def z39 : Cubes := z38.append 111 z35
theorem z39Ok : Cover pMiddleThree .post 130 z39 :=
  z38Ok.append z35Ok
def z40 : Cubes := (q1xInput.drop 144)
theorem z40Ok : Cover pMiddleThree .post 48 z40 :=
  (q1xDone.slice (a:=144) (m:=48) (by decide +kernel)).cover
def z41 : Cubes := (q2xInput.drop 0)
theorem z41Ok : Cover pMiddleThree .post 64 z41 :=
  (q2xDone.slice (a:=0) (m:=64) (by decide +kernel)).cover
def z42 : Cubes := (q24xInput.drop 94)
theorem z42Ok : Cover pMiddleThree .post 55 z42 :=
  (q24xDone.slice (a:=94) (m:=55) (by decide +kernel)).cover
def z43 : Cubes := (q46xInput.drop 28)
theorem z43Ok : Cover pMiddleThree .post 33 z43 :=
  (q46xDone.slice (offset:=28) (m:=33) (by decide +kernel)).apply (z39Ok.routeTo (v:=(q46xLeft.drop 28)) (code:=0x004f0081004d004b002a00490026005b007f00440041007c00660019007a00400078003f0064003c0055006000750039000a00380072007000340003003200310052) (by decide +kernel) (by decide +kernel)) (z39Ok.routeTo (v:=(q46xRight.drop 28)) (code:=0x0050002e002c005c002b004a002700230080007d001f001c0067001a001600790014001300650010000f0061000d003a000b007400730007003500040033006f0001) (by decide +kernel) (by decide +kernel))
def z44 : Cubes := (q53xInput.drop 37)
theorem z44Ok : Cover pMiddleThree .post 10 z44 :=
  (q53xDone.slice (offset:=37) (m:=10) (by decide +kernel)).apply (z39Ok.routeTo (v:=(q53xLeft.drop 37)) (code:=0x002f007e001e007b00770076000c007100020000) (by decide +kernel) (by decide +kernel)) (z39Ok.routeTo (v:=(q53xRight.drop 37)) (code:=0x005100450042005a00570053003b003700360030) (by decide +kernel) (by decide +kernel))
def z45 : Cubes := (q58xInput.drop 43)
theorem z45Ok : Cover pMiddleThree .post 22 z45 :=
  (q58xDone.slice (offset:=43) (m:=22) (by decide +kernel)).apply (z39Ok.routeTo (v:=(q58xLeft.drop 43)) (code:=0x002d00290028006c0025002400220020001d001b0058001800170015005600120011000e0009000800060005) (by decide +kernel) (by decide +kernel)) (z39Ok.routeTo (v:=(q58xRight.drop 43)) (code:=0x004e006e006d004c00480047006b00210043006a0046005900680069003e0063003d00620054005f005e005d) (by decide +kernel) (by decide +kernel))
def z46 : Cubes := z40.append 48 z41
theorem z46Ok : Cover pMiddleThree .post 112 z46 :=
  z40Ok.append z41Ok
def z47 : Cubes := z42.append 55 z43
theorem z47Ok : Cover pMiddleThree .post 88 z47 :=
  z42Ok.append z43Ok
def z48 : Cubes := z44.append 10 z45
theorem z48Ok : Cover pMiddleThree .post 32 z48 :=
  z44Ok.append z45Ok
def z49 : Cubes := z46.append 112 z47
theorem z49Ok : Cover pMiddleThree .post 200 z49 :=
  z46Ok.append z47Ok
def z50 : Cubes := z49.append 200 z48
theorem z50Ok : Cover pMiddleThree .post 232 z50 :=
  z49Ok.append z48Ok
def z51 : Cubes := (q2xInput.drop 64)
theorem z51Ok : Cover pMiddleThree .post 128 z51 :=
  (q2xDone.slice (a:=64) (m:=128) (by decide +kernel)).cover
def z52 : Cubes := (q3xInput.drop 0)
theorem z52Ok : Cover pMiddleThree .post 118 z52 :=
  (q3xDone.slice (a:=0) (m:=118) (by decide +kernel)).cover
def z53 : Cubes := (q24xInput.drop 149)
theorem z53Ok : Cover pMiddleThree .post 43 z53 :=
  (q24xDone.slice (a:=149) (m:=43) (by decide +kernel)).cover
def z54 : Cubes := (q25xInput.drop 0)
theorem z54Ok : Cover pMiddleThree .post 21 z54 :=
  (q25xDone.slice (a:=0) (m:=21) (by decide +kernel)).cover
def z55 : Cubes := (q46xInput.drop 61)
theorem z55Ok : Cover pMiddleThree .post 52 z55 :=
  (q46xDone.slice (offset:=61) (m:=52) (by decide +kernel)).apply (z50Ok.routeTo (v:=(q46xLeft.drop 61)) (code:=0x00a500a3006e006a0064006300610060005e005c005a00580056005400520050004e004c004a00480046009e009c00c60099003b00390037003500330031002f00e500c20096009400e1002800260089008800850083001a007d00af00ae00d20076007400090007) (by decide +kernel) (by decide +kernel)) (z50Ok.routeTo (v:=(q46xRight.drop 61)) (code:=0x00a600a4006f006b0065006d0062006c005f005d005b00590057005500530051004f004d004b00490047004400430042009a003c003a0038003600340032003000e600e400c5003e00c000290027008a00bd008f0084001b00b4001200b200d300770075000a0008) (by decide +kernel) (by decide +kernel))
def z56 : Cubes := (q53xInput.drop 47)
theorem z56Ok : Cover pMiddleThree .post 34 z56 :=
  (q53xDone.slice (offset:=47) (m:=34) (by decide +kernel)).apply (z50Ok.routeTo (v:=(q53xLeft.drop 47)) (code:=0x0068006700660041003f00c3002e002d002c00e000cf00df002500bc0023001f00b6001e001d001c00d7001400130011000e000d000c00ac00aa00040003000200010000) (by decide +kernel) (by decide +kernel)) (z50Ok.routeTo (v:=(q53xRight.drop 47)) (code:=0x00a200a100a000e7009d00c40093009200e20095008e008d00bf00d000240087008600ba00dc00db007e007c007b00d500b000d400ad00ca0079007300c8007200710070) (by decide +kernel) (by decide +kernel))
def z57 : Cubes := (q58xInput.drop 65)
theorem z57Ok : Cover pMiddleThree .post 30 z57 :=
  (q58xDone.slice (offset:=65) (m:=30) (by decide +kernel)).apply (z50Ok.routeTo (v:=(q58xLeft.drop 65)) (code:=0x006900450040003d00c100e3002b002a00b900da0022002100b8002000b70019001800d800170016001500b100cb0010000f00c9000b00a900060005) (by decide +kernel) (by decide +kernel)) (z50Ok.routeTo (v:=(q58xRight.drop 65)) (code:=0x00d100c7009f009b009800970091009000be008c00de00ce008b00bb00dd00820081008000b300cd00b500d9007f00d600cc007a00ab007800a700a8) (by decide +kernel) (by decide +kernel))
def z58 : Cubes := z51.append 128 z52
theorem z58Ok : Cover pMiddleThree .post 246 z58 :=
  z51Ok.append z52Ok
def z59 : Cubes := z53.append 43 z54
theorem z59Ok : Cover pMiddleThree .post 64 z59 :=
  z53Ok.append z54Ok
def z60 : Cubes := z55.append 52 z56
theorem z60Ok : Cover pMiddleThree .post 86 z60 :=
  z55Ok.append z56Ok
def z61 : Cubes := z58.append 246 z59
theorem z61Ok : Cover pMiddleThree .post 310 z61 :=
  z58Ok.append z59Ok
def z62 : Cubes := z60.append 86 z57
theorem z62Ok : Cover pMiddleThree .post 116 z62 :=
  z60Ok.append z57Ok
def z63 : Cubes := z61.append 310 z62
theorem z63Ok : Cover pMiddleThree .post 426 z63 :=
  z61Ok.append z62Ok
def z64 : Cubes := (q3xInput.drop 118)
theorem z64Ok : Cover pMiddleThree .post 74 z64 :=
  (q3xDone.slice (a:=118) (m:=74) (by decide +kernel)).cover
def z65 : Cubes := q4xInput
theorem z65Ok : Cover pMiddleThree .post 192 z65 :=
  q4xDone.cover
def z66 : Cubes := (q5xInput.drop 0)
theorem z66Ok : Cover pMiddleThree .post 46 z66 :=
  (q5xDone.slice (a:=0) (m:=46) (by decide +kernel)).cover
def z67 : Cubes := (q25xInput.drop 21)
theorem z67Ok : Cover pMiddleThree .post 104 z67 :=
  (q25xDone.slice (a:=21) (m:=104) (by decide +kernel)).cover
def z68 : Cubes := (q40xInput.drop 0)
theorem z68Ok : Cover pMiddleThree .post 1 z68 :=
  (q40xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z69 : Cubes := (q46xInput.drop 113)
theorem z69Ok : Cover pMiddleThree .post 132 z69 :=
  (q46xDone.slice (offset:=113) (m:=132) (by decide +kernel)).apply (z63Ok.routeTo (v:=(q46xLeft.drop 113)) (code:=0x01330131012c012a0124012200e600e300da00d800d700d500d400d200d000ce00cd00cb00c900c800c700c500c3016700c000bf00bd00bb00b900b700b500b300b1011b011901a9018900ab00a700a500a300a1009f009d009b009900970095009301630161015f015d015b0155008e008a00880086008400820080007e007c007a01110071006f006d006b006800650063014c0060005b0059005700550051004f004c004a01a40182010c01440143003f003e003d003b003900380036003500330031002f002e002d002b0029002800260025017d01a0019e013f019b0105017a013e01010195019300fe019100110172016f0139018e000f000c01370136016c00f800020000) (by decide +kernel) (by decide +kernel)) (z63Ok.routeTo (v:=(q46xRight.drop 113)) (code:=0x01340132012d012b0125012300e700e400db00d900e900d600e800d300d100cf00e500cc00ca00e200e100c600c400c200c100e000be00bc00ba00b800b600b400b2011c011a00ae00ad00ac00a800a600a400a200a0009e009c009a009800960094016401620160015e015c0156008f008b00890087008500830081007f007d007b007500720070006e006c006900660064014d014b014a005a0058005600520050004d004b01a50183004300420040006a00620061003c003a005f0037005c00340032003000540053002c002a004e00270049002401a1019f019d019c0022001f001e01020196019400ff01920012017401730190018f00160010000b0007016d00f900030001) (by decide +kernel) (by decide +kernel))
def z70 : Cubes := (q53xInput.drop 81)
theorem z70Ok : Cover pMiddleThree .post 31 z70 :=
  (q53xDone.slice (offset:=81) (m:=31) (by decide +kernel)).apply (z63Ok.routeTo (v:=(q53xLeft.drop 81)) (code:=0x00f500f400f100f000ec00eb00de00af01a801530079007801a70148004801a30041002300210020019a019800190018013b000e000d00090008018c0006) (by decide +kernel) (by decide +kernel)) (z63Ok.routeTo (v:=(q53xRight.drop 81)) (code:=0x016901350168012e012801270121011d01180117015201540115010f0146010d01450141017f017e01060103013d013c00fd013800fc0171017000fa018d) (by decide +kernel) (by decide +kernel))
def z71 : Cubes := (q58xInput.drop 95)
theorem z71Ok : Cover pMiddleThree .post 50 z71 :=
  (q58xDone.slice (offset:=95) (m:=50) (by decide +kernel)).apply (z63Ok.routeTo (v:=(q58xLeft.drop 95)) (code:=0x00f300f200ee00ed00ea00dd00dc00b0016600aa00a9009200910090008d008c0187007601a60151007400730067005e005d0147004700460045004401a20181018001420140001d001c0199001b001a01770017001500140013000a016e0005000400f6) (by decide +kernel) (by decide +kernel)) (z63Ok.routeTo (v:=(q58xRight.drop 95)) (code:=0x0130012f00ef0129012600df0120011f011e018b018a0165015a0159015801570116011401130112018800770150014f014e01100186014901850184010e010b010a01090108017c017b01070179017801040197017601750100013a00fb016b016a00f7) (by decide +kernel) (by decide +kernel))
def z72 : Cubes := z64.append 74 z65
theorem z72Ok : Cover pMiddleThree .post 266 z72 :=
  z64Ok.append z65Ok
def z73 : Cubes := z66.append 46 z67
theorem z73Ok : Cover pMiddleThree .post 150 z73 :=
  z66Ok.append z67Ok
def z74 : Cubes := z68.append 1 z69
theorem z74Ok : Cover pMiddleThree .post 133 z74 :=
  z68Ok.append z69Ok
def z75 : Cubes := z70.append 31 z71
theorem z75Ok : Cover pMiddleThree .post 81 z75 :=
  z70Ok.append z71Ok
def z76 : Cubes := z72.append 266 z73
theorem z76Ok : Cover pMiddleThree .post 416 z76 :=
  z72Ok.append z73Ok
def z77 : Cubes := z74.append 133 z75
theorem z77Ok : Cover pMiddleThree .post 214 z77 :=
  z74Ok.append z75Ok
def z78 : Cubes := z76.append 416 z77
theorem z78Ok : Cover pMiddleThree .post 630 z78 :=
  z76Ok.append z77Ok
def z79 : Cubes := (q5xInput.drop 46)
theorem z79Ok : Cover pMiddleThree .post 146 z79 :=
  (q5xDone.slice (a:=46) (m:=146) (by decide +kernel)).cover
def z80 : Cubes := q6xInput
theorem z80Ok : Cover pMiddleThree .post 192 z80 :=
  q6xDone.cover
def z81 : Cubes := (q7xInput.drop 0)
theorem z81Ok : Cover pMiddleThree .post 179 z81 :=
  (q7xDone.slice (a:=0) (m:=179) (by decide +kernel)).cover
def z82 : Cubes := (q25xInput.drop 125)
theorem z82Ok : Cover pMiddleThree .post 67 z82 :=
  (q25xDone.slice (a:=125) (m:=67) (by decide +kernel)).cover
def z83 : Cubes := (q26xInput.drop 0)
theorem z83Ok : Cover pMiddleThree .post 146 z83 :=
  (q26xDone.slice (a:=0) (m:=146) (by decide +kernel)).cover
def z84 : Cubes := (q40xInput.drop 1)
theorem z84Ok : Cover pMiddleThree .post 3 z84 :=
  (q40xDone.slice (a:=1) (m:=3) (by decide +kernel)).cover
def z85 : Cubes := (q46xInput.drop 245)
theorem z85Ok : Cover pMiddleThree .post 155 z85 :=
  (q46xDone.slice (offset:=245) (m:=155) (by decide +kernel)).apply (z78Ok.routeTo (v:=(q46xLeft.drop 245)) (code:=0x019e019c0136019901970192018f018d018a0188018602740184012f02730180017e017c023f017a027101790177017601740171016f016d0126012401220120011d016a011a0118011501130111010e021e010b010901060103010100ff00fd00fb00f901670164027000f10161026f015f00ee00ec00ea00e800e600e400e300e100df00cf00cd00c800c600c4026d015d0159015700be026b00bb00b8015500b600b400b200af00ad00ab00a900a70089008700850265026302600152007a0078007600730060005e014e014d025b0257005b0057014a0052004f004d004b004a00460045003b003a003800360255014801460230025000320144024e002b00290027002500230021001f001d001b024d01430142024a0017014101ad013e013d0227013b0245000600040002013a01a200000138) (by decide +kernel) (by decide +kernel)) (z78Ok.routeTo (v:=(q46xRight.drop 245)) (code:=0x019f019d0137019b019801930190018e018b01890187027502220130012d01830181017d0272017b012a012b0178021f017501720170016e0127012501230121011e016b011b0119011601140112010f010d010c010a010701040102010000fe00fc00fa0168016500f3011c016200ef0160011700ed00eb011000e700e5010800e200e000f800f700f600c700c5026e0203015a015800bf026c00bc00b9015600b700b500b300b000ae00ac00aa00a8008a0088008602370264007f007e007b0079007700740061005f0262015302610234007d007c014b00750050004e004c006e004701c3003c005d003900370256025301470231022f00330145024f002c002a00280026002400220020001e001c022e01b201af024b001800160015013f02490228013c024600070005000301a3000101a10139) (by decide +kernel) (by decide +kernel))
def z86 : Cubes := (q53xInput.drop 112)
theorem z86Ok : Cover pMiddleThree .post 31 z86 :=
  (q53xDone.slice (offset:=112) (m:=31) (by decide +kernel)).apply (z78Ok.routeTo (v:=(q53xLeft.drop 112)) (code:=0x01290105021a0219021600d200ce01fc01fa01f9008d008c008b01e4008101d301d2025c01cc01c801be01bb003d01b60030024c01aa0248000f000e000d) (by decide +kernel) (by decide +kernel)) (z78Ok.routeTo (v:=(q53xRight.drop 112)) (code:=0x0220021d00e9021c021b020b020601fe01fd00b1009101e601e5023b023801d501d40151005101c901bf01bd01bc01b701ba01b1014001a901ac01a701a6) (by decide +kernel) (by decide +kernel))
def z87 : Cubes := (q58xInput.drop 145)
theorem z87Ok : Cover pMiddleThree .post 129 z87 :=
  (q58xDone.slice (offset:=145) (m:=129) (by decide +kernel)).apply (z78Ok.routeTo (v:=(q58xLeft.drop 145)) (code:=0x013501340243024201320224013102410240012e012c023e0128011f00f500f400f200f000de00dd00dc00db00da00d900d800d700d600d500d400d300d100d000cc00cb00ca00c9023c00c201ff00c100c000bd00ba00a600a500a400a300a200a100a0009f009e009d009c009b009a009900980097009600950094009300920090008f008e0084008300820080007200710070006f006d006c006b006a0069006800670066006500640063006201d0005c02590258005a0059005800560055005400530049004800440043004200410040003f003e00350252025100340031002f002e002d001a00190014001301ab001200110010000c000b000a000900080244) (by decide +kernel) (by decide +kernel)) (z78Ok.routeTo (v:=(q58xRight.drop 145)) (code:=0x019a019601950194013301910223018c018501820221017f0173016c01690166023d016302180214021702130215021202110210020f020e020d020c020a02090208020702050204015e0202015c00c3015b0201020001fb01f601f801f501f701f401f301f201f101f0026a01ef0269026801ee01ed01ec0267026601ea01e801eb01e901e7023a01e30154023901e201e001e101df01de025f01dd01dc01db01da025e025d01d901d701d801d6023602350150014f01ce023301d101cf014c025a01cd01cb01ca01c701c601c201c501c401c101c002320254014901b901b501b401b801b3022d01b0022c01ae022b01a8022a022901a5022501a40226024701a0) (by decide +kernel) (by decide +kernel))
def z88 : Cubes := z79.append 146 z80
theorem z88Ok : Cover pMiddleThree .post 338 z88 :=
  z79Ok.append z80Ok
def z89 : Cubes := z81.append 179 z82
theorem z89Ok : Cover pMiddleThree .post 246 z89 :=
  z81Ok.append z82Ok
def z90 : Cubes := z83.append 146 z84
theorem z90Ok : Cover pMiddleThree .post 149 z90 :=
  z83Ok.append z84Ok
def z91 : Cubes := z85.append 155 z86
theorem z91Ok : Cover pMiddleThree .post 186 z91 :=
  z85Ok.append z86Ok
def z92 : Cubes := z88.append 338 z89
theorem z92Ok : Cover pMiddleThree .post 584 z92 :=
  z88Ok.append z89Ok
def z93 : Cubes := z90.append 149 z91
theorem z93Ok : Cover pMiddleThree .post 335 z93 :=
  z90Ok.append z91Ok
def z94 : Cubes := z92.append 584 z93
theorem z94Ok : Cover pMiddleThree .post 919 z94 :=
  z92Ok.append z93Ok
def z95 : Cubes := z94.append 919 z87
theorem z95Ok : Cover pMiddleThree .post 1048 z95 :=
  z94Ok.append z87Ok
def z96 : Cubes := (q7xInput.drop 179)
theorem z96Ok : Cover pMiddleThree .post 13 z96 :=
  (q7xDone.slice (a:=179) (m:=13) (by decide +kernel)).cover
def z97 : Cubes := q8xInput
theorem z97Ok : Cover pMiddleThree .post 192 z97 :=
  q8xDone.cover
def z98 : Cubes := q9xInput
theorem z98Ok : Cover pMiddleThree .post 192 z98 :=
  q9xDone.cover
def z99 : Cubes := q10xInput
theorem z99Ok : Cover pMiddleThree .post 192 z99 :=
  q10xDone.cover
def z100 : Cubes := q11xInput
theorem z100Ok : Cover pMiddleThree .post 192 z100 :=
  q11xDone.cover
def z101 : Cubes := (q12xInput.drop 0)
theorem z101Ok : Cover pMiddleThree .post 3 z101 :=
  (q12xDone.slice (a:=0) (m:=3) (by decide +kernel)).cover
def z102 : Cubes := (q26xInput.drop 146)
theorem z102Ok : Cover pMiddleThree .post 46 z102 :=
  (q26xDone.slice (a:=146) (m:=46) (by decide +kernel)).cover
def z103 : Cubes := q27xInput
theorem z103Ok : Cover pMiddleThree .post 192 z103 :=
  q27xDone.cover
def z104 : Cubes := (q28xInput.drop 0)
theorem z104Ok : Cover pMiddleThree .post 55 z104 :=
  (q28xDone.slice (a:=0) (m:=55) (by decide +kernel)).cover
def z105 : Cubes := (q40xInput.drop 4)
theorem z105Ok : Cover pMiddleThree .post 2 z105 :=
  (q40xDone.slice (a:=4) (m:=2) (by decide +kernel)).cover
def z106 : Cubes := (q41xInput.drop 0)
theorem z106Ok : Cover pMiddleThree .post 1 z106 :=
  (q41xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z107 : Cubes := (q46xInput.drop 400)
theorem z107Ok : Cover pMiddleThree .post 112 z107 :=
  (q46xDone.slice (offset:=400) (m:=112) (by decide +kernel)).apply (z95Ok.routeTo (v:=(q46xLeft.drop 400)) (code:=0x013801360134012f012d012b0129012701240121011a011801160113010f010d023e0239032c0329010800fa00f800f600f400ee00ec00e800e600e400e200e000df00dd00dc00da00d900d700d500d000ce00cc00ca00c300bf00bd0235023103d200b900b500b200b000a800a500a0009e0090008e022a03bd0227008900860080007d007b007700730072006f006b005e005c005a022502fa021e005700540050004c004800460042003d0031002f002d002b0029021b00240021001f001d001b001900170212021000150013020e000e000c0398020c039702de02080002) (by decide +kernel) (by decide +kernel)) (z95Ok.routeTo (v:=(q46xRight.drop 400)) (code:=0x0175013701350130016b012c012a012801250122015b0119011701580110010e023f023a0150010b010900fb00f900f700f500ef00ed012e00e700e500e300e1012600de012300db012000d800d600d100cf00cd00cb00c400c000be0236023203d300ba00b600b300b100a900a600a1009f0091008f022b03be022e008a0087008100ad007c007800a400a20070006c008d005d005b022603a8021f008200550051004d004900470043003e00320030002e002c002a021c002500220020001e001c001a001802130218001600140023000f000d0399020d020a02df02090003) (by decide +kernel) (by decide +kernel))
def z108 : Cubes := (q47xInput.drop 0)
theorem z108Ok : Cover pMiddleThree .post 96 z108 :=
  (q47xDone.slice (offset:=0) (m:=96) (by decide +kernel)).apply (z95Ok.routeTo (v:=(q47xLeft.drop 0)) (code:=0x02d802d602d402cc02cb02c902c402bc02b502b002ae02a902a501e802a1029f029d01e502990295029302910290028d028b02880285028402820280027d027b0279027702750272026f026d026b02690267026501d501d301d101cf02630260025e025c035c025a0258025601c901c201c001bd01bb01b901b601b101ac01aa01a701a301a0019e019a01980195019301900253040a024f024d018c0180017e017801760170016e016c016901670162015d01590247024301440140013e013c) (by decide +kernel) (by decide +kernel)) (z95Ok.routeTo (v:=(q47xRight.drop 0)) (code:=0x02d902d702d502cd02d102ca02c502bd02b602b102af02aa02a601e902a202a0029e01e6029c02960294029201e0028e028c02890287028602830281027e027c027a02780276027302700271026c026a01d7026601d601d401d201d001d90268025f025d01cd025b0259025701ca01c301c101be01bc01ba01b701b201ad01ab01a801a401a1019f019b0199019601940191025403580250024e018d0181017f017901770171016f016d016a01680163015e015a0248024c0184017d013f013d) (by decide +kernel) (by decide +kernel))
def z109 : Cubes := (q53xInput.drop 143)
theorem z109Ok : Cover pMiddleThree .post 162 z109 :=
  (q53xDone.slice (offset:=143) (m:=162) (by decide +kernel)).apply (z95Ok.routeTo (v:=(q53xLeft.drop 143)) (code:=0x037703760202020103740373020001ff01fc041001fb01fa01f7040f036b036a040e01f601f501f403680367036601f001ef01ed03960360035f01db01ce01cc01cb01c701bf01a2018f03570356018b01880187018301820174017304080344015701550154015301520151033f014a0149014801430142014104040402040001330132013103fe03fc03fa03f703f603f4011103f3032f03f003ef032d032a03ed01070102010100fe00fc03eb03e903e700eb00ea00e903e503e303e103dd03db03da03d703d603d503d403d100bb031900b800b703cf03cd00aa03cb03c900a303c603c503c203c10099009800930092031203c0030d03b903b803b703b60088008500840083007f03b403b003af03ad00610060030003ac03ab03aa005803a60056004f02ed02eb02ea03a10027002603a0037c039f039e00110007000600050001) (by decide +kernel) (by decide +kernel)) (z95Ok.routeTo (v:=(q53xRight.drop 143)) (code:=0x02d302d20375041702d002cf0416041503720370036f036d01f802c102c002bf02be02bb0369040d02ba02b902b80365040c036202ad02ac02ab027f02640262026101c801c601ae025202510255018e018a018901860185017b017a024b024a0409034204060341024602450244014d014c014b014701460145040504030401013b013a013903ff03fd03fb03f903f803f5011402410240023d023c023b03f1032e0238010a032800ff00fd03ec03ea03e800f200f100f003e603e403e203e003df03de03dc03d903d80233031c0230022f00bc031a03d003ce00ab03cc03ca00a703c803c703c403c3009d009c00950094022d022c03110229022803ba030f030c030e03bc03bb008b03b503b303b203ae00640063022402ff02220221022003a902fb02f8021d021a021903a302e903a20217021602e70211020f000b02e202e102dd) (by decide +kernel) (by decide +kernel))
def z110 : Cubes := (q58xInput.drop 274)
theorem z110Ok : Cover pMiddleThree .post 154 z110 :=
  (q58xDone.slice (offset:=274) (m:=154) (by decide +kernel)).apply (z95Ok.routeTo (v:=(q58xLeft.drop 274)) (code:=0x02030414041301fd041203710411036c01f9036401f301f2036301ee01ec01eb01ea040b035d01e401e301e201e101df01de01dd01dc01da01d801b501b401b001af01a601a5019d019c0192017c0351034e034d034b034a017203490165016401610160015c01560340014f014e033b033a03390338033703360334011f011e011d011c011b011203f2010c01060104010301000324032300f303220321032000d400d300d200c700c600c500c200c1031b038800af00ae031500ac009b009a0097009603bf008c007a0079030700760075030600740071006e006d006a00690068006600650062005f02fc0059037e03a500530052004a004500440040003f003c003b003a0038003700360034003303a402ec00280214039d037903780012001002e3000a00090008020b0004020702060205) (by decide +kernel) (by decide +kernel)) (z95Ok.routeTo (v:=(q58xRight.drop 274)) (code:=0x020402ce02c801fe02c702c602c302c2036e02b702b302b202b401f102a7036102a802a402a301e7035e02980297029b029a028f028a0274026e01c501c401b8035b01b3035a01a90359019703550354035303520350034f034c03950348034701660346015f0345024903430407033e033d033c039403930392039103350390033303320331011502420330023703ee032b0105032703260325038f038e038d038c038b038a031f031e031d00c900c802340389031800b403170316038703860314031303850310030b007e0384030a0309038303080305038203b10381038003040303030203010067022302fe02fd037f03a702f9004e02f7004b02f602f502f402f3004102f202f1003902f0003502ef02ee037d021502e8037a02e6037b039c02e5039b039a02e402dc02e002db000002da) (by decide +kernel) (by decide +kernel))
def z111 : Cubes := z96.append 13 z97
theorem z111Ok : Cover pMiddleThree .post 205 z111 :=
  z96Ok.append z97Ok
def z112 : Cubes := z98.append 192 z99
theorem z112Ok : Cover pMiddleThree .post 384 z112 :=
  z98Ok.append z99Ok
def z113 : Cubes := z100.append 192 z101
theorem z113Ok : Cover pMiddleThree .post 195 z113 :=
  z100Ok.append z101Ok
def z114 : Cubes := z102.append 46 z103
theorem z114Ok : Cover pMiddleThree .post 238 z114 :=
  z102Ok.append z103Ok
def z115 : Cubes := z104.append 55 z105
theorem z115Ok : Cover pMiddleThree .post 57 z115 :=
  z104Ok.append z105Ok
def z116 : Cubes := z106.append 1 z107
theorem z116Ok : Cover pMiddleThree .post 113 z116 :=
  z106Ok.append z107Ok
def z117 : Cubes := z108.append 96 z109
theorem z117Ok : Cover pMiddleThree .post 258 z117 :=
  z108Ok.append z109Ok
def z118 : Cubes := z111.append 205 z112
theorem z118Ok : Cover pMiddleThree .post 589 z118 :=
  z111Ok.append z112Ok
def z119 : Cubes := z113.append 195 z114
theorem z119Ok : Cover pMiddleThree .post 433 z119 :=
  z113Ok.append z114Ok
def z120 : Cubes := z115.append 57 z116
theorem z120Ok : Cover pMiddleThree .post 170 z120 :=
  z115Ok.append z116Ok
def z121 : Cubes := z117.append 258 z110
theorem z121Ok : Cover pMiddleThree .post 412 z121 :=
  z117Ok.append z110Ok
def z122 : Cubes := z118.append 589 z119
theorem z122Ok : Cover pMiddleThree .post 1022 z122 :=
  z118Ok.append z119Ok
def z123 : Cubes := z120.append 170 z121
theorem z123Ok : Cover pMiddleThree .post 582 z123 :=
  z120Ok.append z121Ok
def z124 : Cubes := z122.append 1022 z123
theorem z124Ok : Cover pMiddleThree .post 1604 z124 :=
  z122Ok.append z123Ok
def z125 : Cubes := (q12xInput.drop 3)
theorem z125Ok : Cover pMiddleThree .post 189 z125 :=
  (q12xDone.slice (a:=3) (m:=189) (by decide +kernel)).cover
def z126 : Cubes := q13xInput
theorem z126Ok : Cover pMiddleThree .post 192 z126 :=
  q13xDone.cover
def z127 : Cubes := q14xInput
theorem z127Ok : Cover pMiddleThree .post 192 z127 :=
  q14xDone.cover
def z128 : Cubes := q15xInput
theorem z128Ok : Cover pMiddleThree .post 192 z128 :=
  q15xDone.cover
def z129 : Cubes := q16xInput
theorem z129Ok : Cover pMiddleThree .post 192 z129 :=
  q16xDone.cover
def z130 : Cubes := q17xInput
theorem z130Ok : Cover pMiddleThree .post 192 z130 :=
  q17xDone.cover
def z131 : Cubes := (q18xInput.drop 0)
theorem z131Ok : Cover pMiddleThree .post 77 z131 :=
  (q18xDone.slice (a:=0) (m:=77) (by decide +kernel)).cover
def z132 : Cubes := (q28xInput.drop 55)
theorem z132Ok : Cover pMiddleThree .post 137 z132 :=
  (q28xDone.slice (a:=55) (m:=137) (by decide +kernel)).cover
def z133 : Cubes := (q29xInput.drop 0)
theorem z133Ok : Cover pMiddleThree .post 156 z133 :=
  (q29xDone.slice (a:=0) (m:=156) (by decide +kernel)).cover
def z134 : Cubes := (q40xInput.drop 6)
theorem z134Ok : Cover pMiddleThree .post 2 z134 :=
  (q40xDone.slice (a:=6) (m:=2) (by decide +kernel)).cover
def z135 : Cubes := (q41xInput.drop 1)
theorem z135Ok : Cover pMiddleThree .post 5 z135 :=
  (q41xDone.slice (a:=1) (m:=5) (by decide +kernel)).cover
def z136 : Cubes := (q47xInput.drop 96)
theorem z136Ok : Cover pMiddleThree .post 416 z136 :=
  (q47xDone.slice (offset:=96) (m:=416) (by decide +kernel)).apply (z124Ok.routeTo (v:=(q47xLeft.drop 96)) (code:=0x029a038b038803860298029504e70385028d028b02890287028503820380037e037c037a027f027c027a0278027502730271026f026d026b02680266026402620260025e025c025a0258025603760373037102530251024f036c024a024902470245023e023c023a02350230022d022b02290227022502230220021e021b0218021602130210020d020a02070204020101fe01fa036a036703660364058b04d604d2036101f5036004d101f001ea01e801e601de01dc01da01d701d401d001ce01cc04cb062501cb01c904ca062301c701c504c7062104c501c401c204c4061f01c101c001be01bd04c101ba01b901b8061e01b701b501b401b201b104bf01ae01ad01ab01aa01a801a601a401a2035d035804ba019b019901970190018e01870185061c0182061a01800618017e0616017c017a0614017806120176061101740172017004ae016d016b01690351034e034c05770166015e0157015601530151060b014f0608014c056b0149056501460143056301400604013d0602013a060001330499012f012c012805ff055b05fe0341033f05fb0556012205fa01190117011401120111010f05f905f7010d05f605f4010b0109055305510108054d054b01070105010301020100054a054800ff00fd0547054500fc00fa05f305f100f900f700f500f305f005ee00f200f005ec00ef00ed047a00eb00e900e800e600e500e3033d0543053f00dd047500da00d800d405e805e6053d053a00cc00ca053700c7053500c505e405e200c1053100bf046d00bd00bb00b900b700b503340332046b03310330052b046800a5046505de00a300a1009f05dc009c05da009b052205d705d4009205d1008f051f008c045e0089008600830080051b05cc05cb051805c9007b0079007800750071006e006c05c80454006b05c70453006a00680067006505c504520064006205c305c105c005be0061005f005e005c05bd0451005b0059045000580056044d005300520050004f004d004c05ba05130326044a004500430041003f003e003c003a003900380036003500330031002f05b8032005b5031f043f00290027002500230021001f001d001b0019001604370319043d043c0317031505b105af03130012000e0439000b0438000803100006000205ab0000) (by decide +kernel) (by decide +kernel)) (z124Ok.routeTo (v:=(q47xRight.drop 96)) (code:=0x029b0393039203870299029f02940291028e028c028a0288028604e40381037f037d037b0280027d027b02790276027402720270026e026c02690267026502630261025f025d025b02590257037703740372025402520250036d024b027e024802460277023d023b02360231022e026a022a0228022602240221021f021c0219021702140211020e020b02080205020201ff01fb0375037004e00365062704d704df04de024c036b01f201f101eb01e901e701df01dd01db0234022f01d101cf01cd04dc0626022201ca04db0624021a01c604da06220215021201c3020f0620020c020901bf020601bc01bb0203020004c001fd01b601fc01b301f901b001af01f801ac01f701a901a701a501a3035e0359019e019c019a01980191018f01880186061d0183061b01810619017f0617017d017b061501790613017704af017501730171016f016e016c016a04ac034f034d057801670196018d04ab01540184060c01500609014d056c014a056601470144060601410605013e0603013b049a013401310130012d0129060f055c060d034b034005fc05570161011d011a01180155011301520110060a05f8014e060705f5014b010a056a055201480564054c0145010601040142010105620549013f00fe05610546013c00fb060105f2013900f8013500f4056005ef013200f105ed012e00ee047b012a00ea012700e7012600e4033e05ea054000de00dc00db00d900d505e905e7053e053b00cd00cb053800c8053600c605e505e300c2053200c0046e00be00bc00ba00b800b60335033305e1046a033805e000b300a6046605df00cf00a200a005dd009d052404630523052105d5009305d200900520008d045f008a008700840081051c05260519052505ca007c00ae00ab00760072006f006d05db0455009e05d905c6009a00690098006605d805c40096006305d605c205d305bf009400600091005d05d005bc008e005a05cf008b0057045d0088008500510082004e007f05bb05b9004b0049004600440042004004490448003b04470446003704450034003200300323044305b60440002b003d00280026002400220020001e001c001a00170322031a05b405b2031e031605b305b000140013001805ad000c000a000903110007000300050001) (by decide +kernel) (by decide +kernel))
def z137 : Cubes := (q48xInput.drop 0)
theorem z137Ok : Cover pMiddleThree .post 93 z137 :=
  (q48xDone.slice (offset:=0) (m:=93) (by decide +kernel)).apply (z124Ok.routeTo (v:=(q48xLeft.drop 0)) (code:=0x0433030f030e030b0308030505070505030102ff02fd02fc02fa02f802f702f502f302f102ef02ed02eb02e802e602e3042302de02dc02da02d902d702d502d3041f041d041b041902cc02ca02c802c704130411040b040704050403063603fc03fa063503f903f403f203e802b603e503e303e103df03de03dc03da02b503d803d603d403ce03cc03cb03c603c403bf02ac03bc03bb03b903b803b603b503b203b103ae03ab03a903a703a503a402a402a2039f039c03990394) (by decide +kernel) (by decide +kernel)) (z124Ok.routeTo (v:=(q48xRight.drop 0)) (code:=0x04340432042f030c0309030604310506030a030002fe030702fb02f9030402f602f402f202f002ee02ec02e902e702e4042402ea02dd02db02e502d802d602d40420041e0422041a02cd02cb02c902d204140412040c040f0406040402c203fd03fb02c302bf03f503f303e902b703e603e403e203e003e703dd03db02b803d903d703d503cf03cd02b003c703c503c002ad03c203c103ba03be03b704ea03b302a903af03ac03aa03a803a602a602a502a303a0039d039a0395) (by decide +kernel) (by decide +kernel))
def z138 : Cubes := (q53xInput.drop 305)
theorem z138Ok : Cover pMiddleThree .post 118 z138 :=
  (q53xDone.slice (offset:=305) (m:=118) (by decide +kernel)).apply (z124Ok.routeTo (v:=(q53xLeft.drop 305)) (code:=0x0641063d063c02ce02c602c502c40639063804fe063704fc03fe02be04fa02bd04f6062f02bb062e062d04f4062c062b04f302ba02b904f202b202b1062904ee02af02ae04ed04ec04eb02ab02aa02a802a7039b02a10396029e029d029604e80293029204e602840255024e024d023204dd021d01f601f401f301e101e004d004cf01d301d201a101a0035a01930192018a0189060e01650160015a0159013801370136012b055f0343055a04930558012401210120011f04920491048d047d00ec05eb0474047300d1046f00af00a80464046105ce05cd007d04560055005405b7002e002d0015043b05aa) (by decide +kernel) (by decide +kernel)) (z124Ok.routeTo (v:=(q53xRight.drop 305)) (code:=0x0642063f063e063b050005990596040a04090408063a040204010634063304f804f7063102bc03f103f003ef04f503ee03ed03ec03eb03ea062a04ef03d103d003d303d203c803ca03c903c303bd03b403ad03a303a203a104e903970390038f038e038d038c04e504e3036f036e02380237022c04d804d504d901e401e301d901d801d601d504bb035c035b01950194018c018b061003500164015c015b049d049c049b049803490348034703450344049504940125034201160115010e047f047c033c00d700d600d20470032f00a900a40099032d032a04590070044f044e032104420441031405ae0435) (by decide +kernel) (by decide +kernel))
def z139 : Cubes := (q58xInput.drop 428)
theorem z139Ok : Cover pMiddleThree .post 84 z139 :=
  (q58xDone.slice (offset:=428) (m:=84) (by decide +kernel)).apply (z124Ok.routeTo (v:=(q58xLeft.drop 428)) (code:=0x056f056e056d04a704a604a504a304a204a1049f049e0497049605590123011e011b0554048e010c048a048904880485048404830482047e00f605440542054100e200e100e000df00d0047100ce00c900c400c30530046c052a00b40469052900b100b000ad00ac00a700970095032e051d051a045a007e007a0077007400730516044c004a044b0048004703240444050e050d002c002a031c031800110010000f000d03120004) (by decide +kernel) (by decide +kernel)) (z124Ok.routeTo (v:=(q58xRight.drop 428)) (code:=0x05720571057004aa04a904a805690568056704a404a0034a0346055e055d05fd011c05550490048f0550054f054e048c048b048704860481048004790478033b0477033a0339047600d3053c047205390534053303370336052f052e052d052c0528052700b2046700aa04620460045c051e032c032b045b0329045804570517032803270515051405120511032504360510050f050c043e031d031b050b050a0509043a05ac0508) (by decide +kernel) (by decide +kernel))
def z140 : Cubes := (q59xInput.drop 0)
theorem z140Ok : Cover pMiddleThree .post 91 z140 :=
  (q59xDone.slice (offset:=0) (m:=91) (by decide +kernel)).apply (z124Ok.routeTo (v:=(q59xLeft.drop 0)) (code:=0x030d03030302064305a905a805a705a605a505a4050405a305a202e102e002df050105a002d102d002cf059d059c059b05980597059504ff05920591058f058e058d02c102c004f90632063002b402b3058c02a0029c02970290028f02830628028104e204e102410240023f023304d404d301ef01ee01ed01ec01e2058701c804c904c804c304c205850584019f019d0582057f057e04b704b604b404b304b104b0057b057a04ad05750574057301680162015f0158) (by decide +kernel) (by decide +kernel)) (z124Ok.routeTo (v:=(q59xRight.drop 0)) (code:=0x0430042e042d042c042b042a042904280427042604250503050202e2064005a10421041c04180417059f059e041604150410059a040e040d0594059304fd040003ff04fb059003f703f803f604f004f103b0039e03980391038a03890384038302820379037802440243024202390369036803630362058a058901e5058804ce04cd04cc04c6058604be035f04bd058304bc0581058004b904b8057d057c04b504b2035703560355035403530352057905760163015d) (by decide +kernel) (by decide +kernel))
def z141 : Cubes := z125.append 189 z126
theorem z141Ok : Cover pMiddleThree .post 381 z141 :=
  z125Ok.append z126Ok
def z142 : Cubes := z127.append 192 z128
theorem z142Ok : Cover pMiddleThree .post 384 z142 :=
  z127Ok.append z128Ok
def z143 : Cubes := z129.append 192 z130
theorem z143Ok : Cover pMiddleThree .post 384 z143 :=
  z129Ok.append z130Ok
def z144 : Cubes := z131.append 77 z132
theorem z144Ok : Cover pMiddleThree .post 214 z144 :=
  z131Ok.append z132Ok
def z145 : Cubes := z133.append 156 z134
theorem z145Ok : Cover pMiddleThree .post 158 z145 :=
  z133Ok.append z134Ok
def z146 : Cubes := z135.append 5 z136
theorem z146Ok : Cover pMiddleThree .post 421 z146 :=
  z135Ok.append z136Ok
def z147 : Cubes := z137.append 93 z138
theorem z147Ok : Cover pMiddleThree .post 211 z147 :=
  z137Ok.append z138Ok
def z148 : Cubes := z139.append 84 z140
theorem z148Ok : Cover pMiddleThree .post 175 z148 :=
  z139Ok.append z140Ok
def z149 : Cubes := z141.append 381 z142
theorem z149Ok : Cover pMiddleThree .post 765 z149 :=
  z141Ok.append z142Ok
def z150 : Cubes := z143.append 384 z144
theorem z150Ok : Cover pMiddleThree .post 598 z150 :=
  z143Ok.append z144Ok
def z151 : Cubes := z145.append 158 z146
theorem z151Ok : Cover pMiddleThree .post 579 z151 :=
  z145Ok.append z146Ok
def z152 : Cubes := z147.append 211 z148
theorem z152Ok : Cover pMiddleThree .post 386 z152 :=
  z147Ok.append z148Ok
def z153 : Cubes := z149.append 765 z150
theorem z153Ok : Cover pMiddleThree .post 1363 z153 :=
  z149Ok.append z150Ok
def z154 : Cubes := z151.append 579 z152
theorem z154Ok : Cover pMiddleThree .post 965 z154 :=
  z151Ok.append z152Ok
def z155 : Cubes := z153.append 1363 z154
theorem z155Ok : Cover pMiddleThree .post 2328 z155 :=
  z153Ok.append z154Ok
def z156 : Cubes := (q18xInput.drop 77)
theorem z156Ok : Cover pMiddleThree .post 115 z156 :=
  (q18xDone.slice (a:=77) (m:=115) (by decide +kernel)).cover
def z157 : Cubes := q19xInput
theorem z157Ok : Cover pMiddleThree .post 192 z157 :=
  q19xDone.cover
def z158 : Cubes := q20xInput
theorem z158Ok : Cover pMiddleThree .post 192 z158 :=
  q20xDone.cover
def z159 : Cubes := q21xInput
theorem z159Ok : Cover pMiddleThree .post 192 z159 :=
  q21xDone.cover
def z160 : Cubes := (q22xInput.drop 0)
theorem z160Ok : Cover pMiddleThree .post 50 z160 :=
  (q22xDone.slice (a:=0) (m:=50) (by decide +kernel)).cover
def z161 : Cubes := (q29xInput.drop 156)
theorem z161Ok : Cover pMiddleThree .post 36 z161 :=
  (q29xDone.slice (a:=156) (m:=36) (by decide +kernel)).cover
def z162 : Cubes := q30xInput
theorem z162Ok : Cover pMiddleThree .post 192 z162 :=
  q30xDone.cover
def z163 : Cubes := (q31xInput.drop 0)
theorem z163Ok : Cover pMiddleThree .post 120 z163 :=
  (q31xDone.slice (a:=0) (m:=120) (by decide +kernel)).cover
def z164 : Cubes := (q40xInput.drop 8)
theorem z164Ok : Cover pMiddleThree .post 8 z164 :=
  (q40xDone.slice (a:=8) (m:=8) (by decide +kernel)).cover
def z165 : Cubes := (q41xInput.drop 6)
theorem z165Ok : Cover pMiddleThree .post 1 z165 :=
  (q41xDone.slice (a:=6) (m:=1) (by decide +kernel)).cover
def z166 : Cubes := (q48xInput.drop 93)
theorem z166Ok : Cover pMiddleThree .post 419 z166 :=
  (q48xDone.slice (offset:=93) (m:=419) (by decide +kernel)).apply (z155Ok.routeTo (v:=(q48xLeft.drop 93)) (code:=0x031803150312030f030c030903060303030002fd02fa02f702f402f102ee02eb02e802e502e102de0535052c052a02d602d202cf02ce02cd02cb02ca02c802c702c502c402c202c102bf02be02bc02bb02ba02b802b702b502b402b202b102af02ad02ac02aa02a9078d02a702a502a402a202a1029f029e078c029c078b029a029802970295029402920291028f0789028d028b028a028802870285028402820281027f027e027c027b02790278027602740272052605230520051f08e7026a026802660264026202600783025d025b025902570781078002540252077d0250077a024d024b024702430241023e023c023a05190517083202350233022f022c02270224021e021c08e30219083102130210020d020a074e0206074c020101fe01fa01f701f50515051408df0511050f08db01ea01e801e601e401e001de01dd01db01d701d508da082a01d401d2082908d9082601ce01cc01cb01c908d808d601c801c608d401c501c301c201c0071401be01ba071001b501b301b101ab01a901a801a601a4050c08d20507019f019b0197082108cd081f0193019108cb018f08c9018d018b0189018701850181017c017a017808c5081e017208be016e016d016a0167081a0166016308bb0160015f015c08b8015908b50156015301500818014b014706d101430141013d013b013808b108ae01360130012f012d012b012a012808ac06c6012701250124012208ab080b0121011f011e08aa08a9011c011a08a808a60119011701160114011301110809010e010c0808010b01090104010200fa00f800f700f404f3089d04ef00f200ec00e900e7089600e600e4089500e200df089300dd00db00d800d300d004ec089104ea088e088b00cc00c200c000bd07ff00ba00b700b400b100ac00a500a2088407fe088204e004de06500098009607fb00950093009200910090008e008d008b008a00880087008507f900830081007c007300720070006f087b04d808790877006b062600680066006400630060005e00590057005505f4087304d50052004e004700450042003f003b00380035086f04d007f504cf086e086c003400320030002f002d002c002b002900280027002500240021001f001d001c0018001600140012001004cb000b000904ca05f1000300020000) (by decide +kernel) (by decide +kernel)) (z155Ok.routeTo (v:=(q48xRight.drop 93)) (code:=0x0319031603130310030d030a03070304030102fe02fb02f802f502f202ef02ec02e902e602e202df05380796052b0337033402d00331032e02cc032b02c9032802c6032502c3032002c0031d02bd031a031702b9031402b6031102b3030e02b002ae030b02ab030802a8030502a6030202a302ff02a002fc029d02f9029b02f6029902f3029602f0029302ed02ea028e02e7028c02e4028902e3028602e0028302dd028002dc027d02db027a02da0277027502730527052405210784026d026b02690267026502630261025f025e025c025a02580782025602550253077e0251024f024e024c024802440242023f023d023b051a05180833023602340230022d02280225021f021d08e4021a08e102140211020e020b024602070240020201ff01fb01f801f6051b074808e00769051008dc02320231022e01e5022601df022301dc021b01d608e2082b021801d3083008280827021201cd020f01ca082f08d7020c01c708d5020901c4020501c10715020001bb01b801f901b401b201f401aa01f301a701a5050d08d3050801a0019c0198082208ce08200194019208cc019008ca018e018c018a018801860182017d017b017908c608c001730170016f06ea016b0168081b06e9016408bc016106e6015d08b9015a08b60157015401510819014c01480180017e0142013e013c013908c408bf01710131016c012e012c0169012908bd06c7016501260162012308ba080c015e0120015b08b7080a0158011b08b408a70155011801520115014f01120817014a010d08160146010a01400103013a00f9013700f504f4089e04f000f300ed00ea00e80897068800e5080300e300e0089400de00dc00d900d400d104ed08920673088f088c00cd00c300c100be088700bb00b800b500b200ad00a600a308900659088304e804df067000c400970800066b009400bf064700bc008f00b9008c00b6008900b3008607fa00b0008200ab007400a4007100a1087c04d9087a0878006c006a00690067006506200061005f005a0058005604d7087404d60053004f0048004600430040003c0039003604d20604087200510871086d004d004a00310049002e0044060f002a0041060c0026003e00220020001e00370019001700150013001104cc000c000a000e07f3000400080001) (by decide +kernel) (by decide +kernel))
def z167 : Cubes := (q49xInput.drop 0)
theorem z167Ok : Cover pMiddleThree .post 275 z167 :=
  (q49xDone.slice (offset:=0) (m:=275) (by decide +kernel)).apply (z155Ok.routeTo (v:=(q49xLeft.drop 0)) (code:=0x05ed05ea05e705e405e005df05dd05dc05da05d905d705d605d405d305d105cf05cd05cb07f104c904c805c505c204c305c005be05ba0916091404bf07e804bc07e507e204b904b704b504b305b705b5091205b104b107e004af07de07dc04ad04aa05af090e07da090904a607d807d504a3049f049c05a805a6090707d1090305a0059e0497049507ce07cd04920491048f048c048b04890488048604850483059a05970480047d047b0479047704750473059508fc08fa07c6058f046d046a046704640461045e045b058d0589058708f908f707c2058505840582085a0456045404520451044f044e044c044b0449044804460445044304420440058007bf057d057b043a04380436043404320430042e057608540571042a04260423041f041c0419041607bb056b056a056807b1040f040d040b040904080406040504030402040003fe03fd03fb03f903f803f603f403f303f1056405620560055f03eb03e903e703e503e303e103df03dd03db03d9055b0557084403d003ce03cc03ca03c703c403c103bd03ba03b703b30552054f054e054a054803ae03a303a103a0039e039c039b0399039803960395039303920390038f038d038c038a038803870385038403820380037f037d037b0379037803760374037205420540036c036a03680366036403620360035e035c035a03580356035403520350034e034c034a03480346034403420340033e033c053b083d03350332032f032c0329032603230321031e031b) (by decide +kernel) (by decide +kernel)) (z155Ok.routeTo (v:=(q49xRight.drop 0)) (code:=0x05ee05eb05e805e505e105ec05de05e905db05e605d805e305d505e205d205d005ce05cc05c905c805c705c605c304c405c405bf05bb0917091505b907e904bd07e607e304ba04c204c104b405b805b6091305b204b207e104b007df07dd04ae04ab05b0090f05aa090a04a707d907d604a404a0049d05ae05a7090d07d2090805a9059f04a5049607d707d407cc04a20490048d049e048a049b0487049a0484059b05980481047e047c047a047804760474059608fd08fb07c70590046e046b046804650462045f045c059407c80588085e08f807c50586058e0583085b046f046c0453046904500466044d0463044a04600447045d0444045a0441058108f4057e057c043b04390437043504330431042f057708550572042b042704240420041d041a0417085307b80570056907b2042904280425040a0422040704210404041e040103ff041b03fc03fa041803f703f5041503f205650563056107af03ec03ea03e803e603e403e203e003de03dc03da055c0558084503d103cf03cd03cb03c803c503c203be03bb03b803b4055a0550055507ab0549055403a403a203c9039f039d03c6039a03c3039703c0039403bf039103bc038e03b9038b038903b6038603b50383038103b2037e037c037a03b1037703750373054307a0036d036b03690367036503630361035f035d035b03590357035503530351034f034d034b03490347034503430341033f033d053c083e033603330330032d032a032703240322031f031c) (by decide +kernel) (by decide +kernel))
def z168 : Cubes := (q53xInput.drop 423)
theorem z168Ok : Cover pMiddleThree .post 89 z168 :=
  (q53xDone.slice (offset:=423) (m:=89) (by decide +kernel)).apply (z155Ok.routeTo (v:=(q53xLeft.drop 423)) (code:=0x010f069d069c069b01080107089f0807089b089a089900f108060805068b08040898068906840681067e067d067a0672088d00cf00cb00c800c708010888066e066d066c06680667066506630662065f065e00af088507fd0655087f00a0009f009d009c009a0099064e064a0649064206410640063f063a0639063806370633063206310080007f062906240622061f061c061a07f8061306120610060d060a060306020601002305fe05fc001a086905f7) (by decide +kernel) (by decide +kernel)) (z155Ok.routeTo (v:=(q53xRight.drop 423)) (code:=0x06a306a0069f069e069a069904f604f504f204f1089c0690068e00ee068c068d00eb068a068606820680067f067c067504eb04e90802088a088900ca00c9066f00c600c5066a066906660886066406610660065d05f504e2065708810656088006530652087e087d064f064d064c0646064506440643063c063b063e063d06360635063406300084062a062506230621061e061b0875004c004b0611060e060b0607060604d105ff07f4086b05fb086a05ef) (by decide +kernel) (by decide +kernel))
def z169 : Cubes := (q54xInput.drop 0)
theorem z169Ok : Cover pMiddleThree .post 183 z169 :=
  (q54xDone.slice (offset:=0) (m:=183) (by decide +kernel)).apply (z155Ok.routeTo (v:=(q54xLeft.drop 0)) (code:=0x04c504b604ac04a804a10499049804940493048e086408ff0482047f08610860085f04710470085d085c07c3045904580457045508f2043e042d042c07b907b50414041304110410040e040c03f003ef03d703d503d407a907a303af03ac03ab03a903a703a603a5079d0370036f0799083f033a08ee083c08ed03390795033808ec08eb08ea02d802d702d102900788078608e908e80270026e026c07770771024508e608e5076b076802380237076707660765076407630762075e075d075c07590753074d01fd01fc01f208de08dd01ee01ed01ec01e7073f073e073d073c073b073a0737073607350730072f072707260725071c071b0718071701b9071101af01ae01ad01ac08d008cf070b01a301a2070a07090708070707060705070206fe08c706f906f406f3018408c308c208c1017606e306df08b206da06d6014d06d308b0081404f906ce08af06cd08ad06c806be06bd06b706b606b406b308a308a206ac06ab08a006a206a10110) (by decide +kernel) (by decide +kernel)) (z155Ok.routeTo (v:=(q54xRight.drop 0)) (code:=0x07ed04b807db04a907d3090509040865090207cb07ca059907c908fe059305920591047207c4058c058b058a07c108f608f507c008f307be07bd07bc056f056d07b708f007b408f107b3041207b007ae055907ac07aa0553054d07a407a807a707a503b007a203aa0544079f079c053e053f07980537053d0536053a0539033b05300534053307930792078e078a052505220529052807870785026f077907740249051e051d076d076f076a076c022b022a0229022202210220021702160215075b07560750020302040747051305120742050e074301f001e301e201e101da01d901d801d101d001cf07340733072c072b072a07220721071e071d0713071201b701b601b0070f070e050b08d10825070d019e019d019a0199019601950704070008c806fb06f606f706f205040503050206ed06e506e108b306dc06d8014e06d504fd04fe04fc06d004fb04fa04f806cb06c106c006ba06b906bb011d08a508a406b006af08a106a806a706a4) (by decide +kernel) (by decide +kernel))
def z170 : Cubes := (q59xInput.drop 91)
theorem z170Ok : Cover pMiddleThree .post 198 z170 :=
  (q59xDone.slice (offset:=91) (m:=198) (by decide +kernel)).apply (z155Ok.routeTo (v:=(q59xLeft.drop 91)) (code:=0x07f207f007ef07ee07ec07eb07ea07e707e409110910090c090b086807d007cf0867086609060901090008620857043d0856043c085208510850084f084e084d07b6084c084b084a084903ee03ed084607ad084303d303d20842084108ef03ad03a80840079e0371079a036e083b083a083908380837083602d902d502d402d30271077c077607750770024a076e02390760075807570752075102080749082e0744082d01f101ef01eb01e90738072e072d07240723071901bf01bd01bc0824082301a1070106fd06fa06f50183017f050506ee017701750174081c06e706e206de06db06d701490145013f04ff081306ca080e080d013501340133013206c306c206bc06b506ae06ad06a606a50106010500ff00fe00fc00fb00f60694069200f000ef068500e100da00d700d500d20676067400ce00ae00aa00a800a704e504e404e107fc009e009b0648007e007d007a007900770076007504dc04da006e006d0062005c005b0618061507f600540050003a060904d406080605003304cd001b05fa000f000d00060005) (by decide +kernel) (by decide +kernel)) (z155Ok.routeTo (v:=(q59xRight.drop 91)) (code:=0x05ca05c104c704c605bd05bc04c004be04bb05b405b305ad05ac05ab05a205a105a505a405a3059d059c0863057f08590858043f057a05790578057505740573056e07ba056c0567056608480847055e055d055603d803d60551054c054b054707a605460545054107a1079b079705320531052f052e052d079407910790078f0835077f077b077807730772051c08340761075f075a07550754074f0516074b074a07460745082c07410740073907320731072907280720071f0716071a050a0509070c070306ff06fc06f806f106f00506050106ef06ec06eb081d06e806e406e006dd06d906d406d201440500081506cf0812081106cc081006c9080f06c506c406bf06b806b206b106aa06a906980697069606950101010000fd04f706930691068f06870683067b0679067800d604ee06770671065c065b065a00a904e704e604e3065806540651064b062f062e062d062c062b007b007804dd04db06280627061d0619005d08760617061607f70614003d05f005f3087004d3060004ce05fd05f205f905f8000705f6) (by decide +kernel) (by decide +kernel))
def z171 : Cubes := z156.append 115 z157
theorem z171Ok : Cover pMiddleThree .post 307 z171 :=
  z156Ok.append z157Ok
def z172 : Cubes := z158.append 192 z159
theorem z172Ok : Cover pMiddleThree .post 384 z172 :=
  z158Ok.append z159Ok
def z173 : Cubes := z160.append 50 z161
theorem z173Ok : Cover pMiddleThree .post 86 z173 :=
  z160Ok.append z161Ok
def z174 : Cubes := z162.append 192 z163
theorem z174Ok : Cover pMiddleThree .post 312 z174 :=
  z162Ok.append z163Ok
def z175 : Cubes := z164.append 8 z165
theorem z175Ok : Cover pMiddleThree .post 9 z175 :=
  z164Ok.append z165Ok
def z176 : Cubes := z166.append 419 z167
theorem z176Ok : Cover pMiddleThree .post 694 z176 :=
  z166Ok.append z167Ok
def z177 : Cubes := z168.append 89 z169
theorem z177Ok : Cover pMiddleThree .post 272 z177 :=
  z168Ok.append z169Ok
def z178 : Cubes := z171.append 307 z172
theorem z178Ok : Cover pMiddleThree .post 691 z178 :=
  z171Ok.append z172Ok
def z179 : Cubes := z173.append 86 z174
theorem z179Ok : Cover pMiddleThree .post 398 z179 :=
  z173Ok.append z174Ok
def z180 : Cubes := z175.append 9 z176
theorem z180Ok : Cover pMiddleThree .post 703 z180 :=
  z175Ok.append z176Ok
def z181 : Cubes := z177.append 272 z170
theorem z181Ok : Cover pMiddleThree .post 470 z181 :=
  z177Ok.append z170Ok
def z182 : Cubes := z178.append 691 z179
theorem z182Ok : Cover pMiddleThree .post 1089 z182 :=
  z178Ok.append z179Ok
def z183 : Cubes := z180.append 703 z181
theorem z183Ok : Cover pMiddleThree .post 1173 z183 :=
  z180Ok.append z181Ok
def z184 : Cubes := z182.append 1089 z183
theorem z184Ok : Cover pMiddleThree .post 2262 z184 :=
  z182Ok.append z183Ok
def z185 : Cubes := (q22xInput.drop 50)
theorem z185Ok : Cover pMiddleThree .post 142 z185 :=
  (q22xDone.slice (a:=50) (m:=142) (by decide +kernel)).cover
def z186 : Cubes := (q23xInput.drop 0)
theorem z186Ok : Cover pMiddleThree .post 74 z186 :=
  (q23xDone.slice (a:=0) (m:=74) (by decide +kernel)).cover
def z187 : Cubes := (q31xInput.drop 120)
theorem z187Ok : Cover pMiddleThree .post 72 z187 :=
  (q31xDone.slice (a:=120) (m:=72) (by decide +kernel)).cover
def z188 : Cubes := q32xInput
theorem z188Ok : Cover pMiddleThree .post 192 z188 :=
  q32xDone.cover
def z189 : Cubes := (q33xInput.drop 0)
theorem z189Ok : Cover pMiddleThree .post 174 z189 :=
  (q33xDone.slice (a:=0) (m:=174) (by decide +kernel)).cover
def z190 : Cubes := (q40xInput.drop 16)
theorem z190Ok : Cover pMiddleThree .post 9 z190 :=
  (q40xDone.slice (a:=16) (m:=9) (by decide +kernel)).cover
def z191 : Cubes := (q41xInput.drop 7)
theorem z191Ok : Cover pMiddleThree .post 5 z191 :=
  (q41xDone.slice (a:=7) (m:=5) (by decide +kernel)).cover
def z192 : Cubes := (q44xInput.drop 0)
theorem z192Ok : Cover pMiddleThree .post 4 z192 :=
  (q44xDone.slice (a:=0) (m:=4) (by decide +kernel)).cover
def z193 : Cubes := (q45xInput.drop 0)
theorem z193Ok : Cover pMiddleThree .post 1 z193 :=
  (q45xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z194 : Cubes := (q49xInput.drop 275)
theorem z194Ok : Cover pMiddleThree .post 237 z194 :=
  (q49xDone.slice (offset:=275) (m:=237) (by decide +kernel)).apply (z184Ok.routeTo (v:=(q49xLeft.drop 275)) (code:=0x07ac07ab055b055a0134013201310130012f012e032503240322032107a807a307a1012607a0079e079d079b07920790078e052a011e011c011a01190117031e01150114031b0319087503150785011007830781030f0778030a08640772086304fe04fd077104fc076f086004f704f604f500ff00fe00fd030900fc0308076a04ea04e4085500f204df07610851075d084f04d5075c075a04d2075607550753084d084b0849084804c900e600e500e300e102ff02fd0751074f074b00dc074802f7073c073a00cb073700c700c504ab00c4073404aa00c30733073200c207310730072f083a0839083800be083700bd00bc04a500bb00b900b80836083502f3072d0729072500b500b300b200af00ad049400a9071e049200a7071c071a00a50718048f0715082e00a0082c009e082a009c048b009a0098009700950091008f008d0087008002ee070c00720070070b006f006d0471070a006b04700709046f006800660065046d00640063006200610060005f005e005d005c0449081902e9005500530051004f004c00490046004400430041003f003d003b00390036002c0813002900280027002600250024002200210020001f001d044d044c044a00190017001500130011000f000e000c000600050004000300020000) (by decide +kernel) (by decide +kernel)) (z184Ok.routeTo (v:=(q49xRight.drop 275)) (code:=0x05750574014401430140013e013d0332013c03310326032d0323032c07a907b607a2012707b3079f07b0079c07930791078f0120011f011d011b03200118031f0116031d031c031a08760527078601110784078203100779030b0871077d08700519077c077b0517077a05140513010b010a010903140108031301070312085e04eb04e5085600f304e007620852075e085004d604d4075b04d3075704d10754084e084c084a04ca00e800e7030100e400e2030002fe07520750074c00dd074902f8073d073b00cc073800c804bf084304bd0746084204bc04bb074500d907440743074208410840083f04b7083e00d500d400d300d200d000cf083d072e02f50740073e072600ca00b400c900c600ae049500aa071f049300a8071d071b00a6071907170716082f048c082d009f082b009d0829009b00990488009600920090008e008800810076070d00730089071100860085082407100083047d070f047c0069007f007e047b007d047a007c0479007b007a007900780077081a070e02ed00710054006e0050004d004a00670045045700420040003e003c003a0037002d070104540034045300330452003200310030002f002e001e08110810044b001a001800160014001200100023000d0007000b000a000900080001) (by decide +kernel) (by decide +kernel))
def z195 : Cubes := (q50xInput.drop 0)
theorem z195Ok : Cover pMiddleThree .post 195 z195 :=
  (q50xDone.slice (offset:=0) (m:=195) (by decide +kernel)).apply (z184Ok.routeTo (v:=(q50xLeft.drop 0)) (code:=0x043e043c043a0438042f04270420041b041604140412041003fe03fc03fa03ee03ec02e203de03dc03d403d203d103cf03ce03cc03ca02da08cb03c703c503c303c103bf02d408c903bb02d102cf02cc02c608c508c303b203b0080702c202c002bf02bd02ba02b802b702b503a908c103a7080408c002b002ae02a903a403a1039e0800039a02a202a0029c02980397039507fc07fa039203900294028e028c02890287028502820280027d027b02790277038d038908bf038608bd0272026d026b02680264026208ba037d037a025d0256024f024a02460244037803750371036f036d08b3036c036a023f023d023c023a023602340232022c022a022602220220021e0219021702160214036608b1036408af020e020a020501fc01f60362036008ad035d01e801d7035a03580354035208a901c901c501c2061c01bc01b101a901a301a1019d019b034c019503490177017401730170033f033e033c0338033607cf089d07cd05940593015c015a015601530151014e014d014907bd013907b707b407b1) (by decide +kernel) (by decide +kernel)) (z184Ok.routeTo (v:=(q50xRight.drop 0)) (code:=0x043f043d04400439043b04280421041c04220415041f0411041303fd03fb03ef03ed03df03eb03dd03e603d303e403d003e203cd03cb02e108cc03c803c603c403c203c002d508ca03bc02d202d002cd02c708c808c403ba03b1080802ce02c102cb02be02c902b902c502b603aa08c203a80805080202b102af02aa03a503a2039f0801039b02a302a1029d0299039d039607ff07fb0399039102a602a4028d029f02880286029b02810297027c027a0278038e038a07f5038708be0273026e026c02690265026308bb037e037b025e02570250024b02470245038303760372037c036e08b40379036b025c023e025a023b025502540233024e022b022702490248021f0243021802420215036708b2036508b0020f020b020601fd01f70363036108ae035e01e901f5035f0359035c035308ac062c01c601c301c101bd01b201aa01a401a2019e019c034d0196034a018801860184017103480345033d0342033707d5089e07ce0163015e015d015b015701540152014f0335014a07be013a07b807b507b2) (by decide +kernel) (by decide +kernel))
def z196 : Cubes := (q54xInput.drop 183)
theorem z196Ok : Cover pMiddleThree .post 329 z196 :=
  (q54xDone.slice (offset:=183) (m:=329) (by decide +kernel)).apply (z184Ok.routeTo (v:=(q54xLeft.drop 183)) (code:=0x01ed01ec01ea01e501e301e001de01dd01db01d907e407e208a808a701d601d501d40630062f01ca062e062d01c801c701c4062101c0061901ba01b901b601b5061401b001af01ac01ab01a801a7019f08a408a308a0019a0610060f01940608060606020600019305fb01910190018f018d018b01890187089f07d307d207d10181017f05f5017e05f405f005ee05ec05e805e605e305e005dd05db017c05d9017a017801760172089c089b089a0899016e016d05d2016c05d105d0016805c705c605c405c305bd05bc05bb05ba05b705b605b105b005ab05aa05a605a505a205a105a0059f059c059b0598059701650164016201610159015807c607c5058d058c058a05880587058405830581057e057c0893057a07c0089007bf05770142013f088f05710570056f056d056c056a05690566088c056307ae088907ad0560055f013601330559088705580883088205540881012d012c054f054e0128054b054a05450544053e053d053c053b07980797087c087b0795079405370536087808770532052f0529078b078a07890525052405220520051e051d077f0872077e051a086e086c0777051108690868050e0106050d0104050b05090507050605050503050207740865077304ff0861076e076c076b085c085b0768085a0858085700fb04f004ef00f900f700f604e904e800f404e304e204de04dd0764076308530760075f04d804d70847074e074d00df04c404c300da074704c004be04b404b304b204b104b004af073604ad04ac04a20833072c02f208320831049f00b1049b049a07230722049704960721072000ab0714082608250482008c04800712008a047e008208220476081d007500740472006a046e081b046c046b046a070604680467005b005a005900580703045608140450) (by decide +kernel) (by decide +kernel)) (z184Ok.routeTo (v:=(q54xRight.drop 183)) (code:=0x01ef01ee01eb01e701e601e401e201e101df01dc035b06360356035508a5063308a601cf01ce01d101d001cb01cd01cc06270626061e061d01bf01be061701bb061601b801b701b401b301ae01ad01a5034f034e08a108a2019801990197060c060906050604060105fe05fd05fa019205f9018e018c018a034403430347034605f705f6018207d00180017d05f205ef05eb05ea05e705e405e205df05de05dc05da017b01790175033b033a033905d80897089605d50898016f05d3016905cd05cc05c905c80167016605c205c105c005bf05b905b805b305b205af05ae05a905a805a707c905a405a3059e059d059a0599059605950160015f033403330895058e014b058b05890148058605850582057f0894057b07c1089208910579014601410330032e0572088e013b056e0138056b0568088d056407af088b088a05620561055c0135032703290328088508860557088405530880055105500129054d054c05490548087f05430540053f079a0799087e087d0796053a05390538087a0879053505330318031703160528087401120523010f0521051f07800873051c051b086f030d086d0512086b030c086a0776050f05100105050c050a010305080867050407750866050105000862085f030704f4030503040303030204f3085d07690859076704f200fa04ee04ed04ec00f504e704e604e100f107660765085404dc04db04da04d9044804c708460845084400de00db074a04c204c102f902f6083c0741083b00cd073904ae073502f404a404a3083404a0072b072800b6049e049d049c0724049900b00830049800ac048702f104850484048304810713008b047f0084082302ef081f047504740473006c081c0446044504440818044307080707046902ea046608170704081504410451) (by decide +kernel) (by decide +kernel))
def z197 : Cubes := (q55xInput.drop 0)
theorem z197Ok : Cover pMiddleThree .post 82 z197 :=
  (q55xDone.slice (offset:=0) (m:=82) (by decide +kernel)).apply (z184Ok.routeTo (v:=(q55xLeft.drop 0)) (code:=0x04340430042d042b04290424041d06fe040b06fb06f003f006ea06e706e606e206df06d806d506d206ce080c06c902ca02c806c406c3080a080906bb02ad07fd0699069807f7069102920291028a027f027e068102750271026f026a08b908b808b708b6025b02580251024c066b08b5024102400661066002370235022f022e022d022402230221021a0210064f020c0208020702020201020001fb01fa01f301f201f0) (by decide +kernel) (by decide +kernel)) (z184Ok.routeTo (v:=(q55xRight.drop 0)) (code:=0x04370433042e042c042a0426041e06ff040f040e03f903f103ea03db03da06e506e106d906d606d403be06cc06cb06c606c503b603b508c708c606c006a706a4069a03980697069602960295028f02840283038c08bc027402700677038203810380037f025f0259066d024d0374037307ef0668066607ea02380239023102300656022902280225021c06500212020d064a020906470204020301ff01fe08ab08aa0643) (by decide +kernel) (by decide +kernel))
def z198 : Cubes := (q59xInput.drop 289)
theorem z198Ok : Cover pMiddleThree .post 223 z198 :=
  (q59xDone.slice (offset:=289) (m:=223) (by decide +kernel)).apply (z184Ok.routeTo (v:=(q59xLeft.drop 289)) (code:=0x06b306b206b106b006af080302b406ac02b206aa06a802ab06a606a506a302a806a102a5069f069d069b029a06950694069007f6068f068e0293068b068a028b06870686068306820680067f07f40276067c067a06780266067607f20261026006720670066e025207f107f007ee066707eb06650664065f065e065a065906580655021b0654065307e907e80211064c064b064801f807e707e607e501f10640063f063c063b063901d80635063407e307dc0632063101d301d20625062406230622061b061a061501a00613061207d90611060b060a060305fc018305f807d607d405f105e905e1034007cc07cb016b016a05cb05ca05be05ad05ac015007c807c7058f07c2014c057d01470145057307ba07b90565055d0137032a07a707a607a5012b012a05420541012501240123052c052b0122012105260113010e010d010c030e0102010104f90100076d00f800f000ef00ee00ed00ec00eb00ea00e904c804c600e000d800d700d600d104b500ce00c100c000bf00ba00b7072700a400a300a200a1009400930828048602f00820081e02eb0057005604610052045e004e045b004b00480047045802e802e700380035002b002a044e001b02e5) (by decide +kernel) (by decide +kernel)) (z184Ok.routeTo (v:=(q59xRight.drop 289)) (code:=0x06b506b402bc02bb03ab03a606ae06ad02b306ab06a902ac03a303a0039c06a207fe02a706a0069e069c029e039403930693069207f907f8038f068d068c02900689068806850684038b0388067e0385067d067b0679026703840675067407f306730671066f025303770370066c066a066907ed07ec06630662065d065c065b0657021d03690368065206510213064e064d064901f906460645064401f406420641063e063d063a01da06380357063707e107e007df07de07dd062b062a062906280620061f061801a60351035007db07da060e060d060705ff0185034b07d807d705f305ed05e5034105d705d605d407ca05cf05ce05c505b505b4015505920591059007c407c3058005780576032f07bc07bb05670888055e032b0556055507aa055207a405470546053405310530078d078c052e052d078807870518051605150311077004fb04fa04f8030604f10759075804d004cf04ce04cd04cc04cb02fc02fb04c504ba04b904b804b602fa073f04a904a804a704a604a1072a04910490048e048d048a04890447082704780821047702ec04650464046304620460045f045d045c0705045a045904420816070204550812044f0700001c02e6) (by decide +kernel) (by decide +kernel))
def z199 : Cubes := (q60xInput.drop 0)
theorem z199Ok : Cover pMiddleThree .post 65 z199 :=
  (q60xDone.slice (offset:=0) (m:=65) (by decide +kernel)).apply (z184Ok.routeTo (v:=(q60xLeft.drop 0)) (code:=0x04350431042306fd06fc041706fa06f906f806f706f606f506f406f306f206f1040003ff06ef06ee08d506ed06ec06eb02e406e908d408d308d2080f06e802e308d108d006e406e308cf08ce08cd06de06dc080e06db06da02d906d706d1080d06cf02d606cd02d306c8080b03b706c206c106bf06be02c402c306ba06b9080606b6) (by decide +kernel) (by decide +kernel)) (z184Ok.routeTo (v:=(q60xRight.drop 0)) (code:=0x043604320425041a04190418040d040c040a04090408040704060405040404030402040103f803f703f603f503f403f303f203e903e803e703e503e303e103e003d903d803d703d603d502e002df06e002de06dd02dd02dc02db03c906d306d002d802d703bd03b906ca06c703b803b403b303af03ae03ad03ac06bd06bc06b806b7) (by decide +kernel) (by decide +kernel))
def z200 : Cubes := z185.append 142 z186
theorem z200Ok : Cover pMiddleThree .post 216 z200 :=
  z185Ok.append z186Ok
def z201 : Cubes := z187.append 72 z188
theorem z201Ok : Cover pMiddleThree .post 264 z201 :=
  z187Ok.append z188Ok
def z202 : Cubes := z189.append 174 z190
theorem z202Ok : Cover pMiddleThree .post 183 z202 :=
  z189Ok.append z190Ok
def z203 : Cubes := z191.append 5 z192
theorem z203Ok : Cover pMiddleThree .post 9 z203 :=
  z191Ok.append z192Ok
def z204 : Cubes := z193.append 1 z194
theorem z204Ok : Cover pMiddleThree .post 238 z204 :=
  z193Ok.append z194Ok
def z205 : Cubes := z195.append 195 z196
theorem z205Ok : Cover pMiddleThree .post 524 z205 :=
  z195Ok.append z196Ok
def z206 : Cubes := z197.append 82 z198
theorem z206Ok : Cover pMiddleThree .post 305 z206 :=
  z197Ok.append z198Ok
def z207 : Cubes := z200.append 216 z201
theorem z207Ok : Cover pMiddleThree .post 480 z207 :=
  z200Ok.append z201Ok
def z208 : Cubes := z202.append 183 z203
theorem z208Ok : Cover pMiddleThree .post 192 z208 :=
  z202Ok.append z203Ok
def z209 : Cubes := z204.append 238 z205
theorem z209Ok : Cover pMiddleThree .post 762 z209 :=
  z204Ok.append z205Ok
def z210 : Cubes := z206.append 305 z199
theorem z210Ok : Cover pMiddleThree .post 370 z210 :=
  z206Ok.append z199Ok
def z211 : Cubes := z207.append 480 z208
theorem z211Ok : Cover pMiddleThree .post 672 z211 :=
  z207Ok.append z208Ok
def z212 : Cubes := z209.append 762 z210
theorem z212Ok : Cover pMiddleThree .post 1132 z212 :=
  z209Ok.append z210Ok
def z213 : Cubes := z211.append 672 z212
theorem z213Ok : Cover pMiddleThree .post 1804 z213 :=
  z211Ok.append z212Ok
def z214 : Cubes := (q23xInput.drop 74)
theorem z214Ok : Cover pMiddleThree .post 67 z214 :=
  (q23xDone.slice (a:=74) (m:=67) (by decide +kernel)).cover
def z215 : Cubes := (q33xInput.drop 174)
theorem z215Ok : Cover pMiddleThree .post 18 z215 :=
  (q33xDone.slice (a:=174) (m:=18) (by decide +kernel)).cover
def z216 : Cubes := q34xInput
theorem z216Ok : Cover pMiddleThree .post 192 z216 :=
  q34xDone.cover
def z217 : Cubes := (q35xInput.drop 0)
theorem z217Ok : Cover pMiddleThree .post 122 z217 :=
  (q35xDone.slice (a:=0) (m:=122) (by decide +kernel)).cover
def z218 : Cubes := (q40xInput.drop 25)
theorem z218Ok : Cover pMiddleThree .post 9 z218 :=
  (q40xDone.slice (a:=25) (m:=9) (by decide +kernel)).cover
def z219 : Cubes := (q41xInput.drop 12)
theorem z219Ok : Cover pMiddleThree .post 4 z219 :=
  (q41xDone.slice (a:=12) (m:=4) (by decide +kernel)).cover
def z220 : Cubes := (q44xInput.drop 4)
theorem z220Ok : Cover pMiddleThree .post 6 z220 :=
  (q44xDone.slice (a:=4) (m:=6) (by decide +kernel)).cover
def z221 : Cubes := (q45xInput.drop 1)
theorem z221Ok : Cover pMiddleThree .post 2 z221 :=
  (q45xDone.slice (a:=1) (m:=2) (by decide +kernel)).cover
def z222 : Cubes := (q50xInput.drop 195)
theorem z222Ok : Cover pMiddleThree .post 316 z222 :=
  (q50xDone.slice (offset:=195) (m:=316) (by decide +kernel)).apply (z213Ok.routeTo (v:=(q50xLeft.drop 195)) (code:=0x028c028a028802860284027b027a0268025a025607060447024f029b0249024702220221021e021c02160212020800d502060203020001fb01eb01e601e501e400d301e301e201da01d901d701d101cd01cb01c901c701c501c301c101bf01bd00cc01ba01b801a500c401a400c301a306b500c2040a00c101a200c000bf019f019d018f03ff03fe018d03fc05c300bc018b03fa03f900ba03f800b700b5017f017d017b017705bb00aa00a900a800a600a50172016e016c069605b403dc03da03d805ae03d503d305a800a205a703cd00a103cb0167009d009c01610159015303be067e059c059b067c059a067b0599067a059806790678059706770676009201520150014c014703b8058c06710589058705850582066c066a05800668057303af057200900144008d01420140013c01390570055d055a055805550659055405530658054a054803a5012d012c012b012a01290128029a01260656012003a2039e05450543039d053e053c0539053505250521064c011a0118011601140111051b06420505050403910503050205010640038e04fe04fc04fa010701050381063b04f004ec04df04db06310370036e036c036b00fb04d404b604b404b3062500eb04af04ad04a4034a049f049d03480496061d061b02a00487032a048603280484060f060e047e0309047b030604750304060a0608060602e8007d046005fa05f805f600730070006e006a0297006605f0005b05ef005a00590058005700560055005400530051005002b105ec004e004c004a0048004600440040003e003c003a003800360034002e0029002800270026002400220020001e001c001a0018001600140012000b000a0009000800070006000400020000) (by decide +kernel) (by decide +kernel)) (z213Ok.routeTo (v:=(q50xRight.drop 195)) (code:=0x028d028b028902870285027c02830269026702570709025e025d024e02550248022e022d0441021d02170227020900d602070204020101fc01ec01f701f601f501f401f301f201db01ea01d801d201ce01cc01ca01c801c601c401c201c001be00cd01bb01b901b100ca01b000c901af06bf01ae041300c701ad00c601ac01ab019e0190040000be018e03fd05c400bd018c03fb00bb018a00b900b800b60180017e017c017805bc00b200b1018100ae00ad017a0176016d05bd05ba03dd03db03d903d703d603d403d100a3068903ce016903cc0168009e01660162015a015403c80685068405a603c605a5068305a4068203c505a3068105a205a103c2009a015b01510156014803b9058d0672058a058805860583066d066b0581066905740091066601460145008e01430141013d013a0571065a055b056d056b06610660056a065f0561055f008c013801370136013501340133012701300124012103a3039f055c05440542053f053d053a0536052605220088011b0119011701150112051c064805190518039305170515051406460511050f050d050b011001060382063c063a04ed04e004dc0632010d010c010a010900fc04d504cb04c904c8062a00f304c304ae04a504a104a0049e049a0497061e061c00e80492032f0490048f048d06150614030c030a0308030704760472060b06090607046a02ec046705fb05f905f702c70071006f029d05f4006705f202bf05f1006500640063006200610060005f005e029c005c05ee05ed004f004d004b0049004700450041003f003d003b003900370035002f0030002d002c002b002500230021001f001d001b001900170015001300110010000f000e000d000c000500030001) (by decide +kernel) (by decide +kernel))
def z223 : Cubes := (q55xInput.drop 82)
theorem z223Ok : Cover pMiddleThree .post 299 z223 :=
  (q55xDone.slice (offset:=82) (m:=299) (by decide +kernel)).apply (z213Ok.routeTo (v:=(q55xLeft.drop 82)) (code:=0x0281027f027d0276026a07070446044507030702024306ff06fe023f06fb06fa023b023a0239044206f8023306f6023106f4022f00d706f1022806ef022506ed0223043f06e906e8043c043b06e60438043706e306e2020b020a043506df04340433043106dc042f06da00d401ed042d042c01e7042b06d6042900d201dc042704260425042401d001cf06d006cf06cc06cb0420041f06c806c700d100d000cf00ce0419041801b401b306c400cb06c1041505cd00c806bd041001a701a606bb00c506b8040d06b6040b05cb05ca040904080196019506b206b106ad06ac06ab05c506a806a705c203f6018403f506a406a205c006a003f0069f00b000af03ec069a05b90698069705b603e400a7069506910690068c068b05ad05ac05aa05a9009f0688068703c7059d009b068003c0067d05920590009800960094009303bb03ba058b0670058403b6057a05790576057503ad008f0665056f056e056c03aa0565056303a9065c0557054e054c008b008903a103a00653065206510650064f052e052d052a0529011f064a051a06470644064303920641063e03860084038304f5038004f204ef04ee04eb037c0379037804e404e306350630062f037204d60368062e0366036404cd062b0363036204c6036104c404ba04b80627035803550350062404b10623034503410620061f033c033a033600e90495061a06190616048a061203250323031f0610031a031703160313060d047f030202fe02f802f402f0046d007f060102e502e102d802d302cf045c02ce0457007805fd05fc02c502c305f3045202b502b302af02ad004300420031002a) (by decide +kernel) (by decide +kernel)) (z213Ok.routeTo (v:=(q55xRight.drop 82)) (code:=0x02820280027e0277044c0708024d024c07050704024607010700024206fd06fc023e04440443023806f9023406f7023206f5023006f306f2022906f0022606ee022406ec06eb06ea0215021406e7043a043906e506e4020c043606e106e006de01fa043206dd043006db042e01f006d901e901e806d806d7042a042801e006d406d301d601d501d401d306d206d106ce06cd0422042106ca06c9041e041d041c041b06c601b701b601b506c501b206c306c206c0041406be01aa01a901a806bc040e06ba06b906b7040c01a101a0019c019b019a019906b406b306b006af05c705c606aa06a903f70187018606a606a503f305c106a105bf05be03ee03ed069e069d069b069905b805b703e603e503e1069403de068f068e05af068d05ab068a00a00160015f03c905a003c3059e015703bf059605930099009703bc0095014e014d03b70673066f066e057f057e057b066703ae03ac013b066403ab066306620568065e012f012e065b0551065703a6008a012301220655065405410540053b05340533064e064d00870113064b06490645010e010f0508063f0388038401030104010204f604f3037f0639063804ea04e90637063604d9063406330374036a00f80369062d04d104cf062c00f700f50295062904c704be04bb06280626035703520294029304ac0347034406220621033d033b03380333029200e700e40617061300e10327032603220611031b03190318031500dc02910305030102fa02f602f2047002ed060202e702e402da02d50290045f00db060000da05ff05fe05f502c4028f028e02b602b402b002ae02a802a702a602a1) (by decide +kernel) (by decide +kernel))
def z224 : Cubes := (q60xInput.drop 65)
theorem z224Ok : Cover pMiddleThree .post 287 z224 :=
  (q60xDone.slice (offset:=65) (m:=287) (by decide +kernel)).apply (z213Ok.routeTo (v:=(q60xLeft.drop 65)) (code:=0x0450044f02730272044e044d070b05eb070a05ea05e9026505e805e7026105e6025f025b044a05e505e402530251044805e305e202440240023c023505e105e0022a05df021f0219021805de05dd021105db020e020d020201fd05da01f805d801ef05d705d505d301df06d505d205d105ce0423041a0416041105cc05c905c804050404040306ae04020401018803f406a303f203f103ef03eb069c03e903e803e703e3017105b503e003df0693069205b105b003d003cf016403ca0686059f015c03c1067f05950591014b06750674058e03b303b20578057703b0013e056705640560065d013105560550054d054903a7054603a405320531052c052b05240523039b051e051d0398039603950086011d011c05130510050c05090506038f04ff04fb038d038b038904f703850108010104f1037b037a04e604e504de04dd037604d703750371036d00fe00fd00f904d2036504ce04ca00f404c204bf04bd04b904b5035d035c035a03590354034f00f200f000ee04b200ea04ab04aa04a604a304a2034b03490499049803430340033e0335033400e5049406180491032e048c00e300e20489032c032904830321031e031c0312008300e000de030e030d0482060c047d047a047904740473030002fd02fb02f702f302ef008100800604046f046c046902eb060302ea0463007e046202e302e002de02dd02db02d702d2007c007b007a045e045b045604550079007700760075007402c80072006d006c006b00680453005d045102bb02b902b7005200d802ab02a9003202a402a2) (by decide +kernel) (by decide +kernel)) (z213Ok.routeTo (v:=(q60xRight.drop 65)) (code:=0x027902780275027402710270026f026e026d026c026b0266026402630262044b0260025c025902580449025402520250024b024a02450241023d02360237022c022b04400220021b021a043e043d021305dc0210020f020501fe01ff01f905d901f101ee05d605d401e1029601de01dd05d005cf01bc04170412040f04070406019801970194019301920191018901850183018200b400b30179017503ea00ac00ab0174017303e20170016f016b016a05b305b200a403d201650163015e03c4015d0158015503bd0594014f014a0149058f03b503b4057d057c03b1013f056905660562055e013205590552054f054b03a805470125053805370530052f05280527039c0520051f039a039903970394011e008505160512050e050a05070390050004fd04f9038c038a04f80387010b063d04f4037e037d04e804e704e204e1037704da04d80373036f010000ff00fa04d3036704d004cc00f604c504c104c004bc04b70360035f035e035b03560353035100f100ef00ed00ec04b0034e04a904a804a7034d034c049c049b03460342033f0339033700e60332033104930330048e032d0299048b0488032b048503240320031d03140311008200df00dd0310030f04810480047c030b04780477030302ff02fc02f902f502f102ee029f06050471046e046b0468029804660465046402e902e602e202df046102dc02d902d602d402d1029e02d0045d045a0459045802cd02cc02cb02ca02c902c602c202c102c00069045402be02bd02bc02ba02b802b200d902ac02aa003302a502a3) (by decide +kernel) (by decide +kernel))
def z225 : Cubes := z214.append 67 z215
theorem z225Ok : Cover pMiddleThree .post 85 z225 :=
  z214Ok.append z215Ok
def z226 : Cubes := z216.append 192 z217
theorem z226Ok : Cover pMiddleThree .post 314 z226 :=
  z216Ok.append z217Ok
def z227 : Cubes := z218.append 9 z219
theorem z227Ok : Cover pMiddleThree .post 13 z227 :=
  z218Ok.append z219Ok
def z228 : Cubes := z220.append 6 z221
theorem z228Ok : Cover pMiddleThree .post 8 z228 :=
  z220Ok.append z221Ok
def z229 : Cubes := z222.append 316 z223
theorem z229Ok : Cover pMiddleThree .post 615 z229 :=
  z222Ok.append z223Ok
def z230 : Cubes := z225.append 85 z226
theorem z230Ok : Cover pMiddleThree .post 399 z230 :=
  z225Ok.append z226Ok
def z231 : Cubes := z227.append 13 z228
theorem z231Ok : Cover pMiddleThree .post 21 z231 :=
  z227Ok.append z228Ok
def z232 : Cubes := z229.append 615 z224
theorem z232Ok : Cover pMiddleThree .post 902 z232 :=
  z229Ok.append z224Ok
def z233 : Cubes := z230.append 399 z231
theorem z233Ok : Cover pMiddleThree .post 420 z233 :=
  z230Ok.append z231Ok
def z234 : Cubes := z233.append 420 z232
theorem z234Ok : Cover pMiddleThree .post 1322 z234 :=
  z233Ok.append z232Ok
def z235 : Cubes := (q23xInput.drop 141)
theorem z235Ok : Cover pMiddleThree .post 13 z235 :=
  (q23xDone.slice (a:=141) (m:=13) (by decide +kernel)).cover
def z236 : Cubes := (q35xInput.drop 122)
theorem z236Ok : Cover pMiddleThree .post 70 z236 :=
  (q35xDone.slice (a:=122) (m:=70) (by decide +kernel)).cover
def z237 : Cubes := (q36xInput.drop 0)
theorem z237Ok : Cover pMiddleThree .post 125 z237 :=
  (q36xDone.slice (a:=0) (m:=125) (by decide +kernel)).cover
def z238 : Cubes := (q40xInput.drop 34)
theorem z238Ok : Cover pMiddleThree .post 8 z238 :=
  (q40xDone.slice (a:=34) (m:=8) (by decide +kernel)).cover
def z239 : Cubes := (q41xInput.drop 16)
theorem z239Ok : Cover pMiddleThree .post 5 z239 :=
  (q41xDone.slice (a:=16) (m:=5) (by decide +kernel)).cover
def z240 : Cubes := (q50xInput.drop 511)
theorem z240Ok : Cover pMiddleThree .post 1 z240 :=
  (q50xDone.slice (offset:=511) (m:=1) (by decide +kernel)).apply (z234Ok.routeTo (v:=(q50xLeft.drop 511)) (code:=0x0043) (by decide +kernel) (by decide +kernel)) (z234Ok.routeTo (v:=(q50xRight.drop 511)) (code:=0x0045) (by decide +kernel) (by decide +kernel))
def z241 : Cubes := (q51xInput.drop 0)
theorem z241Ok : Cover pMiddleThree .post 278 z241 :=
  (q51xDone.slice (offset:=0) (m:=278) (by decide +kernel)).apply (z234Ok.routeTo (v:=(q51xLeft.drop 0)) (code:=0x018a01890188018701850183017a01790169016601580528015704070156014e014c052405220520051f01450143013a02d60516013905150514013804050513013702d2012b0510012904010400012703fe012503fd012303fb03fa03f8011b010e0508010d010c03ef03ee03ed010903ec03eb03ea010503e9010100fc050302cb03e703e5050103e203e003de03dc00f000e604f900e504f803d303d204f703d003cf03ce04f600dd03cd00dc04f203ca03c804f003c403c203c003be03bc03ba00d000cd00cb00c800be03ac03aa03a803a703a600bc00ba00b800b600b204e4039a039800af00ad04db038904da038804d90385038404d0037f04ce027a0277009b0099009304c604c5036a04c2025a04bd024d024c024b0086024a008500840083008200810080007d04b6007a035704b404b304b204b0023104ad04ab04a904a60225034604a204a104a002240070006f006d006b049a04990498033e049401960491048e048c048a0488032d02050061019a047d0321047c047a04790478031d005c0318046d046b04680464031303110310030f01f4005a01980457045604550454045303050449005204470445044302fb02fa043c043b01a0005104330431042d04260425042302ec0420041e02ea01db041901da019e00330050041500320411004f002f02e201c101bf01bc019d002e002d002c002a0028002402e00023001e01b2001c01b001ae00190016004d0015000f000b000a00070006000200010000004800470044) (by decide +kernel) (by decide +kernel)) (z234Ok.routeTo (v:=(q51xRight.drop 0)) (code:=0x018e018d018c018b01860184017c017b016a0167015e0409015d0408015c014f014d05250523052104060154015201410140051d013f051c051b013e051a0519013d0518012c0511012a0402050f012803ff0126050e012403fc050d03f9011c0116050b0115011403f603f503f4011303f303f203f1011203f0011100fd050400fb03e803e603e403e303e103df03dd00f102c600eb02c504fc03db03da04fa03d903d803d703d600e803d500e704f303cb03c904f103c503c303c103bf03bd03bb00d100ce00cc00c900c703b603b403b203b103b000c600c500c400b700b304e5039b039900b000ae04e0039104df039004de038d038c04d1038004cf0289003b00a400a2009404ca0375036b04c304c104be00360092003500910090008f008e008d008c008b008a024904bb007b024604ba04b904b804b704af04ae04ac04aa04a7023a023902380237023602350077007f02220221049f049e049d0342049c00670339048f048d048b032f032e0069006800600482032a04810480047f047e0325046f031901ff046c046904650314031b031a047001a3005e0058045e045d045b045a0459030b044a02ff04480446044403030301044e044d01a101a204380437043602f202f1042402ed0421041f02f402f304280427019f00340418041701d804160410004e02e302e601cd01cc01cb00310030040d002b0029002702e101bb001f01ba001d01b80021002001ad00180017001001a7001100090008000300050004004a00490046) (by decide +kernel) (by decide +kernel))
def z242 : Cubes := (q55xInput.drop 381)
theorem z242Ok : Cover pMiddleThree .post 131 z242 :=
  (q55xDone.slice (offset:=381) (m:=131) (by decide +kernel)).apply (z234Ok.routeTo (v:=(q55xLeft.drop 381)) (code:=0x00da04f402b302b200cf004002ae03b903b703b503b303af03ad03ab03a902aa02a900bd02a502a3003f03a103a0039f039e04e704e6039d039c029a029602920291039304e10392028f028d028c04dc038a04d802850282038304d304d203820381009f0037009d04cb037304c7037204bf024f0247023b00780351035004a504a3007102200496033d033c021204900487032c020804850206048304750474031c04730471046e04660462031201f5045f0199030e030d045c0458045103040302044f044b0300044101e502fc043e043d043902f70432042f01e1042b0429042201df01dd02eb01dc041a01d5041301d002e701ce040e01c001bd0025040b01b501b301ab) (by decide +kernel) (by decide +kernel)) (z234Ok.routeTo (v:=(q55xRight.drop 381)) (code:=0x0041019702b502b402b002af00ca04ef02ad03b804ee04ed00bf03ae04ec02ac02ab02a802a702a602a100b500b403a303a204e904e804eb04ea029d029902950293039604e2039400a90290028e04dd038b019b00a1028604d704d504d4028304d602750273009e04cc04c9027004c804c004bc007e04b100790233007404a804a40223006e0497049504930492033b0489020a020904860207048404770476020102000472019504670463046101f60460005901940193030c01920452045001ee01ed01910055044201e60440043f01e4043a043504340430042e042c042a02f001e0041d01de041c041b01d7041401d1041201cf040f01c201be0026040c01b601b401ac) (by decide +kernel) (by decide +kernel))
def z243 : Cubes := (q56xInput.drop 0)
theorem z243Ok : Cover pMiddleThree .post 40 z243 :=
  (q56xDone.slice (offset:=0) (m:=40) (by decide +kernel)).apply (z234Ok.routeTo (v:=(q56xLeft.drop 0)) (code:=0x01770175016e016d0165016302db02da015305270526014a01480146014405120133013102d102d0011f011d050c0509010a01070104010301020506050500f400f300f202c700ed00ec04fd02bd00db) (by decide +kernel) (by decide +kernel)) (z234Ok.routeTo (v:=(q56xRight.drop 0)) (code:=0x017801760170016f02dc01640160015b015501510150014b0149014702d802d501340132012e012d0121011e0117010f010b0108010602cf02ce00ff00fe00f600f502c902c800ef00ee04fe02bf0042) (by decide +kernel) (by decide +kernel))
def z244 : Cubes := (q60xInput.drop 352)
theorem z244Ok : Cover pMiddleThree .post 160 z244 :=
  (q60xDone.slice (offset:=352) (m:=160) (by decide +kernel)).apply (z234Ok.routeTo (v:=(q60xLeft.drop 352)) (code:=0x00b903a503a4029c02980294003e003c04e303970395038e0386028a003a0287003800a600a302840280027e027c037c037b027902760274009a009602720379037703740271026d026a026802670264026302620370036e036d02600087025d04c4025c025902560367036602530252025103630362024e0360035f035c035b03590358035604b50240023f023e0354023c0352023200730072022f022b034f034e0229034b022803480347022603440343006a033f049b021b021a02190217021502130211006300620338020f020d0335033403310330020b02040328032603230322047b031e0202005b046a031701fb01f901f70315030901f201f003080306044c0056005301eb01e901e702fd02f801e202f502ee02e902e801d401d201c902e401c701c501c30022019c001b001a001400130012004b000e000d000c) (by decide +kernel) (by decide +kernel)) (z234Ok.routeTo (v:=(q60xRight.drop 352)) (code:=0x00bb02a0029f029e029b029700b1003d00ac00ab00aa038f0387028b00a80288003900a700a500a00281027f027d037e037d027b0278037a009c0098009704cd037803760095026f026e026b026c0269026602650371036f0261036c0089025f0088025e025b02580369036802570255025403650364025003610248035d035e035a007c024402450243024202410355023d03530234007600750230022c022e022d022a034d034c034a03490227021f0345006c03400341021e021d021c021802160214006600650064033a0210020e0337033603330332020c032b032903270324005f0320031f0203005d01fe01fd01fc01fa01f80316030a01f301f101ef030700570190005401ec01ea01e802fe02f901e302f602ef01d9018f01d601d301ca02e501c801c601c401b901b701b101af01aa01a901a8004c01a601a501a4) (by decide +kernel) (by decide +kernel))
def z245 : Cubes := (q61xInput.drop 0)
theorem z245Ok : Cover pMiddleThree .post 51 z245 :=
  (q61xDone.slice (offset:=0) (m:=51) (by decide +kernel)).apply (z234Ok.routeTo (v:=(q61xLeft.drop 0)) (code:=0x0181017f017d0173017102df02de02dd0161040a02d90529051e02d7051702d402d3040404030120011903f7050a02cd02cc02ca0502050004ff02c404fb03d402c303d102c202c102c002be04f503cc02bc02bb02ba03c703c602b702b602b100c200c002a2) (by decide +kernel) (by decide +kernel)) (z234Ok.routeTo (v:=(q61xRight.drop 0)) (code:=0x01820180017e01740172016c016b01680162015f015a01590142013c013b013601350130012f0122011a011801100100050700fa00f900f800f700ea00e900e300e400e200e100e000df00de00d900d600d500d800d700d400d302b902b800d200c300c102a4) (by decide +kernel) (by decide +kernel))
def z246 : Cubes := z235.append 13 z236
theorem z246Ok : Cover pMiddleThree .post 83 z246 :=
  z235Ok.append z236Ok
def z247 : Cubes := z237.append 125 z238
theorem z247Ok : Cover pMiddleThree .post 133 z247 :=
  z237Ok.append z238Ok
def z248 : Cubes := z239.append 5 z240
theorem z248Ok : Cover pMiddleThree .post 6 z248 :=
  z239Ok.append z240Ok
def z249 : Cubes := z241.append 278 z242
theorem z249Ok : Cover pMiddleThree .post 409 z249 :=
  z241Ok.append z242Ok
def z250 : Cubes := z243.append 40 z244
theorem z250Ok : Cover pMiddleThree .post 200 z250 :=
  z243Ok.append z244Ok
def z251 : Cubes := z246.append 83 z247
theorem z251Ok : Cover pMiddleThree .post 216 z251 :=
  z246Ok.append z247Ok
def z252 : Cubes := z248.append 6 z249
theorem z252Ok : Cover pMiddleThree .post 415 z252 :=
  z248Ok.append z249Ok
def z253 : Cubes := z250.append 200 z245
theorem z253Ok : Cover pMiddleThree .post 251 z253 :=
  z250Ok.append z245Ok
def z254 : Cubes := z251.append 216 z252
theorem z254Ok : Cover pMiddleThree .post 631 z254 :=
  z251Ok.append z252Ok
def z255 : Cubes := z254.append 631 z253
theorem z255Ok : Cover pMiddleThree .post 882 z255 :=
  z254Ok.append z253Ok
def z256 : Cubes := (q23xInput.drop 154)
theorem z256Ok : Cover pMiddleThree .post 1 z256 :=
  (q23xDone.slice (a:=154) (m:=1) (by decide +kernel)).cover
def z257 : Cubes := (q36xInput.drop 125)
theorem z257Ok : Cover pMiddleThree .post 67 z257 :=
  (q36xDone.slice (a:=125) (m:=67) (by decide +kernel)).cover
def z258 : Cubes := (q37xInput.drop 0)
theorem z258Ok : Cover pMiddleThree .post 88 z258 :=
  (q37xDone.slice (a:=0) (m:=88) (by decide +kernel)).cover
def z259 : Cubes := (q40xInput.drop 42)
theorem z259Ok : Cover pMiddleThree .post 14 z259 :=
  (q40xDone.slice (a:=42) (m:=14) (by decide +kernel)).cover
def z260 : Cubes := (q41xInput.drop 21)
theorem z260Ok : Cover pMiddleThree .post 7 z260 :=
  (q41xDone.slice (a:=21) (m:=7) (by decide +kernel)).cover
def z261 : Cubes := (q51xInput.drop 278)
theorem z261Ok : Cover pMiddleThree .post 129 z261 :=
  (q51xDone.slice (offset:=278) (m:=129) (by decide +kernel)).apply (z255Ok.routeTo (v:=(q51xLeft.drop 278)) (code:=0x00ca00c400c300c200c100c001ef00b100a2009f009e009d00960366007e0363035f028b0287005f005d005b035902800357035500590058035203510350027503470345004f004e00db0340026b026a033c0260025c00420041024f03320248032602450323024402430322003701700240031400340310030e03090304015c02fd02fc02fb02f702f2023802ee02eb02e9023702360235002d02e502e402e302da022f02d502d30229002702ce02cc02cb022302c7021e012602c202bc020e002300d802b302010106010502b101f9000a000900080007001c001a001802a702a600ed00ec02a102a0029f0016001500e300e200e100110010000f000d00de00dd) (by decide +kernel) (by decide +kernel)) (z255Ok.routeTo (v:=(q51xRight.drop 278)) (code:=0x00cd00c900c800c700c600c500bc00b800a300a000ac00aa00990368008d03650360028c02880060005e005c035a02810358035600630061027903540353034b0348034600530052018f0270026f026e033d0261025d004c004b02540333024903270330032f032e032d032c004d03210242031d00350033030f030a0305023c0301030002ff02fe02f3023902ef02ec02ea023b02f5023a002f023402e702e602db02d902d602d40230002802d102d002cf02cd02c802240029021a02bd021500240022020602070115011402b2010100f700f600f5001d0006001b001902a902a800f900f802a502a402a30003001700e400e700e6001300120000000e00e000df) (by decide +kernel) (by decide +kernel))
def z262 : Cubes := (q56xInput.drop 40)
theorem z262Ok : Cover pMiddleThree .post 172 z262 :=
  (q56xDone.slice (offset:=40) (m:=172) (by decide +kernel)).apply (z255Ok.routeTo (v:=(q56xLeft.drop 40)) (code:=0x00ba01f100b600b3037001ed00ab036e00a701ea029a01e701e6008901e301e1029201df0080007f007b01db01d801d4028f007603610074007201d201ce01c901c7006a006901bf01bb01ba0064006201b201af01ae005a01a901a601a3034e01a2034c019d00560054034a0349019b019803430197019200510050018e0262018701860184033b03390180017f004900470043033503340252017c0331024d032b0329017501730324003d003b0320031e031c031903180315016f03130311016c030b0306023e023d03020168016500320030015e015b02f8015a01580157015602f0015501530152002e014a02e0014702de0145014402d80140013e013d013a013501330228012d02c5012c02c30127021d012202c0012002be011c02b9011a02b70116011202b402090208010d010b020302020107020002af01fd01fc00fe01fa00fa01f800f300f201f500ef01f400e900e80004) (by decide +kernel) (by decide +kernel)) (z255Ok.routeTo (v:=(q56xRight.drop 40)) (code:=0x00bb01f200b700b4037100b000ad029d00a801eb036a01e901e8008c01e401e2029301e001de01dd007c01dc01da01d701d5007703620075007300d701d001cd01cb006b01c401c201be01bd006501b601b401b101b001ab00dc01a701a5034f01a4034d019f0057005500d600d5019c019a034401990342019101900341033f0188033e01850183033a03380337004a0048004400d4033600d3017e017a00d2003f032a032801740325017201710036031f00da031b031a03170316016e0312030d030c03080307016a030301690167015f003100d1015d02fa02f9015902f602f402f102ed015402e8014b002c02e202e102df014602dd014102d7013f02d2013b0136013402ca012e02c6022202c40128000c012302c1012102bf011e02ba011b02b80117011302b5020a0111010e010c020502040108010302b001ff01fe01fb02aa00fb000b01f700f401f600f100eb00ea02a20005) (by decide +kernel) (by decide +kernel))
def z263 : Cubes := (q61xInput.drop 51)
theorem z263Ok : Cover pMiddleThree .post 140 z263 :=
  (q61xDone.slice (offset:=51) (m:=140) (by decide +kernel)).apply (z255Ok.routeTo (v:=(q61xLeft.drop 51)) (code:=0x00ce00cb00be01f301f001ee036f01ec029e036d029c029b036c036b02990369029802970367009400920090008e02960295029400870085008300810290036401d901d601d3028d007001d101cf01cc01c8035e01c50289035c01c3035b01c102860285028401b7028201b3027e01ac027c027a01a801a0019e02760273019501930271026c018c02680266018a02640263025b025a018102580256004502530251024e017b0178024c02470246017600390038023f016b016301610160014f014d014c002a01480143023102dc013c022b022a01390137013202250130012f012b021f0129021b02190124011f02160213011d0211020f0118002502b60020020b001e010f0109010200ff02ac02ab00fc00ee00020014) (by decide +kernel) (by decide +kernel)) (z255Ok.routeTo (v:=(q61xRight.drop 51)) (code:=0x00cf00cc00bf00bd00b900b500b200af00ae00a900a600a500a400a1009c009b009a00980097009500930091008f01e5008b008a00880086008400820291007d007a00790078028e0071006f006e006d01ca006c01c6028a035d00670068006601c001bc01b801b9028301b5027f01ad027d027b01aa01a1027802770274019601940272026d018d02690267018b01890265025f025e0182025902570046025500400250017d0179003e024b024a0177003c003a0241016d01660164016201510150014e002b0149023302320142022e022d022c00d001380227022602c9013102210220012a021c012500d902180217021402bb0212021001190026020d0021020c001f0110010a0104010002ae02ad00fd00f000e50001) (by decide +kernel) (by decide +kernel))
def z264 : Cubes := z256.append 1 z257
theorem z264Ok : Cover pMiddleThree .post 68 z264 :=
  z256Ok.append z257Ok
def z265 : Cubes := z258.append 88 z259
theorem z265Ok : Cover pMiddleThree .post 102 z265 :=
  z258Ok.append z259Ok
def z266 : Cubes := z260.append 7 z261
theorem z266Ok : Cover pMiddleThree .post 136 z266 :=
  z260Ok.append z261Ok
def z267 : Cubes := z262.append 172 z263
theorem z267Ok : Cover pMiddleThree .post 312 z267 :=
  z262Ok.append z263Ok
def z268 : Cubes := z264.append 68 z265
theorem z268Ok : Cover pMiddleThree .post 170 z268 :=
  z264Ok.append z265Ok
def z269 : Cubes := z266.append 136 z267
theorem z269Ok : Cover pMiddleThree .post 448 z269 :=
  z266Ok.append z267Ok
def z270 : Cubes := z268.append 170 z269
theorem z270Ok : Cover pMiddleThree .post 618 z270 :=
  z268Ok.append z269Ok
def z271 : Cubes := (q37xInput.drop 88)
theorem z271Ok : Cover pMiddleThree .post 104 z271 :=
  (q37xDone.slice (a:=88) (m:=104) (by decide +kernel)).cover
def z272 : Cubes := (q38xInput.drop 0)
theorem z272Ok : Cover pMiddleThree .post 1 z272 :=
  (q38xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z273 : Cubes := (q40xInput.drop 56)
theorem z273Ok : Cover pMiddleThree .post 12 z273 :=
  (q40xDone.slice (a:=56) (m:=12) (by decide +kernel)).cover
def z274 : Cubes := (q41xInput.drop 28)
theorem z274Ok : Cover pMiddleThree .post 4 z274 :=
  (q41xDone.slice (a:=28) (m:=4) (by decide +kernel)).cover
def z275 : Cubes := (q51xInput.drop 407)
theorem z275Ok : Cover pMiddleThree .post 80 z275 :=
  (q51xDone.slice (offset:=407) (m:=80) (by decide +kernel)).apply (z270Ok.routeTo (v:=(q51xLeft.drop 407)) (code:=0x008200810080007d0070006a0060005a0057026401da01d90263004a025e012801d401d3025b003f025a02580250024d024c024b023f023e01bc01bb023b01b2023001a4022b022a022901a2022801a101a0010f010e00160225021f0199021c0198019702190218018d0213018b0189000b0184020f017a00f300af016801fb015501f501f000d001ea01e90008014200c10005000401de00b9000200ac00b3) (by decide +kernel) (by decide +kernel)) (z270Ok.routeTo (v:=(q51xRight.drop 407)) (code:=0x008700860085007f007400730061005b005e026601dd01dc0265004c025f004701d701d60260004f01d50259025102540253025201c3024601c201c1023d01b701b601ae01ac022e022d01ab022c01aa01a9002500240017022702200221019e019d019c0192021a02150214018f0216001801860185018000f80009017400d8015d01f601f101ec00d101eb01e8014b013b00bb00ba01df00bc0003000100b4) (by decide +kernel) (by decide +kernel))
def z276 : Cubes := (q56xInput.drop 212)
theorem z276Ok : Cover pMiddleThree .post 120 z276 :=
  (q56xDone.slice (offset:=212) (m:=120) (by decide +kernel)).apply (z270Ok.routeTo (v:=(q56xLeft.drop 212)) (code:=0x009a00980096009400920090008e008c008a0083007a00790071006d00660062005c0055004802610129025c0040003d012501240255024e00350033003200300122024801c401c0024402420240002d002b0029023902370235011902330231002700260020011301a801a701a60110001d001b010c010b022402220109019a021d01050193019101900103018e018c01010210000c00fb00fa01830181020e017c017b020c017500f00171016c00ea020900e6016700e30166020400e000df020100dd00db00da01fc00d701f800d6015400d401f201ee00d200ce00cc01e200ca00c200bf00bd00b700b500b100aa) (by decide +kernel) (by decide +kernel)) (z270Ok.routeTo (v:=(q56xRight.drop 212)) (code:=0x009b00990097009500930091008f008d008b0084007b01310072006f00680063005d0056004b02620045025d0041003e003b02570256024f0036012300340031024a0249024700a900b002430241002e002c002a023a02380236023401180232011701160021011400a700a601120111001e001c00a5010d0226022300a40107021e010600a300a20104021700a1010202120211000d000a00a000f9018200f5017d00f4020d020b00f100ef016d00eb020a020800e5020600e20205020301610202020001ff01fe01fd01fa01f901f700d501f401f301ef01ed01e600cd01e301e101e000c000be00b800b600b200ab) (by decide +kernel) (by decide +kernel))
def z277 : Cubes := (q61xInput.drop 191)
theorem z277Ok : Cover pMiddleThree .post 109 z277 :=
  (q61xDone.slice (offset:=191) (m:=109) (by decide +kernel)).apply (z270Ok.routeTo (v:=(q61xLeft.drop 191)) (code:=0x008802690268007700750130012f012e012d012c0064026701db012b00530051012a004d01d8004401270126003a01d1003801d001ce01cc01ca01c901c701c5012101bf01bd023c01ba01b8011c011b01b501b3002201b1022f01b001ad01a30019010a001300120108019501940010000e00ff00fe00fc0187017e00f6017801760173017200ee016e00ec00e9016900e700e40164016200e100de015e00dc00d9015a015801560152015000d3014e014c0149014700cf0145014301e50140013e01e4013c00c8013a013800c500c301360000000601340132) (by decide +kernel) (by decide +kernel)) (z270Ok.routeTo (v:=(q61xRight.drop 191)) (code:=0x0089007e007c00780076006e006c006b006900670065005f00590058005400520050004e0049004600430042003c01d20039003701cf01cd01cb002f01c801c60245012001be0028011f01b9011d011e011a01b40023001f00a8011501af01a5001a019f00150014019b0196021b0011000f018a010000fd0188017f00f701790177009f00f20170016f00ed016b016a00e802070165016300ae0160015f009e015c015b0159015701530151009d014f014d014a014801e70146014400cb0141013f00ad013d00c900c7013900c600c40137009c000701350133) (by decide +kernel) (by decide +kernel))
def z278 : Cubes := z271.append 104 z272
theorem z278Ok : Cover pMiddleThree .post 105 z278 :=
  z271Ok.append z272Ok
def z279 : Cubes := z273.append 12 z274
theorem z279Ok : Cover pMiddleThree .post 16 z279 :=
  z273Ok.append z274Ok
def z280 : Cubes := z275.append 80 z276
theorem z280Ok : Cover pMiddleThree .post 200 z280 :=
  z275Ok.append z276Ok
def z281 : Cubes := z278.append 105 z279
theorem z281Ok : Cover pMiddleThree .post 121 z281 :=
  z278Ok.append z279Ok
def z282 : Cubes := z280.append 200 z277
theorem z282Ok : Cover pMiddleThree .post 309 z282 :=
  z280Ok.append z277Ok
def z283 : Cubes := z281.append 121 z282
theorem z283Ok : Cover pMiddleThree .post 430 z283 :=
  z281Ok.append z282Ok
def z284 : Cubes := (q38xInput.drop 1)
theorem z284Ok : Cover pMiddleThree .post 140 z284 :=
  (q38xDone.slice (a:=1) (m:=140) (by decide +kernel)).cover
def z285 : Cubes := (q40xInput.drop 68)
theorem z285Ok : Cover pMiddleThree .post 12 z285 :=
  (q40xDone.slice (a:=68) (m:=12) (by decide +kernel)).cover
def z286 : Cubes := (q41xInput.drop 32)
theorem z286Ok : Cover pMiddleThree .post 3 z286 :=
  (q41xDone.slice (a:=32) (m:=3) (by decide +kernel)).cover
def z287 : Cubes := (q51xInput.drop 487)
theorem z287Ok : Cover pMiddleThree .post 25 z287 :=
  (q51xDone.slice (offset:=487) (m:=25) (by decide +kernel)).apply (z283Ok.routeTo (v:=(q51xLeft.drop 487)) (code:=0x00f60001016e00e7016100e00077008900db00da00d90157008600d5015000d3014b014500cf006900000141007d0076007a) (by decide +kernel) (by decide +kernel)) (z283Ok.routeTo (v:=(q51xRight.drop 487)) (code:=0x017d0002017000ed016400e3015e00de00dd00dc00df008700d700d6015300d4014d014800d001440143014200cd007b00cb) (by decide +kernel) (by decide +kernel))
def z288 : Cubes := (q52xInput.drop 0)
theorem z288Ok : Cover pMiddleThree .post 44 z288 :=
  (q52xDone.slice (offset:=0) (m:=44) (by decide +kernel)).apply (z283Ok.routeTo (v:=(q52xLeft.drop 0)) (code:=0x005b005200510050004f00480047003901ab013201a401a3002b01a1012f00ba012b012901250192011b018b011a0119011800090113018401120111010b0109017e010801070005017a0179009b007801750094009300f7) (by decide +kernel) (by decide +kernel)) (z283Ok.routeTo (v:=(q52xRight.drop 0)) (code:=0x005c005a0059005800570049004b003d01ac013401aa01a9003e01a20130019b012d019c01260196011f018e011e0122012100150116018801150114010c010d017f0183010e009d017b017c009c000300fa0096009500ff) (by decide +kernel) (by decide +kernel))
def z289 : Cubes := (q56xInput.drop 332)
theorem z289Ok : Cover pMiddleThree .post 78 z289 :=
  (q56xDone.slice (offset:=332) (m:=78) (by decide +kernel)).apply (z283Ok.routeTo (v:=(q56xLeft.drop 332)) (code:=0x0140013f013e013d013c013b013a01390138003b0037003501a700c301a5002c013100bf019e019d0199012a00b40020001e001c00190018001601270194019300b001910190018f018c00ad000d000c000a0117018a01890187018501820180010a01060105010201770173017100f500f400ee0169016600e800e60162015f015c015a00d8015801550154015100d2014e00d100ce00cc00ca00c9) (by decide +kernel) (by decide +kernel)) (z283Ok.routeTo (v:=(q56xRight.drop 332)) (code:=0x0068006700660065006400630062005d004c003c0038003601a8003001a6002d002a01a0019f00bc00b9019800b600b5001f001d001b001a001700b3001200b200b100af00110120018d00ae000f000e000b0008007200aa0071018600700181006f006e006d006c0178017401720090006b016d016a01670165008a01630160015d015b008801590156008301520081014f014c0080007c00790075) (by decide +kernel) (by decide +kernel))
def z290 : Cubes := (q61xInput.drop 300)
theorem z290Ok : Cover pMiddleThree .post 68 z290 :=
  (q61xDone.slice (offset:=300) (m:=68) (by decide +kernel)).apply (z283Ok.routeTo (v:=(q61xLeft.drop 300)) (code:=0x0060005e00550053004d01ad013700c800c700c60041003f00c5013500c400310133002e00c2002600c100c000bd00bb012e019a012c00b70197012801950123011d011c00ab00a8010f000600a500a400a200a0009e010301000099009700fe00fd00fb00f80091008e00f200f100ef008c016b00eb016800e900e400e10084008201490146007e) (by decide +kernel) (by decide +kernel)) (z283Ok.routeTo (v:=(q61xRight.drop 300)) (code:=0x0061005f00560054004e004a004600450044004300420040003a0136003400320033002f002900280027002500be002400230022002100b800140013007401240073001000ac00a90110000700a700a600a300a1009f01040101009a00980176000400fc00f90092008f00f3016f00f0008d016c00ec008b00ea00e500e20085006a014a0147007f) (by decide +kernel) (by decide +kernel))
def z291 : Cubes := z284.append 140 z285
theorem z291Ok : Cover pMiddleThree .post 152 z291 :=
  z284Ok.append z285Ok
def z292 : Cubes := z286.append 3 z287
theorem z292Ok : Cover pMiddleThree .post 28 z292 :=
  z286Ok.append z287Ok
def z293 : Cubes := z288.append 44 z289
theorem z293Ok : Cover pMiddleThree .post 122 z293 :=
  z288Ok.append z289Ok
def z294 : Cubes := z291.append 152 z292
theorem z294Ok : Cover pMiddleThree .post 180 z294 :=
  z291Ok.append z292Ok
def z295 : Cubes := z293.append 122 z290
theorem z295Ok : Cover pMiddleThree .post 190 z295 :=
  z293Ok.append z290Ok
def z296 : Cubes := z294.append 180 z295
theorem z296Ok : Cover pMiddleThree .post 370 z296 :=
  z294Ok.append z295Ok
def z297 : Cubes := (q38xInput.drop 141)
theorem z297Ok : Cover pMiddleThree .post 51 z297 :=
  (q38xDone.slice (a:=141) (m:=51) (by decide +kernel)).cover
def z298 : Cubes := (q39xInput.drop 0)
theorem z298Ok : Cover pMiddleThree .post 62 z298 :=
  (q39xDone.slice (a:=0) (m:=62) (by decide +kernel)).cover
def z299 : Cubes := (q40xInput.drop 80)
theorem z299Ok : Cover pMiddleThree .post 3 z299 :=
  (q40xDone.slice (a:=80) (m:=3) (by decide +kernel)).cover
def z300 : Cubes := (q41xInput.drop 35)
theorem z300Ok : Cover pMiddleThree .post 3 z300 :=
  (q41xDone.slice (a:=35) (m:=3) (by decide +kernel)).cover
def z301 : Cubes := (q52xInput.drop 44)
theorem z301Ok : Cover pMiddleThree .post 43 z301 :=
  (q52xDone.slice (offset:=44) (m:=43) (by decide +kernel)).apply (z296Ok.routeTo (v:=(q52xLeft.drop 44)) (code:=0x003c002800270024001d001c0013016b0120011f00d6015d0158011801170153010e0109014f01050101010001450141013f00f700b400b200f200f1013300ee00ec00aa00e9013100e700a500e4012f00a2012e0099) (by decide +kernel) (by decide +kernel)) (z296Ok.routeTo (v:=(q52xRight.drop 44)) (code:=0x003e00290031002f002b002a0016016c012301640122015f015a011b011a01550110010a015201110103010201460142014000f900bd00f500f300f4013400ef00ed00ae00ea013200e800a600e5013000a3009e009c) (by decide +kernel) (by decide +kernel))
def z302 : Cubes := (q56xInput.drop 410)
theorem z302Ok : Cover pMiddleThree .post 61 z302 :=
  (q56xDone.slice (offset:=410) (m:=61) (by decide +kernel)).apply (z296Ok.routeTo (v:=(q56xLeft.drop 410)) (code:=0x008a012d007f012c0074012b0069012a005e012900530128004801270126002d00200125001700d800d70162012100d40008000700040003011d015c011c0159015700cf0154010f010b01500104014d00ff00fe014a014800be00bc014300f800f6013c013a00b10137013500f000eb00e600e300e200e100e0) (by decide +kernel) (by decide +kernel)) (z296Ok.routeTo (v:=(q56xRight.drop 410)) (code:=0x008b0081008000760075006b006a0060005f00550054004a0049003f0032002e002200190018000c0165000a016100d5000900d3000600050000015e00d20097009600d0009500940093009100c6014e0090008f014b01490147008e0144013e00b3013d013b01390138013600b000a900a400a1009d009b0098) (by decide +kernel) (by decide +kernel))
def z303 : Cubes := (q61xInput.drop 368)
theorem z303Ok : Cover pMiddleThree .post 81 z303 :=
  (q61xDone.slice (offset:=368) (m:=81) (by decide +kernel)).apply (z296Ok.routeTo (v:=(q61xLeft.drop 368)) (code:=0x0088008600840082007d007b0079007700720070006e006c0067006500630061005c005a005800560051004f004d004b004600440042004001710170003900370035003300df016f016e00de00dd00dc00db016d001a00da00d9016a016901680167016601240163011e0001015b015600ce0114011200cc010c015100ca010800c7010600c400c2014c00fd00bf00fb00fa00b900b700b500af00ad00ab00a7009f) (by decide +kernel) (by decide +kernel)) (z296Ok.routeTo (v:=(q61xRight.drop 368)) (code:=0x0089008700850083007e007c007a007800730071006f006d0068006600640062005d005b0059005700520050004e004c0047004500430041003d003b003a0038003600340030002c0026002500230021001f001e001b00150014001200110010000f000e000d000b0160000200d1011901160115011300cd010d009200cb00c900c8010700c500c3009a00c100c000fc00bb00ba00b800b6008d008c00ac00a800a0) (by decide +kernel) (by decide +kernel))
def z304 : Cubes := z297.append 51 z298
theorem z304Ok : Cover pMiddleThree .post 113 z304 :=
  z297Ok.append z298Ok
def z305 : Cubes := z299.append 3 z300
theorem z305Ok : Cover pMiddleThree .post 6 z305 :=
  z299Ok.append z300Ok
def z306 : Cubes := z301.append 43 z302
theorem z306Ok : Cover pMiddleThree .post 104 z306 :=
  z301Ok.append z302Ok
def z307 : Cubes := z304.append 113 z305
theorem z307Ok : Cover pMiddleThree .post 119 z307 :=
  z304Ok.append z305Ok
def z308 : Cubes := z306.append 104 z303
theorem z308Ok : Cover pMiddleThree .post 185 z308 :=
  z306Ok.append z303Ok
def z309 : Cubes := z307.append 119 z308
theorem z309Ok : Cover pMiddleThree .post 304 z309 :=
  z307Ok.append z308Ok
def z310 : Cubes := (q39xInput.drop 62)
theorem z310Ok : Cover pMiddleThree .post 41 z310 :=
  (q39xDone.slice (a:=62) (m:=41) (by decide +kernel)).cover
def z311 : Cubes := (q40xInput.drop 83)
theorem z311Ok : Cover pMiddleThree .post 2 z311 :=
  (q40xDone.slice (a:=83) (m:=2) (by decide +kernel)).cover
def z312 : Cubes := (q41xInput.drop 38)
theorem z312Ok : Cover pMiddleThree .post 3 z312 :=
  (q41xDone.slice (a:=38) (m:=3) (by decide +kernel)).cover
def z313 : Cubes := (q52xInput.drop 87)
theorem z313Ok : Cover pMiddleThree .post 31 z313 :=
  (q52xDone.slice (offset:=87) (m:=31) (by decide +kernel)).apply (z309Ok.routeTo (v:=(q52xLeft.drop 87)) (code:=0x01120009010b00ce01060004010400fc00c800fb00be00f800bb00b900ee00eb00ea00b300e700e500af008800ac00a9008500e200e10081007d007a0075) (by decide +kernel) (by decide +kernel)) (z309Ok.routeTo (v:=(q52xRight.drop 87)) (code:=0x0113000c010d00cf010c000500cc00fd00ca00fe00bf00f900bc00ba00f500b600b500b700e8008a00b000b200ad00aa00ab00e300830082007f007b00df) (by decide +kernel) (by decide +kernel))
def z314 : Cubes := (q56xInput.drop 471)
theorem z314Ok : Cover pMiddleThree .post 41 z314 :=
  (q56xDone.slice (offset:=471) (m:=41) (by decide +kernel)).apply (z309Ok.routeTo (v:=(q56xLeft.drop 471)) (code:=0x001401100011000f00d0009e010901070007009c00cd009b009a010100ff00cb00c900c200c100c000bd00f6009100f3009000f000ef00b800ec00b4008b008900ae00a800a700e000a600a500a400a300a2) (by decide +kernel) (by decide +kernel)) (z309Ok.routeTo (v:=(q56xRight.drop 471)) (code:=0x0015011100120010010e0008010a0108009d0006010500030103010201000002000100fa00000096009500f7009200f400f200f1008f008e00ed00e900e600e40087008400800071007c0079007800770074) (by decide +kernel) (by decide +kernel))
def z315 : Cubes := (q57xInput.drop 0)
theorem z315Ok : Cover pMiddleThree .post 51 z315 :=
  (q57xDone.slice (offset:=0) (m:=51) (by decide +kernel)).apply (z309Ok.routeTo (v:=(q57xLeft.drop 0)) (code:=0x006d006a012e0067012d006500dd0061005e012a005b0129005900db005500520126004f0125004d00d900490046012200430121004100d7003d003a011e0037011d003500d50031002b0119002900d300260024002300200116001d001b00d1001800a10016) (by decide +kernel) (by decide +kernel)) (z309Ok.routeTo (v:=(q57xRight.drop 0)) (code:=0x006f006b012f006900680066012c0063005f012b005d005c005a012800570053012700510050004e0124004b004701230045004400420120003f003b011f003900380036011c0033002d002c002a011800280027002500210117001e001c0114001a00190017) (by decide +kernel) (by decide +kernel))
def z316 : Cubes := (q61xInput.drop 449)
theorem z316Ok : Cover pMiddleThree .post 29 z316 :=
  (q61xDone.slice (offset:=449) (m:=29) (by decide +kernel)).apply (z309Ok.routeTo (v:=(q61xLeft.drop 449)) (code:=0x006e00de006200dc005600da004a00d8003e00d6003200d4011b011a00d20115010f000d00a0009f009800c700c500c30093008c00b10086007e) (by decide +kernel) (by decide +kernel)) (z309Ok.routeTo (v:=(q61xRight.drop 449)) (code:=0x0070006c0064006000580054004c00480040003c00340030002f002e0022001f0013000e000b000a0099009700c600c40094008d007300720076) (by decide +kernel) (by decide +kernel))
def z317 : Cubes := z310.append 41 z311
theorem z317Ok : Cover pMiddleThree .post 43 z317 :=
  z310Ok.append z311Ok
def z318 : Cubes := z312.append 3 z313
theorem z318Ok : Cover pMiddleThree .post 34 z318 :=
  z312Ok.append z313Ok
def z319 : Cubes := z314.append 41 z315
theorem z319Ok : Cover pMiddleThree .post 92 z319 :=
  z314Ok.append z315Ok
def z320 : Cubes := z317.append 43 z318
theorem z320Ok : Cover pMiddleThree .post 77 z320 :=
  z317Ok.append z318Ok
def z321 : Cubes := z319.append 92 z316
theorem z321Ok : Cover pMiddleThree .post 121 z321 :=
  z319Ok.append z316Ok
def z322 : Cubes := z320.append 77 z321
theorem z322Ok : Cover pMiddleThree .post 198 z322 :=
  z320Ok.append z321Ok
def z323 : Cubes := (q39xInput.drop 103)
theorem z323Ok : Cover pMiddleThree .post 25 z323 :=
  (q39xDone.slice (a:=103) (m:=25) (by decide +kernel)).cover
def z324 : Cubes := (q40xInput.drop 85)
theorem z324Ok : Cover pMiddleThree .post 2 z324 :=
  (q40xDone.slice (a:=85) (m:=2) (by decide +kernel)).cover
def z325 : Cubes := (q41xInput.drop 41)
theorem z325Ok : Cover pMiddleThree .post 4 z325 :=
  (q41xDone.slice (a:=41) (m:=4) (by decide +kernel)).cover
def z326 : Cubes := (q52xInput.drop 118)
theorem z326Ok : Cover pMiddleThree .post 12 z326 :=
  (q52xDone.slice (offset:=118) (m:=12) (by decide +kernel)).apply (z322Ok.routeTo (v:=(q52xLeft.drop 118)) (code:=0x000100b3006500b100b0005c005b005800560038003500a9) (by decide +kernel) (by decide +kernel)) (z322Ok.routeTo (v:=(q52xRight.drop 118)) (code:=0x000200b4006600680067005e006000590057003b00360052) (by decide +kernel) (by decide +kernel))
def z327 : Cubes := (q57xInput.drop 51)
theorem z327Ok : Cover pMiddleThree .post 66 z327 :=
  (q57xDone.slice (offset:=51) (m:=66) (by decide +kernel)).apply (z322Ok.routeTo (v:=(q57xLeft.drop 51)) (code:=0x002500c500a700a600a2002000c300a0009f009b001b00c1009900980094001600bf00920091008d001100bd008b008a0086000c00bb00b8008100070080007f007d007c007b00790003007800770075007400730071004b004a0049006e006d006b006a0069004400af006400ad005a00ac005500540032005300510050004f004e004d) (by decide +kernel) (by decide +kernel)) (z322Ok.routeTo (v:=(q57xRight.drop 51)) (code:=0x0027002400a800c400a30022001f00a100c2009c001d001a009a00c0009500180015009300be008e00130010008c00bc0087000e000b00b900820009000a0008007e00b700b6007a0005000600040076004c00b50072000000b20070006f0048006c004700460045004300ae0041003e002d00370034003300310030002f002e002c002b) (by decide +kernel) (by decide +kernel))
def z328 : Cubes := (q61xInput.drop 478)
theorem z328Ok : Cover pMiddleThree .post 21 z328 :=
  (q61xDone.slice (offset:=478) (m:=21) (by decide +kernel)).apply (z322Ok.routeTo (v:=(q61xLeft.drop 478)) (code:=0x002600a40021009d001c00960017008f00120088000d00ba008300620061005f005d003c003a003900aa) (by decide +kernel) (by decide +kernel)) (z322Ok.routeTo (v:=(q61xRight.drop 478)) (code:=0x002800a50023009e001e00970019009000140089000f00850084006300420040003f003d00ab002a0029) (by decide +kernel) (by decide +kernel))
def z329 : Cubes := z323.append 25 z324
theorem z329Ok : Cover pMiddleThree .post 27 z329 :=
  z323Ok.append z324Ok
def z330 : Cubes := z325.append 4 z326
theorem z330Ok : Cover pMiddleThree .post 16 z330 :=
  z325Ok.append z326Ok
def z331 : Cubes := z327.append 66 z328
theorem z331Ok : Cover pMiddleThree .post 87 z331 :=
  z327Ok.append z328Ok
def z332 : Cubes := z329.append 27 z330
theorem z332Ok : Cover pMiddleThree .post 43 z332 :=
  z329Ok.append z330Ok
def z333 : Cubes := z332.append 43 z331
theorem z333Ok : Cover pMiddleThree .post 130 z333 :=
  z332Ok.append z331Ok
def z334 : Cubes := (q39xInput.drop 128)
theorem z334Ok : Cover pMiddleThree .post 6 z334 :=
  (q39xDone.slice (a:=128) (m:=6) (by decide +kernel)).cover
def z335 : Cubes := (q40xInput.drop 87)
theorem z335Ok : Cover pMiddleThree .post 4 z335 :=
  (q40xDone.slice (a:=87) (m:=4) (by decide +kernel)).cover
def z336 : Cubes := (q42xInput.drop 0)
theorem z336Ok : Cover pMiddleThree .post 5 z336 :=
  (q42xDone.slice (a:=0) (m:=5) (by decide +kernel)).cover
def z337 : Cubes := (q52xInput.drop 130)
theorem z337Ok : Cover pMiddleThree .post 8 z337 :=
  (q52xDone.slice (offset:=130) (m:=8) (by decide +kernel)).apply (z333Ok.routeTo (v:=(q52xLeft.drop 130)) (code:=0x001e0073007100250070006e0022001d) (by decide +kernel) (by decide +kernel)) (z333Ok.routeTo (v:=(q52xRight.drop 130)) (code:=0x00000074007200360034006f0023006d) (by decide +kernel) (by decide +kernel))
def z338 : Cubes := (q57xInput.drop 117)
theorem z338Ok : Cover pMiddleThree .post 37 z338 :=
  (q57xDone.slice (offset:=117) (m:=37) (by decide +kernel)).apply (z333Ok.routeTo (v:=(q57xLeft.drop 117)) (code:=0x006c006b006800670066006300620061005e005d005c00590058005700540053005200510050004f00490048004200410040003c002600370035003300320030002f002e002d002c002b) (by decide +kernel) (by decide +kernel)) (z333Ok.routeTo (v:=(q57xRight.drop 117)) (code:=0x0016008100800013007f007e0010007d007c000d007b007a000a0079007800070077007600750004004a00010043002a0029003d002700380024002100200031001f001c001a0019001b) (by decide +kernel) (by decide +kernel))
def z339 : Cubes := (q61xInput.drop 499)
theorem z339Ok : Cover pMiddleThree .post 13 z339 :=
  (q61xDone.slice (offset:=499) (m:=13) (by decide +kernel)).apply (z333Ok.routeTo (v:=(q61xLeft.drop 499)) (code:=0x005a000b005500080005004d004b000200460044003e003a0039) (by decide +kernel) (by decide +kernel)) (z333Ok.routeTo (v:=(q61xRight.drop 499)) (code:=0x005b000c005600090006004e004c000300470045003f003b0028) (by decide +kernel) (by decide +kernel))
def z340 : Cubes := (q62xInput.drop 0)
theorem z340Ok : Cover pMiddleThree .post 7 z340 :=
  (q62xDone.slice (offset:=0) (m:=7) (by decide +kernel)).apply (z333Ok.routeTo (v:=(q62xLeft.drop 0)) (code:=0x00170069001400640011005f000e) (by decide +kernel) (by decide +kernel)) (z333Ok.routeTo (v:=(q62xRight.drop 0)) (code:=0x0018006a0015006500120060000f) (by decide +kernel) (by decide +kernel))
def z341 : Cubes := z334.append 6 z335
theorem z341Ok : Cover pMiddleThree .post 10 z341 :=
  z334Ok.append z335Ok
def z342 : Cubes := z336.append 5 z337
theorem z342Ok : Cover pMiddleThree .post 13 z342 :=
  z336Ok.append z337Ok
def z343 : Cubes := z338.append 37 z339
theorem z343Ok : Cover pMiddleThree .post 50 z343 :=
  z338Ok.append z339Ok
def z344 : Cubes := z341.append 10 z342
theorem z344Ok : Cover pMiddleThree .post 23 z344 :=
  z341Ok.append z342Ok
def z345 : Cubes := z343.append 50 z340
theorem z345Ok : Cover pMiddleThree .post 57 z345 :=
  z343Ok.append z340Ok
def z346 : Cubes := z344.append 23 z345
theorem z346Ok : Cover pMiddleThree .post 80 z346 :=
  z344Ok.append z345Ok
def z347 : Cubes := (q39xInput.drop 134)
theorem z347Ok : Cover pMiddleThree .post 4 z347 :=
  (q39xDone.slice (a:=134) (m:=4) (by decide +kernel)).cover
def z348 : Cubes := (q40xInput.drop 91)
theorem z348Ok : Cover pMiddleThree .post 3 z348 :=
  (q40xDone.slice (a:=91) (m:=3) (by decide +kernel)).cover
def z349 : Cubes := (q42xInput.drop 5)
theorem z349Ok : Cover pMiddleThree .post 5 z349 :=
  (q42xDone.slice (a:=5) (m:=5) (by decide +kernel)).cover
def z350 : Cubes := (q52xInput.drop 138)
theorem z350Ok : Cover pMiddleThree .post 8 z350 :=
  (q52xDone.slice (offset:=138) (m:=8) (by decide +kernel)).apply (z346Ok.routeTo (v:=(q52xLeft.drop 138)) (code:=0x00010016003c001400110009001c0018) (by decide +kernel) (by decide +kernel)) (z346Ok.routeTo (v:=(q52xRight.drop 138)) (code:=0x00020000003d00150012000f001d0019) (by decide +kernel) (by decide +kernel))
def z351 : Cubes := (q57xInput.drop 154)
theorem z351Ok : Cover pMiddleThree .post 19 z351 :=
  (q57xDone.slice (offset:=154) (m:=19) (by decide +kernel)).apply (z346Ok.routeTo (v:=(q57xLeft.drop 154)) (code:=0x00390036003300300047002d00450029004400270041002500220020001f001e001b001a0017) (by decide +kernel) (by decide +kernel)) (z346Ok.routeTo (v:=(q57xRight.drop 154)) (code:=0x004e004c004a0048000a00460005002a000400420003003f003e002100130010000800070006) (by decide +kernel) (by decide +kernel))
def z352 : Cubes := (q62xInput.drop 7)
theorem z352Ok : Cover pMiddleThree .post 13 z352 :=
  (q62xDone.slice (offset:=7) (m:=13) (by decide +kernel)).apply (z346Ok.routeTo (v:=(q62xLeft.drop 7)) (code:=0x004f003a004d0037004b003400490031002e002b004300400023) (by decide +kernel) (by decide +kernel)) (z346Ok.routeTo (v:=(q62xRight.drop 7)) (code:=0x000e003b000d0038000c0035000b0032002f002c002800260024) (by decide +kernel) (by decide +kernel))
def z353 : Cubes := z347.append 4 z348
theorem z353Ok : Cover pMiddleThree .post 7 z353 :=
  z347Ok.append z348Ok
def z354 : Cubes := z349.append 5 z350
theorem z354Ok : Cover pMiddleThree .post 13 z354 :=
  z349Ok.append z350Ok
def z355 : Cubes := z351.append 19 z352
theorem z355Ok : Cover pMiddleThree .post 32 z355 :=
  z351Ok.append z352Ok
def z356 : Cubes := z353.append 7 z354
theorem z356Ok : Cover pMiddleThree .post 20 z356 :=
  z353Ok.append z354Ok
def z357 : Cubes := z356.append 20 z355
theorem z357Ok : Cover pMiddleThree .post 52 z357 :=
  z356Ok.append z355Ok
def z358 : Cubes := (q40xInput.drop 94)
theorem z358Ok : Cover pMiddleThree .post 6 z358 :=
  (q40xDone.slice (a:=94) (m:=6) (by decide +kernel)).cover
def z359 : Cubes := (q52xInput.drop 146)
theorem z359Ok : Cover pMiddleThree .post 2 z359 :=
  (q52xDone.slice (offset:=146) (m:=2) (by decide +kernel)).apply (z357Ok.routeTo (v:=(q52xLeft.drop 146)) (code:=0x00000015) (by decide +kernel) (by decide +kernel)) (z357Ok.routeTo (v:=(q52xRight.drop 146)) (code:=0x00130016) (by decide +kernel) (by decide +kernel))
def z360 : Cubes := (q57xInput.drop 173)
theorem z360Ok : Cover pMiddleThree .post 19 z360 :=
  (q57xDone.slice (offset:=173) (m:=19) (by decide +kernel)).apply (z357Ok.routeTo (v:=(q57xLeft.drop 173)) (code:=0x0033002600310025002f0024002d00230021001f001d001b001a001900180017000d000c0014) (by decide +kernel) (by decide +kernel)) (z357Ok.routeTo (v:=(q57xRight.drop 173)) (code:=0x000b0032000a00300009002e0008002c002b002a00290028002700110010000f000e00050004) (by decide +kernel) (by decide +kernel))
def z361 : Cubes := (q62xInput.drop 20)
theorem z361Ok : Cover pMiddleThree .post 5 z361 :=
  (q62xDone.slice (offset:=20) (m:=5) (by decide +kernel)).apply (z357Ok.routeTo (v:=(q62xLeft.drop 20)) (code:=0x00220020001e001c0012) (by decide +kernel) (by decide +kernel)) (z357Ok.routeTo (v:=(q62xRight.drop 20)) (code:=0x00070003000200010006) (by decide +kernel) (by decide +kernel))
def z362 : Cubes := z358.append 6 z359
theorem z362Ok : Cover pMiddleThree .post 8 z362 :=
  z358Ok.append z359Ok
def z363 : Cubes := z360.append 19 z361
theorem z363Ok : Cover pMiddleThree .post 24 z363 :=
  z360Ok.append z361Ok
def z364 : Cubes := z362.append 8 z363
theorem z364Ok : Cover pMiddleThree .post 32 z364 :=
  z362Ok.append z363Ok
def z365 : Cubes := (q40xInput.drop 100)
theorem z365Ok : Cover pMiddleThree .post 11 z365 :=
  (q40xDone.slice (a:=100) (m:=11) (by decide +kernel)).cover
def z366 : Cubes := (q42xInput.drop 10)
theorem z366Ok : Cover pMiddleThree .post 5 z366 :=
  (q42xDone.slice (a:=10) (m:=5) (by decide +kernel)).cover
def z367 : Cubes := (q57xInput.drop 192)
theorem z367Ok : Cover pMiddleThree .post 16 z367 :=
  (q57xDone.slice (offset:=192) (m:=16) (by decide +kernel)).apply (z364Ok.routeTo (v:=(q57xLeft.drop 192)) (code:=0x0019001700150013001200110010000f000e000d000c000b000a000600090008) (by decide +kernel) (by decide +kernel)) (z364Ok.routeTo (v:=(q57xRight.drop 192)) (code:=0x001a001800160014001f001e001d001c0007001b000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z368 : Cubes := z365.append 11 z366
theorem z368Ok : Cover pMiddleThree .post 16 z368 :=
  z365Ok.append z366Ok
def z369 : Cubes := z368.append 16 z367
theorem z369Ok : Cover pMiddleThree .post 32 z369 :=
  z368Ok.append z367Ok
def z370 : Cubes := (q40xInput.drop 111)
theorem z370Ok : Cover pMiddleThree .post 11 z370 :=
  (q40xDone.slice (a:=111) (m:=11) (by decide +kernel)).cover
def z371 : Cubes := (q43xInput.drop 0)
theorem z371Ok : Cover pMiddleThree .post 5 z371 :=
  (q43xDone.slice (a:=0) (m:=5) (by decide +kernel)).cover
def z372 : Cubes := (q57xInput.drop 208)
theorem z372Ok : Cover pMiddleThree .post 16 z372 :=
  (q57xDone.slice (offset:=208) (m:=16) (by decide +kernel)).apply (z369Ok.routeTo (v:=(q57xLeft.drop 208)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z369Ok.routeTo (v:=(q57xRight.drop 208)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z373 : Cubes := z370.append 11 z371
theorem z373Ok : Cover pMiddleThree .post 16 z373 :=
  z370Ok.append z371Ok
def z374 : Cubes := z373.append 16 z372
theorem z374Ok : Cover pMiddleThree .post 32 z374 :=
  z373Ok.append z372Ok
def z375 : Cubes := (q40xInput.drop 122)
theorem z375Ok : Cover pMiddleThree .post 11 z375 :=
  (q40xDone.slice (a:=122) (m:=11) (by decide +kernel)).cover
def z376 : Cubes := (q43xInput.drop 5)
theorem z376Ok : Cover pMiddleThree .post 5 z376 :=
  (q43xDone.slice (a:=5) (m:=5) (by decide +kernel)).cover
def z377 : Cubes := (q57xInput.drop 224)
theorem z377Ok : Cover pMiddleThree .post 16 z377 :=
  (q57xDone.slice (offset:=224) (m:=16) (by decide +kernel)).apply (z374Ok.routeTo (v:=(q57xLeft.drop 224)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z374Ok.routeTo (v:=(q57xRight.drop 224)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z378 : Cubes := z375.append 11 z376
theorem z378Ok : Cover pMiddleThree .post 16 z378 :=
  z375Ok.append z376Ok
def z379 : Cubes := z378.append 16 z377
theorem z379Ok : Cover pMiddleThree .post 32 z379 :=
  z378Ok.append z377Ok
def z380 : Cubes := (q40xInput.drop 133)
theorem z380Ok : Cover pMiddleThree .post 11 z380 :=
  (q40xDone.slice (a:=133) (m:=11) (by decide +kernel)).cover
def z381 : Cubes := (q43xInput.drop 10)
theorem z381Ok : Cover pMiddleThree .post 5 z381 :=
  (q43xDone.slice (a:=10) (m:=5) (by decide +kernel)).cover
def z382 : Cubes := (q57xInput.drop 240)
theorem z382Ok : Cover pMiddleThree .post 16 z382 :=
  (q57xDone.slice (offset:=240) (m:=16) (by decide +kernel)).apply (z379Ok.routeTo (v:=(q57xLeft.drop 240)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z379Ok.routeTo (v:=(q57xRight.drop 240)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z383 : Cubes := z380.append 11 z381
theorem z383Ok : Cover pMiddleThree .post 16 z383 :=
  z380Ok.append z381Ok
def z384 : Cubes := z383.append 16 z382
theorem z384Ok : Cover pMiddleThree .post 32 z384 :=
  z383Ok.append z382Ok
def z385 : Cubes := (q57xInput.drop 256)
theorem z385Ok : Cover pMiddleThree .post 16 z385 :=
  (q57xDone.slice (offset:=256) (m:=16) (by decide +kernel)).apply (z384Ok.routeTo (v:=(q57xLeft.drop 256)) (code:=0x001f001e001d001c001b001a0019001800170016001500140013001200110010) (by decide +kernel) (by decide +kernel)) (z384Ok.routeTo (v:=(q57xRight.drop 256)) (code:=0x000f000e000d000c000b000a0009000800070006000500040003000200010000) (by decide +kernel) (by decide +kernel))
def z386 : Cubes := (q52xInput.drop 148)
theorem z386Ok : Cover pMiddleThree .post 8 z386 :=
  (q52xDone.slice (offset:=148) (m:=8) (by decide +kernel)).apply (z385Ok.routeTo (v:=(q52xLeft.drop 148)) (code:=0x000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z385Ok.routeTo (v:=(q52xRight.drop 148)) (code:=0x000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z387 : Cubes := (q52xInput.drop 156)
theorem z387Ok : Cover pMiddleThree .post 4 z387 :=
  (q52xDone.slice (offset:=156) (m:=4) (by decide +kernel)).apply (z386Ok.routeTo (v:=(q52xLeft.drop 156)) (code:=0x0006000400020000) (by decide +kernel) (by decide +kernel)) (z386Ok.routeTo (v:=(q52xRight.drop 156)) (code:=0x0007000500030001) (by decide +kernel) (by decide +kernel))
def z388 : Cubes := (q52xInput.drop 160)
theorem z388Ok : Cover pMiddleThree .post 2 z388 :=
  (q52xDone.slice (offset:=160) (m:=2) (by decide +kernel)).apply (z387Ok.routeTo (v:=(q52xLeft.drop 160)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z387Ok.routeTo (v:=(q52xRight.drop 160)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z389 : Cubes := (q52xInput.drop 162)
theorem z389Ok : Cover pMiddleThree .post 1 z389 :=
  (q52xDone.slice (offset:=162) (m:=1) (by decide +kernel)).apply (z388Ok.routeTo (v:=(q52xLeft.drop 162)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z388Ok.routeTo (v:=(q52xRight.drop 162)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
theorem complete : Certified pMiddleThree .post (start pMiddleThree .post) :=
  z389Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenThreePost
