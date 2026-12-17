import FreeOrder.FullInfo.TwoSmall.B0001
import FreeOrder.FullInfo.TwoSmall.B0002
import FreeOrder.FullInfo.TwoSmall.B0003
import FreeOrder.FullInfo.TwoSmall.B0004
import FreeOrder.FullInfo.TwoSmall.B0005
import FreeOrder.FullInfo.TwoSmall.B0006
import FreeOrder.FullInfo.TwoSmall.B0007
import FreeOrder.FullInfo.TwoSmall.B0008
import FreeOrder.FullInfo.TwoSmall.B0009
import FreeOrder.FullInfo.TwoSmall.B0010
import FreeOrder.FullInfo.TwoSmall.B0011
import FreeOrder.FullInfo.TwoSmall.B0012
import FreeOrder.FullInfo.TwoSmall.B0013
import FreeOrder.FullInfo.TwoSmall.B0014
import FreeOrder.FullInfo.TwoSmall.B0015
import FreeOrder.FullInfo.TwoSmall.B0016
import FreeOrder.FullInfo.TwoSmall.B0017
import FreeOrder.FullInfo.TwoSmall.B0018
import FreeOrder.FullInfo.TwoSmall.B0019
import FreeOrder.FullInfo.TwoSmall.B0020
import FreeOrder.FullInfo.TwoSmall.B0021
import FreeOrder.FullInfo.TwoSmall.B0022
import FreeOrder.FullInfo.TwoSmall.B0023
import FreeOrder.FullInfo.TwoSmall.B0024
import FreeOrder.FullInfo.TwoSmall.B0025
import FreeOrder.FullInfo.TwoSmall.B0026
import FreeOrder.FullInfo.TwoSmall.B0027
import FreeOrder.FullInfo.TwoSmall.B0028
import FreeOrder.FullInfo.TwoSmall.B0029
import FreeOrder.FullInfo.TwoSmall.B0030
import FreeOrder.FullInfo.TwoSmall.Raw000
import FreeOrder.FullInfo.MiddleTwo
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenTwoSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q22xInput.drop 0)
theorem z1Ok : Cover pMiddleTwo .small 1 z1 :=
  (q22xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z2 : Cubes := (q25xInput.drop 0)
theorem z2Ok : Cover pMiddleTwo .small 14 z2 :=
  (q25xDone.slice (a:=0) (m:=14) (by decide +kernel)).cover
def z3 : Cubes := (q27xInput.drop 0)
theorem z3Ok : Cover pMiddleTwo .small 15 z3 :=
  (q27xDone.slice (a:=0) (m:=15) (by decide +kernel)).cover
def z4 : Cubes := z1.append 1 z2
theorem z4Ok : Cover pMiddleTwo .small 15 z4 :=
  z1Ok.append z2Ok
def z5 : Cubes := z4.append 15 z3
theorem z5Ok : Cover pMiddleTwo .small 30 z5 :=
  z4Ok.append z3Ok
def z6 : Cubes := (q27xInput.drop 15)
theorem z6Ok : Cover pMiddleTwo .small 1 z6 :=
  (q27xDone.slice (a:=15) (m:=1) (by decide +kernel)).cover
def z7 : Cubes := (q31xInput.drop 0)
theorem z7Ok : Cover pMiddleTwo .small 3 z7 :=
  (q31xDone.slice (offset:=0) (m:=3) (by decide +kernel)).apply (z5Ok.routeTo (v:=(q31xLeft.drop 0)) (code:=0x00110010000f) (by decide +kernel) (by decide +kernel)) (z5Ok.routeTo (v:=(q31xRight.drop 0)) (code:=0x000300020001) (by decide +kernel) (by decide +kernel))
def z8 : Cubes := (q40xInput.drop 0)
theorem z8Ok : Cover pMiddleTwo .small 11 z8 :=
  (q40xDone.slice (offset:=0) (m:=11) (by decide +kernel)).apply (z5Ok.routeTo (v:=(q40xLeft.drop 0)) (code:=0x001d001c001b001a0019001800170016001500140012) (by decide +kernel) (by decide +kernel)) (z5Ok.routeTo (v:=(q40xRight.drop 0)) (code:=0x000e000d000c000b000a000900080007000600050004) (by decide +kernel) (by decide +kernel))
def z9 : Cubes := (q43xInput.drop 0)
theorem z9Ok : Cover pMiddleTwo .small 1 z9 :=
  (q43xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z5Ok.routeTo (v:=(q43xLeft.drop 0)) (code:=0x0013) (by decide +kernel) (by decide +kernel)) (z5Ok.routeTo (v:=(q43xRight.drop 0)) (code:=0x0000) (by decide +kernel) (by decide +kernel))
def z10 : Cubes := z6.append 1 z7
theorem z10Ok : Cover pMiddleTwo .small 4 z10 :=
  z6Ok.append z7Ok
def z11 : Cubes := z8.append 11 z9
theorem z11Ok : Cover pMiddleTwo .small 12 z11 :=
  z8Ok.append z9Ok
def z12 : Cubes := z10.append 4 z11
theorem z12Ok : Cover pMiddleTwo .small 16 z12 :=
  z10Ok.append z11Ok
def z13 : Cubes := (q27xInput.drop 16)
theorem z13Ok : Cover pMiddleTwo .small 4 z13 :=
  (q27xDone.slice (a:=16) (m:=4) (by decide +kernel)).cover
def z14 : Cubes := (q36xInput.drop 0)
theorem z14Ok : Cover pMiddleTwo .small 8 z14 :=
  (q36xDone.slice (offset:=0) (m:=8) (by decide +kernel)).apply (z12Ok.routeTo (v:=(q36xLeft.drop 0)) (code:=0x000d000b000900070005000000030001) (by decide +kernel) (by decide +kernel)) (z12Ok.routeTo (v:=(q36xRight.drop 0)) (code:=0x000e000c000a00080006000f00040002) (by decide +kernel) (by decide +kernel))
def z15 : Cubes := z13.append 4 z14
theorem z15Ok : Cover pMiddleTwo .small 12 z15 :=
  z13Ok.append z14Ok
def z16 : Cubes := (q1xInput.drop 0)
theorem z16Ok : Cover pMiddleTwo .small 5 z16 :=
  (q1xDone.slice (a:=0) (m:=5) (by decide +kernel)).cover
def z17 : Cubes := (q22xInput.drop 1)
theorem z17Ok : Cover pMiddleTwo .small 14 z17 :=
  (q22xDone.slice (a:=1) (m:=14) (by decide +kernel)).cover
def z18 : Cubes := (q27xInput.drop 20)
theorem z18Ok : Cover pMiddleTwo .small 3 z18 :=
  (q27xDone.slice (a:=20) (m:=3) (by decide +kernel)).cover
def z19 : Cubes := (q31xInput.drop 3)
theorem z19Ok : Cover pMiddleTwo .small 5 z19 :=
  (q31xDone.slice (offset:=3) (m:=5) (by decide +kernel)).apply (z15Ok.routeTo (v:=(q31xLeft.drop 3)) (code:=0x000a0008000600030002) (by decide +kernel) (by decide +kernel)) (z15Ok.routeTo (v:=(q31xRight.drop 3)) (code:=0x000b0009000700050004) (by decide +kernel) (by decide +kernel))
def z20 : Cubes := (q36xInput.drop 8)
theorem z20Ok : Cover pMiddleTwo .small 1 z20 :=
  (q36xDone.slice (offset:=8) (m:=1) (by decide +kernel)).apply (z15Ok.routeTo (v:=(q36xLeft.drop 8)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z15Ok.routeTo (v:=(q36xRight.drop 8)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z21 : Cubes := z16.append 5 z17
theorem z21Ok : Cover pMiddleTwo .small 19 z21 :=
  z16Ok.append z17Ok
def z22 : Cubes := z18.append 3 z19
theorem z22Ok : Cover pMiddleTwo .small 8 z22 :=
  z18Ok.append z19Ok
def z23 : Cubes := z21.append 19 z22
theorem z23Ok : Cover pMiddleTwo .small 27 z23 :=
  z21Ok.append z22Ok
def z24 : Cubes := z23.append 27 z20
theorem z24Ok : Cover pMiddleTwo .small 28 z24 :=
  z23Ok.append z20Ok
def z25 : Cubes := (q1xInput.drop 5)
theorem z25Ok : Cover pMiddleTwo .small 35 z25 :=
  (q1xDone.slice (a:=5) (m:=35) (by decide +kernel)).cover
def z26 : Cubes := (q22xInput.drop 15)
theorem z26Ok : Cover pMiddleTwo .small 21 z26 :=
  (q22xDone.slice (a:=15) (m:=21) (by decide +kernel)).cover
def z27 : Cubes := (q25xInput.drop 14)
theorem z27Ok : Cover pMiddleTwo .small 30 z27 :=
  (q25xDone.slice (a:=14) (m:=30) (by decide +kernel)).cover
def z28 : Cubes := (q27xInput.drop 23)
theorem z28Ok : Cover pMiddleTwo .small 20 z28 :=
  (q27xDone.slice (a:=23) (m:=20) (by decide +kernel)).cover
def z29 : Cubes := (q31xInput.drop 8)
theorem z29Ok : Cover pMiddleTwo .small 2 z29 :=
  (q31xDone.slice (offset:=8) (m:=2) (by decide +kernel)).apply (z24Ok.routeTo (v:=(q31xLeft.drop 8)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z24Ok.routeTo (v:=(q31xRight.drop 8)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z30 : Cubes := (q36xInput.drop 9)
theorem z30Ok : Cover pMiddleTwo .small 3 z30 :=
  (q36xDone.slice (offset:=9) (m:=3) (by decide +kernel)).apply (z24Ok.routeTo (v:=(q36xLeft.drop 9)) (code:=0x000800040005) (by decide +kernel) (by decide +kernel)) (z24Ok.routeTo (v:=(q36xRight.drop 9)) (code:=0x000900070006) (by decide +kernel) (by decide +kernel))
def z31 : Cubes := (q43xInput.drop 1)
theorem z31Ok : Cover pMiddleTwo .small 9 z31 :=
  (q43xDone.slice (offset:=1) (m:=9) (by decide +kernel)).apply (z24Ok.routeTo (v:=(q43xLeft.drop 1)) (code:=0x001a001900150014001800170016001b0013) (by decide +kernel) (by decide +kernel)) (z24Ok.routeTo (v:=(q43xRight.drop 1)) (code:=0x001200110010000f000e000d000c000b000a) (by decide +kernel) (by decide +kernel))
def z32 : Cubes := z25.append 35 z26
theorem z32Ok : Cover pMiddleTwo .small 56 z32 :=
  z25Ok.append z26Ok
def z33 : Cubes := z27.append 30 z28
theorem z33Ok : Cover pMiddleTwo .small 50 z33 :=
  z27Ok.append z28Ok
def z34 : Cubes := z29.append 2 z30
theorem z34Ok : Cover pMiddleTwo .small 5 z34 :=
  z29Ok.append z30Ok
def z35 : Cubes := z32.append 56 z33
theorem z35Ok : Cover pMiddleTwo .small 106 z35 :=
  z32Ok.append z33Ok
def z36 : Cubes := z34.append 5 z31
theorem z36Ok : Cover pMiddleTwo .small 14 z36 :=
  z34Ok.append z31Ok
def z37 : Cubes := z35.append 106 z36
theorem z37Ok : Cover pMiddleTwo .small 120 z37 :=
  z35Ok.append z36Ok
def z38 : Cubes := (q1xInput.drop 40)
theorem z38Ok : Cover pMiddleTwo .small 148 z38 :=
  (q1xDone.slice (a:=40) (m:=148) (by decide +kernel)).cover
def z39 : Cubes := (q13xInput.drop 0)
theorem z39Ok : Cover pMiddleTwo .small 2 z39 :=
  (q13xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z40 : Cubes := (q22xInput.drop 36)
theorem z40Ok : Cover pMiddleTwo .small 27 z40 :=
  (q22xDone.slice (a:=36) (m:=27) (by decide +kernel)).cover
def z41 : Cubes := (q25xInput.drop 44)
theorem z41Ok : Cover pMiddleTwo .small 1 z41 :=
  (q25xDone.slice (a:=44) (m:=1) (by decide +kernel)).cover
def z42 : Cubes := (q27xInput.drop 43)
theorem z42Ok : Cover pMiddleTwo .small 6 z42 :=
  (q27xDone.slice (a:=43) (m:=6) (by decide +kernel)).cover
def z43 : Cubes := (q31xInput.drop 10)
theorem z43Ok : Cover pMiddleTwo .small 12 z43 :=
  (q31xDone.slice (offset:=10) (m:=12) (by decide +kernel)).apply (z37Ok.routeTo (v:=(q31xLeft.drop 10)) (code:=0x0021001e001800160013002b000f000d0006000400020000) (by decide +kernel) (by decide +kernel)) (z37Ok.routeTo (v:=(q31xRight.drop 10)) (code:=0x0022001f0019006b001400120010000e0007000500030001) (by decide +kernel) (by decide +kernel))
def z44 : Cubes := (q36xInput.drop 12)
theorem z44Ok : Cover pMiddleTwo .small 17 z44 :=
  (q36xDone.slice (offset:=12) (m:=17) (by decide +kernel)).apply (z37Ok.routeTo (v:=(q36xLeft.drop 12)) (code:=0x002000330031006d001c001b001a001700150011000b00090008006a002700250023) (by decide +kernel) (by decide +kernel)) (z37Ok.routeTo (v:=(q36xRight.drop 12)) (code:=0x006e003400320030001d002f002e002d002c002a000c000a0029006c002800260024) (by decide +kernel) (by decide +kernel))
def z45 : Cubes := (q40xInput.drop 11)
theorem z45Ok : Cover pMiddleTwo .small 28 z45 :=
  (q40xDone.slice (offset:=11) (m:=28) (by decide +kernel)).apply (z37Ok.routeTo (v:=(q40xLeft.drop 11)) (code:=0x007700760075007400730072006900680067006600650064006300620061006000710070005f005e006f005d005c005b005a005900580057) (by decide +kernel) (by decide +kernel)) (z37Ok.routeTo (v:=(q40xRight.drop 11)) (code:=0x0053005200510050004f004e004d004c004b004a0049004800470046004500440043004200410040003f003e003d003c003b003a00390038) (by decide +kernel) (by decide +kernel))
def z46 : Cubes := (q43xInput.drop 10)
theorem z46Ok : Cover pMiddleTwo .small 3 z46 :=
  (q43xDone.slice (offset:=10) (m:=3) (by decide +kernel)).apply (z37Ok.routeTo (v:=(q43xLeft.drop 10)) (code:=0x005500540056) (by decide +kernel) (by decide +kernel)) (z37Ok.routeTo (v:=(q43xRight.drop 10)) (code:=0x003700360035) (by decide +kernel) (by decide +kernel))
def z47 : Cubes := z38.append 148 z39
theorem z47Ok : Cover pMiddleTwo .small 150 z47 :=
  z38Ok.append z39Ok
def z48 : Cubes := z40.append 27 z41
theorem z48Ok : Cover pMiddleTwo .small 28 z48 :=
  z40Ok.append z41Ok
def z49 : Cubes := z42.append 6 z43
theorem z49Ok : Cover pMiddleTwo .small 18 z49 :=
  z42Ok.append z43Ok
def z50 : Cubes := z44.append 17 z45
theorem z50Ok : Cover pMiddleTwo .small 45 z50 :=
  z44Ok.append z45Ok
def z51 : Cubes := z47.append 150 z48
theorem z51Ok : Cover pMiddleTwo .small 178 z51 :=
  z47Ok.append z48Ok
def z52 : Cubes := z49.append 18 z50
theorem z52Ok : Cover pMiddleTwo .small 63 z52 :=
  z49Ok.append z50Ok
def z53 : Cubes := z51.append 178 z52
theorem z53Ok : Cover pMiddleTwo .small 241 z53 :=
  z51Ok.append z52Ok
def z54 : Cubes := z53.append 241 z46
theorem z54Ok : Cover pMiddleTwo .small 244 z54 :=
  z53Ok.append z46Ok
def z55 : Cubes := (q1xInput.drop 188)
theorem z55Ok : Cover pMiddleTwo .small 4 z55 :=
  (q1xDone.slice (a:=188) (m:=4) (by decide +kernel)).cover
def z56 : Cubes := q2xInput
theorem z56Ok : Cover pMiddleTwo .small 192 z56 :=
  q2xDone.cover
def z57 : Cubes := (q3xInput.drop 0)
theorem z57Ok : Cover pMiddleTwo .small 28 z57 :=
  (q3xDone.slice (a:=0) (m:=28) (by decide +kernel)).cover
def z58 : Cubes := (q13xInput.drop 2)
theorem z58Ok : Cover pMiddleTwo .small 3 z58 :=
  (q13xDone.slice (a:=2) (m:=3) (by decide +kernel)).cover
def z59 : Cubes := (q22xInput.drop 63)
theorem z59Ok : Cover pMiddleTwo .small 28 z59 :=
  (q22xDone.slice (a:=63) (m:=28) (by decide +kernel)).cover
def z60 : Cubes := (q25xInput.drop 45)
theorem z60Ok : Cover pMiddleTwo .small 3 z60 :=
  (q25xDone.slice (a:=45) (m:=3) (by decide +kernel)).cover
def z61 : Cubes := (q27xInput.drop 49)
theorem z61Ok : Cover pMiddleTwo .small 4 z61 :=
  (q27xDone.slice (a:=49) (m:=4) (by decide +kernel)).cover
def z62 : Cubes := (q31xInput.drop 22)
theorem z62Ok : Cover pMiddleTwo .small 48 z62 :=
  (q31xDone.slice (offset:=22) (m:=48) (by decide +kernel)).apply (z54Ok.routeTo (v:=(q31xLeft.drop 22)) (code:=0x00b50094008e008c00ae00ab008500a9007f007d0079007700a4007400720070006e006c0066005f005a00560051004f004d004b0044003a0037002e002c002a00b900250023001f001d001a0018001400120010009a000d000b000900040000) (by decide +kernel) (by decide +kernel)) (z54Ok.routeTo (v:=(q31xRight.drop 22)) (code:=0x00b60095008f008d00880087008600810080007e007a00d00076007500730071006f006d00670060005b005700520050004e004c004a00bc0038002f002d002b00ba002600240020001e001b0019001500130011000f000e000c000a00050001) (by decide +kernel) (by decide +kernel))
def z63 : Cubes := (q36xInput.drop 29)
theorem z63Ok : Cover pMiddleTwo .small 68 z63 :=
  (q36xDone.slice (offset:=29) (m:=68) (by decide +kernel)).apply (z54Ok.routeTo (v:=(q36xLeft.drop 29)) (code:=0x00f200ef00ed00eb00e900e700e500e300e100df00dd00db00d900d700b300d500b20092009000af008900ac00830082007c007b00c2007800a5006a0068006500630061005e005c0058005400ce005300c000bf00be0048009f004500420040003e003c003b009d0039003500330031003000bb0027002100b8001c001600080007000600030002) (by decide +kernel) (by decide +kernel)) (z54Ok.routeTo (v:=(q36xRight.drop 29)) (code:=0x00f300f000ee00ec00ea00e800e600e400e200e000de00dc00da00d800b400d600f10093009100b000d300ad008400aa00d200d100a800a700a6006b006900a30064006200cf005d0059005500a200c100cd00cc00a1004900a000cb00430041003f003d00bd009e00ca00360034003200c900c80028009b00c600c500170099009800c400970096) (by decide +kernel) (by decide +kernel))
def z64 : Cubes := (q40xInput.drop 39)
theorem z64Ok : Cover pMiddleTwo .small 5 z64 :=
  (q40xDone.slice (offset:=39) (m:=5) (by decide +kernel)).apply (z54Ok.routeTo (v:=(q40xLeft.drop 39)) (code:=0x00b7008b008a004600c7) (by decide +kernel) (by decide +kernel)) (z54Ok.routeTo (v:=(q40xRight.drop 39)) (code:=0x00b100c300d40047009c) (by decide +kernel) (by decide +kernel))
def z65 : Cubes := (q43xInput.drop 13)
theorem z65Ok : Cover pMiddleTwo .small 1 z65 :=
  (q43xDone.slice (offset:=13) (m:=1) (by decide +kernel)).apply (z54Ok.routeTo (v:=(q43xLeft.drop 13)) (code:=0x0022) (by decide +kernel) (by decide +kernel)) (z54Ok.routeTo (v:=(q43xRight.drop 13)) (code:=0x0029) (by decide +kernel) (by decide +kernel))
def z66 : Cubes := z55.append 4 z56
theorem z66Ok : Cover pMiddleTwo .small 196 z66 :=
  z55Ok.append z56Ok
def z67 : Cubes := z57.append 28 z58
theorem z67Ok : Cover pMiddleTwo .small 31 z67 :=
  z57Ok.append z58Ok
def z68 : Cubes := z59.append 28 z60
theorem z68Ok : Cover pMiddleTwo .small 31 z68 :=
  z59Ok.append z60Ok
def z69 : Cubes := z61.append 4 z62
theorem z69Ok : Cover pMiddleTwo .small 52 z69 :=
  z61Ok.append z62Ok
def z70 : Cubes := z63.append 68 z64
theorem z70Ok : Cover pMiddleTwo .small 73 z70 :=
  z63Ok.append z64Ok
def z71 : Cubes := z66.append 196 z67
theorem z71Ok : Cover pMiddleTwo .small 227 z71 :=
  z66Ok.append z67Ok
def z72 : Cubes := z68.append 31 z69
theorem z72Ok : Cover pMiddleTwo .small 83 z72 :=
  z68Ok.append z69Ok
def z73 : Cubes := z70.append 73 z65
theorem z73Ok : Cover pMiddleTwo .small 74 z73 :=
  z70Ok.append z65Ok
def z74 : Cubes := z71.append 227 z72
theorem z74Ok : Cover pMiddleTwo .small 310 z74 :=
  z71Ok.append z72Ok
def z75 : Cubes := z74.append 310 z73
theorem z75Ok : Cover pMiddleTwo .small 384 z75 :=
  z74Ok.append z73Ok
def z76 : Cubes := (q3xInput.drop 28)
theorem z76Ok : Cover pMiddleTwo .small 164 z76 :=
  (q3xDone.slice (a:=28) (m:=164) (by decide +kernel)).cover
def z77 : Cubes := (q4xInput.drop 0)
theorem z77Ok : Cover pMiddleTwo .small 184 z77 :=
  (q4xDone.slice (a:=0) (m:=184) (by decide +kernel)).cover
def z78 : Cubes := (q13xInput.drop 5)
theorem z78Ok : Cover pMiddleTwo .small 7 z78 :=
  (q13xDone.slice (a:=5) (m:=7) (by decide +kernel)).cover
def z79 : Cubes := (q22xInput.drop 91)
theorem z79Ok : Cover pMiddleTwo .small 44 z79 :=
  (q22xDone.slice (a:=91) (m:=44) (by decide +kernel)).cover
def z80 : Cubes := (q25xInput.drop 48)
theorem z80Ok : Cover pMiddleTwo .small 1 z80 :=
  (q25xDone.slice (a:=48) (m:=1) (by decide +kernel)).cover
def z81 : Cubes := (q27xInput.drop 53)
theorem z81Ok : Cover pMiddleTwo .small 3 z81 :=
  (q27xDone.slice (a:=53) (m:=3) (by decide +kernel)).cover
def z82 : Cubes := (q28xInput.drop 0)
theorem z82Ok : Cover pMiddleTwo .small 1 z82 :=
  (q28xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z83 : Cubes := (q31xInput.drop 70)
theorem z83Ok : Cover pMiddleTwo .small 92 z83 :=
  (q31xDone.slice (offset:=70) (m:=92) (by decide +kernel)).apply (z75Ok.routeTo (v:=(q31xLeft.drop 70)) (code:=0x01790177017501730171016f016d016b016900fe00fd00dd00dc0132017d016500fc00fb00fa00cc00ca00c500c100bf00f600b7016200b500b300b100af00f500ac00a900a700a5009e009c009400920090008e012c008b008800860084007e007c007a007800f100730072006f015a00ed01210061005f005d0155005200500154004c004700ea0044003e003c011a017a002c002a00280111013c0026010c001c001b001900180016001400120010000c000900020000) (by decide +kernel) (by decide +kernel)) (z75Ok.routeTo (v:=(q31xRight.drop 70)) (code:=0x010001780176017401720170016e016c016a00e200e101680167013300d8017c00d500d400d300d200cb00c600c200c000b900b8016300b600b400b200b000ae00ad00aa00a800a6009f009d009500930091008f008d008c008900870085007f007d007b0079007700740127007001230081012500620060005e015600530051004f004d004800460045003f003d01470140002d002b017f0112013d0027010d001d001e001a010a0017010800130011000d000b00030001) (by decide +kernel) (by decide +kernel))
def z84 : Cubes := (q36xInput.drop 97)
theorem z84Ok : Cover pMiddleTwo .small 89 z84 :=
  (q36xDone.slice (offset:=97) (m:=89) (by decide +kernel)).apply (z75Ok.routeTo (v:=(q36xLeft.drop 97)) (code:=0x0135010400e000de00da00d900d600d000ce00cd00c900c700c300bd00bc00ba012f00ab00a400a200a0009a00980096012d012b012a008a00820080012800750071006e015b00ef006d006c006b0069006700650063005b005a0058005600540152011f004a011e0043011c0040014f017b014c003b014a003a014801450038014300360142003301160031013f002e013e00e600240023010f0021010e001f010b0109000f000e01070008000600050004) (by decide +kernel) (by decide +kernel)) (z75Ok.routeTo (v:=(q36xRight.drop 97)) (code:=0x017e0105013400df00db016600d7016400cf00f900f800c800c400be00f700bb013000f400f300a300a1009b00990097012e015f015e015d008300f20129007601260124015c00f001590158012200ee006800660064005c0120005900570055015300eb004b0049011d0042004100e9014e014d011b014b01490039014601190144003700350118011700320030011400e800e7002501100022013b00e5002000e40015013a0139000a0137000701360106) (by decide +kernel) (by decide +kernel))
def z85 : Cubes := (q40xInput.drop 44)
theorem z85Ok : Cover pMiddleTwo .small 10 z85 :=
  (q40xDone.slice (offset:=44) (m:=10) (by decide +kernel)).apply (z75Ok.routeTo (v:=(q40xLeft.drop 44)) (code:=0x010200d10160006a0151004e0034002f00290138) (by decide +kernel) (by decide +kernel)) (z75Ok.routeTo (v:=(q40xRight.drop 44)) (code:=0x00ff01310161015700ec015001410115011300e3) (by decide +kernel) (by decide +kernel))
def z86 : Cubes := (q43xInput.drop 14)
theorem z86Ok : Cover pMiddleTwo .small 1 z86 :=
  (q43xDone.slice (offset:=14) (m:=1) (by decide +kernel)).apply (z75Ok.routeTo (v:=(q43xLeft.drop 14)) (code:=0x0103) (by decide +kernel) (by decide +kernel)) (z75Ok.routeTo (v:=(q43xRight.drop 14)) (code:=0x0101) (by decide +kernel) (by decide +kernel))
def z87 : Cubes := z76.append 164 z77
theorem z87Ok : Cover pMiddleTwo .small 348 z87 :=
  z76Ok.append z77Ok
def z88 : Cubes := z78.append 7 z79
theorem z88Ok : Cover pMiddleTwo .small 51 z88 :=
  z78Ok.append z79Ok
def z89 : Cubes := z80.append 1 z81
theorem z89Ok : Cover pMiddleTwo .small 4 z89 :=
  z80Ok.append z81Ok
def z90 : Cubes := z82.append 1 z83
theorem z90Ok : Cover pMiddleTwo .small 93 z90 :=
  z82Ok.append z83Ok
def z91 : Cubes := z84.append 89 z85
theorem z91Ok : Cover pMiddleTwo .small 99 z91 :=
  z84Ok.append z85Ok
def z92 : Cubes := z87.append 348 z88
theorem z92Ok : Cover pMiddleTwo .small 399 z92 :=
  z87Ok.append z88Ok
def z93 : Cubes := z89.append 4 z90
theorem z93Ok : Cover pMiddleTwo .small 97 z93 :=
  z89Ok.append z90Ok
def z94 : Cubes := z91.append 99 z86
theorem z94Ok : Cover pMiddleTwo .small 100 z94 :=
  z91Ok.append z86Ok
def z95 : Cubes := z92.append 399 z93
theorem z95Ok : Cover pMiddleTwo .small 496 z95 :=
  z92Ok.append z93Ok
def z96 : Cubes := z95.append 496 z94
theorem z96Ok : Cover pMiddleTwo .small 596 z96 :=
  z95Ok.append z94Ok
def z97 : Cubes := (q4xInput.drop 184)
theorem z97Ok : Cover pMiddleTwo .small 8 z97 :=
  (q4xDone.slice (a:=184) (m:=8) (by decide +kernel)).cover
def z98 : Cubes := q5xInput
theorem z98Ok : Cover pMiddleTwo .small 192 z98 :=
  q5xDone.cover
def z99 : Cubes := q6xInput
theorem z99Ok : Cover pMiddleTwo .small 192 z99 :=
  q6xDone.cover
def z100 : Cubes := (q7xInput.drop 0)
theorem z100Ok : Cover pMiddleTwo .small 10 z100 :=
  (q7xDone.slice (a:=0) (m:=10) (by decide +kernel)).cover
def z101 : Cubes := (q13xInput.drop 12)
theorem z101Ok : Cover pMiddleTwo .small 14 z101 :=
  (q13xDone.slice (a:=12) (m:=14) (by decide +kernel)).cover
def z102 : Cubes := (q22xInput.drop 135)
theorem z102Ok : Cover pMiddleTwo .small 57 z102 :=
  (q22xDone.slice (a:=135) (m:=57) (by decide +kernel)).cover
def z103 : Cubes := (q23xInput.drop 0)
theorem z103Ok : Cover pMiddleTwo .small 15 z103 :=
  (q23xDone.slice (a:=0) (m:=15) (by decide +kernel)).cover
def z104 : Cubes := (q25xInput.drop 49)
theorem z104Ok : Cover pMiddleTwo .small 6 z104 :=
  (q25xDone.slice (a:=49) (m:=6) (by decide +kernel)).cover
def z105 : Cubes := (q27xInput.drop 56)
theorem z105Ok : Cover pMiddleTwo .small 4 z105 :=
  (q27xDone.slice (a:=56) (m:=4) (by decide +kernel)).cover
def z106 : Cubes := (q28xInput.drop 1)
theorem z106Ok : Cover pMiddleTwo .small 2 z106 :=
  (q28xDone.slice (a:=1) (m:=2) (by decide +kernel)).cover
def z107 : Cubes := (q31xInput.drop 162)
theorem z107Ok : Cover pMiddleTwo .small 183 z107 :=
  (q31xDone.slice (offset:=162) (m:=183) (by decide +kernel)).apply (z96Ok.routeTo (v:=(q31xLeft.drop 162)) (code:=0x015801ee01ed024802470192015d015701510150014c014a01480146013c013a013801870186012e0129012601220120011f011b011a02410116011401120110010e010c010a01080103010100ff00fd018300fc018200f700f500f300f200ef00ee00ed00eb00e900e700e500e1018100de00dc00d700d5023c00d200d000ce00cc00ca023b00c600c400c300c100bd00bb00b900b501d300b100af00ad017c00aa00a6009f009d009b009900970095017b00920090008e02340233023201c80088008601c601c40083022f017901780080007e007c017700790077007500720070022c022b01bf01bd0229022800670064022600620223024f005f021e005d005b00590058005701730054005201b30051021c021a004701710043024e02130212003f003d016a003a003801a9003600340030002e020d020c0208020702040203002900270167002401a401fe001f001d001b01fc01fb019d001501f5016401630197000f000d01f000010193) (by decide +kernel) (by decide +kernel)) (z96Ok.routeTo (v:=(q31xRight.drop 162)) (code:=0x015f01ef018f01ec01eb01e8015e024501540153014d014b01490147013d013b013901360134012f012a0127012301410140011c013701e00117011501130111010f010d010b01090104010201000133012c012b00fb00f800f600f4012800f00125012400ec00ea00e800e600e200e000df00dd00d800d600d400d300d100cf00cd00cb00c800c700c500fe00c200be00bc00ba00b601d400b200b000ae00ac00ab00a700c9009e009c009a00980096009400930091008f008d008c008b008a0089008701c7008500840250022d00820081007f007d007b007a0078007600730071006e006b01c001be006a0069006800650227006302240222006f006d005e005c005a006601b90056005501b501b402210060021b0048004500440218021400410040003e003c003b003901aa003700350031002f020e002d0209002c0205002b002a002800260025024a00210020001e001c01fd001a019e001601f60249001200110010000e01f100020000) (by decide +kernel) (by decide +kernel))
def z108 : Cubes := (q36xInput.drop 186)
theorem z108Ok : Cover pMiddleTwo .small 91 z108 :=
  (q36xDone.slice (offset:=186) (m:=91) (by decide +kernel)).apply (z96Ok.routeTo (v:=(q36xLeft.drop 186)) (code:=0x015b015a01590191019001e601e5015c01560155014e01450144013e013201310130012d0121011d01180107010500fa01dc01db00e300db00d901da01d8023901d7017e00bf00b300a800a400a200a101cf01ce01cc023501ca01c901c501c301c1006c01bc01ba01b80061021f0050004e004c004b01b0016f02170042016c021601ad01ab0210003201a8024c024b002301a5016501a301a201a101a00019019f019c019b019a01990196000b0009000700050003) (by decide +kernel) (by decide +kernel)) (z96Ok.routeTo (v:=(q36xRight.drop 186)) (code:=0x01620161016002530252018b018a024601e401e3018902440188013f024201df01de01dd0185011e011902400106023f00f900f100e4023e00da023d01d9023a0180017f00c001d100a900a500a301d000a0023701cd023601cb02310230007401c20176017501bb0225022001b7021d004f004d021901b10170016e024d016d01ae021501ac02110033020b02060202020101a60166020001ff002201fa01f9001801f8001701f7001401f401f2000a000800060194) (by decide +kernel) (by decide +kernel))
def z109 : Cubes := (q40xInput.drop 54)
theorem z109Ok : Cover pMiddleTwo .small 20 z109 :=
  (q40xDone.slice (offset:=54) (m:=20) (by decide +kernel)).apply (z96Ok.routeTo (v:=(q40xLeft.drop 54)) (code:=0x0142013501e1025100b800b701d500b4022e022a005301b200490046020f020a01a70013000c0004) (by decide +kernel) (by decide +kernel)) (z96Ok.routeTo (v:=(q40xRight.drop 54)) (code:=0x014301e202430184023801d6017d01d2017a017401b60172004a01af016b01690168019801f30195) (by decide +kernel) (by decide +kernel))
def z110 : Cubes := (q43xInput.drop 15)
theorem z110Ok : Cover pMiddleTwo .small 4 z110 :=
  (q43xDone.slice (offset:=15) (m:=4) (by decide +kernel)).apply (z96Ok.routeTo (v:=(q43xLeft.drop 15)) (code:=0x01ea01e901e7014f) (by decide +kernel) (by decide +kernel)) (z96Ok.routeTo (v:=(q43xRight.drop 15)) (code:=0x018e018d018c0152) (by decide +kernel) (by decide +kernel))
def z111 : Cubes := z97.append 8 z98
theorem z111Ok : Cover pMiddleTwo .small 200 z111 :=
  z97Ok.append z98Ok
def z112 : Cubes := z99.append 192 z100
theorem z112Ok : Cover pMiddleTwo .small 202 z112 :=
  z99Ok.append z100Ok
def z113 : Cubes := z101.append 14 z102
theorem z113Ok : Cover pMiddleTwo .small 71 z113 :=
  z101Ok.append z102Ok
def z114 : Cubes := z103.append 15 z104
theorem z114Ok : Cover pMiddleTwo .small 21 z114 :=
  z103Ok.append z104Ok
def z115 : Cubes := z105.append 4 z106
theorem z115Ok : Cover pMiddleTwo .small 6 z115 :=
  z105Ok.append z106Ok
def z116 : Cubes := z107.append 183 z108
theorem z116Ok : Cover pMiddleTwo .small 274 z116 :=
  z107Ok.append z108Ok
def z117 : Cubes := z109.append 20 z110
theorem z117Ok : Cover pMiddleTwo .small 24 z117 :=
  z109Ok.append z110Ok
def z118 : Cubes := z111.append 200 z112
theorem z118Ok : Cover pMiddleTwo .small 402 z118 :=
  z111Ok.append z112Ok
def z119 : Cubes := z113.append 71 z114
theorem z119Ok : Cover pMiddleTwo .small 92 z119 :=
  z113Ok.append z114Ok
def z120 : Cubes := z115.append 6 z116
theorem z120Ok : Cover pMiddleTwo .small 280 z120 :=
  z115Ok.append z116Ok
def z121 : Cubes := z118.append 402 z119
theorem z121Ok : Cover pMiddleTwo .small 494 z121 :=
  z118Ok.append z119Ok
def z122 : Cubes := z120.append 280 z117
theorem z122Ok : Cover pMiddleTwo .small 304 z122 :=
  z120Ok.append z117Ok
def z123 : Cubes := z121.append 494 z122
theorem z123Ok : Cover pMiddleTwo .small 798 z123 :=
  z121Ok.append z122Ok
def z124 : Cubes := (q7xInput.drop 10)
theorem z124Ok : Cover pMiddleTwo .small 182 z124 :=
  (q7xDone.slice (a:=10) (m:=182) (by decide +kernel)).cover
def z125 : Cubes := q8xInput
theorem z125Ok : Cover pMiddleTwo .small 192 z125 :=
  q8xDone.cover
def z126 : Cubes := (q9xInput.drop 0)
theorem z126Ok : Cover pMiddleTwo .small 51 z126 :=
  (q9xDone.slice (a:=0) (m:=51) (by decide +kernel)).cover
def z127 : Cubes := (q13xInput.drop 26)
theorem z127Ok : Cover pMiddleTwo .small 135 z127 :=
  (q13xDone.slice (a:=26) (m:=135) (by decide +kernel)).cover
def z128 : Cubes := (q23xInput.drop 15)
theorem z128Ok : Cover pMiddleTwo .small 43 z128 :=
  (q23xDone.slice (a:=15) (m:=43) (by decide +kernel)).cover
def z129 : Cubes := (q25xInput.drop 55)
theorem z129Ok : Cover pMiddleTwo .small 17 z129 :=
  (q25xDone.slice (a:=55) (m:=17) (by decide +kernel)).cover
def z130 : Cubes := (q27xInput.drop 60)
theorem z130Ok : Cover pMiddleTwo .small 12 z130 :=
  (q27xDone.slice (a:=60) (m:=12) (by decide +kernel)).cover
def z131 : Cubes := (q28xInput.drop 3)
theorem z131Ok : Cover pMiddleTwo .small 1 z131 :=
  (q28xDone.slice (a:=3) (m:=1) (by decide +kernel)).cover
def z132 : Cubes := (q29xInput.drop 0)
theorem z132Ok : Cover pMiddleTwo .small 2 z132 :=
  (q29xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z133 : Cubes := (q31xInput.drop 345)
theorem z133Ok : Cover pMiddleTwo .small 167 z133 :=
  (q31xDone.slice (offset:=345) (m:=167) (by decide +kernel)).apply (z123Ok.routeTo (v:=(q31xLeft.drop 345)) (code:=0x017c017a01dc01db017501730171016f016d016b01da01650162015d0159015601520150014e02f9014a014801460144013f0134012f012a01280126012401220120011e011a01180113010e01cf01ce02f30109010801060104010100fe00fb028702ef028501cc00f900ed00e900e700e100df00dd00db00d600d400d101c600cf00cd0264026300cb00c9026102e200c200c000bd00bb01c100b800b600b400b200ae00a400a200a0009f009d009b0099009700950093009000880086008400820080007e007b031101b601b50078023c0076007400650063006101b20060005f005c005a0059022502ce02cc005600530051004f004b00490047030b0043004101a9003e003d0211003b003a030a00360309003400320030002e002c002a00280020001f001e001d001c001a00180017001301a4001001a201a1000d02af000a000802ab01f4000400020000) (by decide +kernel) (by decide +kernel)) (z123Ok.routeTo (v:=(q31xRight.drop 345)) (code:=0x017d017b017801770176017401720170016e016c016801660163015e015a015701530151014f02fa014b014901470145014001350130012b01290127012501230121011f011b01190114010f014c010b010a013e013d010701050102013100fc028802f00286011d011c011000ea00e800e200e000de00dc010c026d00d2028b00d000ce026502e300cc00ca0262031200c300c100be00bc00ba00b900b700b500b300af00a500a300a10258009e009c009a009800960094009100890087008500830081007f007c02450244007a0079023d0077007500660064006200730070006f005d005b006d023202d002cd0067005400520050004c004a004802c2004400420040003f021202c1003c021002c0003702bf003500330031002f002d002b002900210027002500240023001b00190022001401fd001101fb000e01f70307000b0009030601f5000f00030001) (by decide +kernel) (by decide +kernel))
def z134 : Cubes := (q32xInput.drop 0)
theorem z134Ok : Cover pMiddleTwo .small 10 z134 :=
  (q32xDone.slice (offset:=0) (m:=10) (by decide +kernel)).apply (z123Ok.routeTo (v:=(q32xLeft.drop 0)) (code:=0x019d019b018d01990195018501de0183018101dd) (by decide +kernel) (by decide +kernel)) (z123Ok.routeTo (v:=(q32xRight.drop 0)) (code:=0x019e019c018e019a01970186018401870182017e) (by decide +kernel) (by decide +kernel))
def z135 : Cubes := (q36xInput.drop 277)
theorem z135Ok : Cover pMiddleTwo .small 155 z135 :=
  (q36xDone.slice (offset:=277) (m:=155) (by decide +kernel)).apply (z123Ok.routeTo (v:=(q36xLeft.drop 277)) (code:=0x019f018f0198019602fe0193018c0192018a0188017f02a10169016701640161015f015c029f01580154014d014201410136012d012c01d10297011601120111010d029202910290028d0289028300f700f500f401c9028100f202ed00f0027f027d00ee027b0279027700ec00eb00e4027200da02e900d8026f00d50269026800d301c7026602e400c7025f00c600c4025e025c025b00b1025a01bd025900ac00a900a700a602dd0254025101ba024f0092024d008e024b008c0248024601b702420240023e023b023a006e023801b3023603100234006b02300069022f0068022d022c022b0229022702260223030e021f0055021d021c02c702c602c4021b004e021801ac01aa02160214020e0038020c020a020801a70206020502ba02040203020101ff01fe0016030801f90012000602ad0005) (by decide +kernel) (by decide +kernel)) (z123Ok.routeTo (v:=(q36xRight.drop 277)) (code:=0x0191019002a4030002ff019402a301df018b0189018002a2016a02fb01d901d8016002a0015b029e0155029d014302f80137012e029801d202f50117029602950294029302f20103028e028a00f801cb00f6028201ca00f3028002ee00f100ef027e027c02ec027a027802760275027300e3027102ea00d90270026e026a02e7026701c802e501c40260031301c200c500bf025d01c001bf00b001be02e100ad00aa00a802df02de0255025201bb0250024e02d9008f02d8024a0249007d01b802430241023f02d60072023902d401b4023702d302d202330231006a02d1022e005e02cf0058022a022801b10224022202ca030c021e02c902c801ae02c502c3021a004601ad01ab02170215020f0039020d020b020901a8020702bc02bb02b800260202020002b502b302b101fa01f8000702ae02ac) (by decide +kernel) (by decide +kernel))
def z136 : Cubes := (q40xInput.drop 74)
theorem z136Ok : Cover pMiddleTwo .small 56 z136 :=
  (q40xDone.slice (offset:=74) (m:=56) (by decide +kernel)).apply (z123Ok.routeTo (v:=(q40xLeft.drop 74)) (code:=0x030402aa01f0031d031c031b030101ee0319013b0139029c029b013803180317013202f702f601150100028f00ff00fd00fa00e600e500d7026b02e60315031400ab025602dc025302da008d008b008a0071006c030f00570220030d004d004502bd02b902b602b4001501fc000c01f6) (by decide +kernel) (by decide +kernel)) (z123Ok.routeTo (v:=(q40xRight.drop 74)) (code:=0x0305030301f101ec01eb01ea01e901e801d7013c013a01d601d5029a029901d4013301d301d002f4031601cd02f1028c028402eb027402e8026c01c501c300c802e0025701bc02db01b9024c02d7024702d5023501b0022101af02cb0219021302be01a602b701a502b201a302b001a0) (by decide +kernel) (by decide +kernel))
def z137 : Cubes := (q43xInput.drop 19)
theorem z137Ok : Cover pMiddleTwo .small 11 z137 :=
  (q43xDone.slice (offset:=19) (m:=11) (by decide +kernel)).apply (z123Ok.routeTo (v:=(q43xLeft.drop 19)) (code:=0x01f202a902a802a702a601ed02a5030201ef02fc031a) (by decide +kernel) (by decide +kernel)) (z123Ok.routeTo (v:=(q43xRight.drop 19)) (code:=0x01f301e701e601e501e401e301e201e101e002fd0179) (by decide +kernel) (by decide +kernel))
def z138 : Cubes := z124.append 182 z125
theorem z138Ok : Cover pMiddleTwo .small 374 z138 :=
  z124Ok.append z125Ok
def z139 : Cubes := z126.append 51 z127
theorem z139Ok : Cover pMiddleTwo .small 186 z139 :=
  z126Ok.append z127Ok
def z140 : Cubes := z128.append 43 z129
theorem z140Ok : Cover pMiddleTwo .small 60 z140 :=
  z128Ok.append z129Ok
def z141 : Cubes := z130.append 12 z131
theorem z141Ok : Cover pMiddleTwo .small 13 z141 :=
  z130Ok.append z131Ok
def z142 : Cubes := z132.append 2 z133
theorem z142Ok : Cover pMiddleTwo .small 169 z142 :=
  z132Ok.append z133Ok
def z143 : Cubes := z134.append 10 z135
theorem z143Ok : Cover pMiddleTwo .small 165 z143 :=
  z134Ok.append z135Ok
def z144 : Cubes := z136.append 56 z137
theorem z144Ok : Cover pMiddleTwo .small 67 z144 :=
  z136Ok.append z137Ok
def z145 : Cubes := z138.append 374 z139
theorem z145Ok : Cover pMiddleTwo .small 560 z145 :=
  z138Ok.append z139Ok
def z146 : Cubes := z140.append 60 z141
theorem z146Ok : Cover pMiddleTwo .small 73 z146 :=
  z140Ok.append z141Ok
def z147 : Cubes := z142.append 169 z143
theorem z147Ok : Cover pMiddleTwo .small 334 z147 :=
  z142Ok.append z143Ok
def z148 : Cubes := z145.append 560 z146
theorem z148Ok : Cover pMiddleTwo .small 633 z148 :=
  z145Ok.append z146Ok
def z149 : Cubes := z147.append 334 z144
theorem z149Ok : Cover pMiddleTwo .small 401 z149 :=
  z147Ok.append z144Ok
def z150 : Cubes := z148.append 633 z149
theorem z150Ok : Cover pMiddleTwo .small 1034 z150 :=
  z148Ok.append z149Ok
def z151 : Cubes := (q9xInput.drop 51)
theorem z151Ok : Cover pMiddleTwo .small 141 z151 :=
  (q9xDone.slice (a:=51) (m:=141) (by decide +kernel)).cover
def z152 : Cubes := (q10xInput.drop 0)
theorem z152Ok : Cover pMiddleTwo .small 153 z152 :=
  (q10xDone.slice (a:=0) (m:=153) (by decide +kernel)).cover
def z153 : Cubes := (q13xInput.drop 161)
theorem z153Ok : Cover pMiddleTwo .small 31 z153 :=
  (q13xDone.slice (a:=161) (m:=31) (by decide +kernel)).cover
def z154 : Cubes := q14xInput
theorem z154Ok : Cover pMiddleTwo .small 192 z154 :=
  q14xDone.cover
def z155 : Cubes := q15xInput
theorem z155Ok : Cover pMiddleTwo .small 192 z155 :=
  q15xDone.cover
def z156 : Cubes := (q16xInput.drop 0)
theorem z156Ok : Cover pMiddleTwo .small 1 z156 :=
  (q16xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z157 : Cubes := (q23xInput.drop 58)
theorem z157Ok : Cover pMiddleTwo .small 42 z157 :=
  (q23xDone.slice (a:=58) (m:=42) (by decide +kernel)).cover
def z158 : Cubes := (q25xInput.drop 72)
theorem z158Ok : Cover pMiddleTwo .small 3 z158 :=
  (q25xDone.slice (a:=72) (m:=3) (by decide +kernel)).cover
def z159 : Cubes := (q27xInput.drop 72)
theorem z159Ok : Cover pMiddleTwo .small 11 z159 :=
  (q27xDone.slice (a:=72) (m:=11) (by decide +kernel)).cover
def z160 : Cubes := (q28xInput.drop 4)
theorem z160Ok : Cover pMiddleTwo .small 4 z160 :=
  (q28xDone.slice (a:=4) (m:=4) (by decide +kernel)).cover
def z161 : Cubes := (q29xInput.drop 2)
theorem z161Ok : Cover pMiddleTwo .small 1 z161 :=
  (q29xDone.slice (a:=2) (m:=1) (by decide +kernel)).cover
def z162 : Cubes := (q32xInput.drop 10)
theorem z162Ok : Cover pMiddleTwo .small 223 z162 :=
  (q32xDone.slice (offset:=10) (m:=223) (by decide +kernel)).apply (z150Ok.routeTo (v:=(q32xLeft.drop 10)) (code:=0x01a801a601a40229022702250222021e021c03fe03fd03fc01a1019f02170210020e020902070205020101ff01fd01f701f201f001ec01e8019d019c01e7019a019801e601e50196019501e2019401df01dc01da01d801d601d401d201d001ca01c801c601c401c201c001be02560191018f018e01bb01b801b601b401b201b0018c018a018801ae018401ab018301820180017e017b0178017501730171016e016d016a0166025101630162015e015c015a02500157015401520150014e01480143013f01350133012a0128024e012503ff0123011f011d0118011701120110031a010e010d010c024d01090105010100fd00fb024c00f300ec00e500e300e203af030903f203ef03ab03ec00cb00c7024803a4039c039a024300af00ab03e10383038202d900a900a502d800a4024002d5037d00a1023f037c023e03790378009f037003da036c008f008d00880082008002be007c02bb0364035f035d023900700238006900680064005a0351034e00550051004f004d004802350344003900360034033903cd00320030002d002a0024001f0333001d001b0018001603c902860010000e000c02300282000900080279032c027e027c000500020000) (by decide +kernel) (by decide +kernel)) (z150Ok.routeTo (v:=(q32xRight.drop 10)) (code:=0x022d01a701a5022a022802260223021f021d021a0219027a01a201a002180211020f0224020802060202020001fe01f8021b01f101ed01e90329019e0214019b019902130212019701e401e301e101e001dd01db01d901d701d501d301d101cb01c901c701c501c301c101bf01930192019001bd01bc01b901b701b501b301b1018d018b018901af01ad01ac01aa01870181017f017c0179017601740172016f01a9016b016703240164017a015f015d015b01590170016c01530151014f01490144014001360134012b03bc01270126031d01240120011e014b014a01130111031b010f01460145010b010a0106010200fe00fc03b800f400ed00e600e4012903b000da03f303f003ed02ff00cc00c802fb03a5039d039b00b800c600ac03a1038403df00ba00aa00a603e500b902d702d602d400a2038f038e037b037a038d00b60371036f00970090008e0089008300810368007d036603650360035e00710086006b006a007b0065005b035203d1005600720050004e004902a40345003a0037003503ce033800330031002e002b0025002003cc0026001c00190017033102900011000f000d028503c8000a02800007032d027f027d000600030001) (by decide +kernel) (by decide +kernel))
def z163 : Cubes := (q36xInput.drop 432)
theorem z163Ok : Cover pMiddleTwo .small 80 z163 :=
  (q36xDone.slice (offset:=432) (m:=80) (by decide +kernel)).apply (z150Ok.routeTo (v:=(q36xLeft.drop 432)) (code:=0x02cd03dd02ca02c802c603db0099009603d800940092009102c4008a0087008402c102bf02bd02bc023a02b902b703d60078007600740073006e006c006600630061006002b302b1005d02af035303d402ac005902ab0058005302a803480052004c004a0046004402a502a30341004302a1029f029d029b00420295003e0038033a029103350028028f0022028e028c028a001e02880287032f00140283000b) (by decide +kernel) (by decide +kernel)) (z150Ok.routeTo (v:=(q36xRight.drop 432)) (code:=0x02ce02cc02cb02c902c70372009a03d903690095009303d7008c008b02c3008502c2007e0367023c023b02ba02b80362007903d5007502b6006f006d006702b5006202b4005f02b2005e02b0035402ad034f03d303d202aa005402a9034903d00236004b0047004502a60343034203cf02a202a0029e029c02990040003f0292033b002f03360029002302330021028d028b0289001a02310330001502840281) (by decide +kernel) (by decide +kernel))
def z164 : Cubes := (q37xInput.drop 0)
theorem z164Ok : Cover pMiddleTwo .small 119 z164 :=
  (q37xDone.slice (offset:=0) (m:=119) (by decide +kernel)).apply (z150Ok.routeTo (v:=(q37xLeft.drop 0)) (code:=0x032a02200277026603fa027603f802740273021503c4020c020a020301fb01f901f501f301ee01ea026e032703c101ce01cc01ba025403bd01850326017701680323016001580155014c0141013d013b01390131012c031e0121011b0119031c03180107010300ff00f900f80316031503b6030f00e700e000de03f600db030c030a030800d700d603ad03060304030200d4030003eb00d000ce00cd02f902f702f503ea02f303e700c302f102ef00c202ee03a0039e0244039602ec039100be00bd00bb02ea02e802e603e300b403e200b000ad024102e202e002de03e002da037f00a702d302d103de0375009b) (by decide +kernel) (by decide +kernel)) (z150Ok.routeTo (v:=(q37xRight.drop 0)) (code:=0x02580221026b040403fb026303f9026003f702160328020d020b020401fc01fa01f601f401ef01eb026f025701de01cf01cd03bf025501860252017d032501690165016103220156014d0142013e013c013a0132012d031f0122011c011a0114031901080104010000fa03ba00f700f603b7031000e800e100df00dd00dc030d030b03ae00d803ee030703ac0305030300d5030103a900d100cf03a702fa02f802f602f403e803a200c402f202f003e6024602ed039f024503970393039200bf039000bc02eb02e902e7038a00b502e402e300ae0242038502e102df02db0381038000a800a002d203770376009c) (by decide +kernel) (by decide +kernel))
def z165 : Cubes := (q40xInput.drop 130)
theorem z165Ok : Cover pMiddleTwo .small 92 z165 :=
  (q40xDone.slice (offset:=130) (m:=92) (by decide +kernel)).apply (z150Ok.routeTo (v:=(q40xLeft.drop 130)) (code:=0x025a022f022e022b03c504080407040604050403040204010275027202710270026d026c03be032101370130012e03bb011503b900f500f2031300f000ef00ee031100ea00e9030e03f503f403f102fe00d300d200ca00c900c503e9039800c100c000b7038b00b300b200b1038602dc00a3009e009d02cf03dc009802c5036a007f007a0077035b03590357005c02ae0350005702a7034a0346033f033e029802970041003d003c003b002c0027033203ca0012032e0004) (by decide +kernel) (by decide +kernel)) (z150Ok.routeTo (v:=(q40xRight.drop 130)) (code:=0x040903c6032b022c01a3026a0269026802670265026402620261025f025e025d025c025b0253014701380320012f024f01160317031403b503b400f103b3031203b200eb03b1024b024a00d9024903aa02fd03a802fc03a603a3024703990395039403e4038c02e503890388038702dd037e02d003740373023d036e036d036b02c003630361035c035a0358035603550237034d034c034b03470340029a0234033d02960294033c02930337033403cb0232001303c7027b) (by decide +kernel) (by decide +kernel))
def z166 : Cubes := (q43xInput.drop 30)
theorem z166Ok : Cover pMiddleTwo .small 3 z166 :=
  (q43xDone.slice (offset:=30) (m:=3) (by decide +kernel)).apply (z150Ok.routeTo (v:=(q43xLeft.drop 30)) (code:=0x025903c20400) (by decide +kernel) (by decide +kernel)) (z150Ok.routeTo (v:=(q43xRight.drop 30)) (code:=0x027803c303c0) (by decide +kernel) (by decide +kernel))
def z167 : Cubes := z151.append 141 z152
theorem z167Ok : Cover pMiddleTwo .small 294 z167 :=
  z151Ok.append z152Ok
def z168 : Cubes := z153.append 31 z154
theorem z168Ok : Cover pMiddleTwo .small 223 z168 :=
  z153Ok.append z154Ok
def z169 : Cubes := z155.append 192 z156
theorem z169Ok : Cover pMiddleTwo .small 193 z169 :=
  z155Ok.append z156Ok
def z170 : Cubes := z157.append 42 z158
theorem z170Ok : Cover pMiddleTwo .small 45 z170 :=
  z157Ok.append z158Ok
def z171 : Cubes := z159.append 11 z160
theorem z171Ok : Cover pMiddleTwo .small 15 z171 :=
  z159Ok.append z160Ok
def z172 : Cubes := z161.append 1 z162
theorem z172Ok : Cover pMiddleTwo .small 224 z172 :=
  z161Ok.append z162Ok
def z173 : Cubes := z163.append 80 z164
theorem z173Ok : Cover pMiddleTwo .small 199 z173 :=
  z163Ok.append z164Ok
def z174 : Cubes := z165.append 92 z166
theorem z174Ok : Cover pMiddleTwo .small 95 z174 :=
  z165Ok.append z166Ok
def z175 : Cubes := z167.append 294 z168
theorem z175Ok : Cover pMiddleTwo .small 517 z175 :=
  z167Ok.append z168Ok
def z176 : Cubes := z169.append 193 z170
theorem z176Ok : Cover pMiddleTwo .small 238 z176 :=
  z169Ok.append z170Ok
def z177 : Cubes := z171.append 15 z172
theorem z177Ok : Cover pMiddleTwo .small 239 z177 :=
  z171Ok.append z172Ok
def z178 : Cubes := z173.append 199 z174
theorem z178Ok : Cover pMiddleTwo .small 294 z178 :=
  z173Ok.append z174Ok
def z179 : Cubes := z175.append 517 z176
theorem z179Ok : Cover pMiddleTwo .small 755 z179 :=
  z175Ok.append z176Ok
def z180 : Cubes := z177.append 239 z178
theorem z180Ok : Cover pMiddleTwo .small 533 z180 :=
  z177Ok.append z178Ok
def z181 : Cubes := z179.append 755 z180
theorem z181Ok : Cover pMiddleTwo .small 1288 z181 :=
  z179Ok.append z180Ok
def z182 : Cubes := (q10xInput.drop 153)
theorem z182Ok : Cover pMiddleTwo .small 39 z182 :=
  (q10xDone.slice (a:=153) (m:=39) (by decide +kernel)).cover
def z183 : Cubes := (q11xInput.drop 0)
theorem z183Ok : Cover pMiddleTwo .small 170 z183 :=
  (q11xDone.slice (a:=0) (m:=170) (by decide +kernel)).cover
def z184 : Cubes := (q16xInput.drop 1)
theorem z184Ok : Cover pMiddleTwo .small 191 z184 :=
  (q16xDone.slice (a:=1) (m:=191) (by decide +kernel)).cover
def z185 : Cubes := (q17xInput.drop 0)
theorem z185Ok : Cover pMiddleTwo .small 135 z185 :=
  (q17xDone.slice (a:=0) (m:=135) (by decide +kernel)).cover
def z186 : Cubes := (q23xInput.drop 100)
theorem z186Ok : Cover pMiddleTwo .small 40 z186 :=
  (q23xDone.slice (a:=100) (m:=40) (by decide +kernel)).cover
def z187 : Cubes := (q25xInput.drop 75)
theorem z187Ok : Cover pMiddleTwo .small 3 z187 :=
  (q25xDone.slice (a:=75) (m:=3) (by decide +kernel)).cover
def z188 : Cubes := (q27xInput.drop 83)
theorem z188Ok : Cover pMiddleTwo .small 16 z188 :=
  (q27xDone.slice (a:=83) (m:=16) (by decide +kernel)).cover
def z189 : Cubes := (q28xInput.drop 8)
theorem z189Ok : Cover pMiddleTwo .small 1 z189 :=
  (q28xDone.slice (a:=8) (m:=1) (by decide +kernel)).cover
def z190 : Cubes := (q30xInput.drop 0)
theorem z190Ok : Cover pMiddleTwo .small 1 z190 :=
  (q30xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z191 : Cubes := (q32xInput.drop 233)
theorem z191Ok : Cover pMiddleTwo .small 279 z191 :=
  (q32xDone.slice (offset:=233) (m:=279) (by decide +kernel)).apply (z181Ok.routeTo (v:=(q32xLeft.drop 233)) (code:=0x0195019301890187018501830181010901070105017d0101017800fd00fc017501730171016f016d016b01690167015e015d015b0159015500f700f500f300f000ee00ec0150014e00e800e7014d00e500e300e20148014701450143014100e0013d013c013a00df039900db013800d9013700d800d700d500d300d1039700cc00ca00c80134013201300489038f00c400c200c000be012e00bd00bb0487038b00b5038900b20388048604850385048104f0037f00ab037e00a800a2012a00a0037a0378047c0376047a0479036c0477036b0368009f0473009d0099009704eb0472047004ea036604e804e604e50365046f04e20096046e009300920364008f008e0363008b0128008800860085008402e4046c046a0468035e046500810463045e04db045d045b035b007d04d9007b035a0078045804570455045402de044e044c04d4044a04480075044700720443044204d0006d006b0066043c04380436043504cb043304c900620432005f0431043004c8042d042c042b04c6005e005b042a042904280059042600570053005104240423004d033a03390420041e041b041a004b04c204c104bf0417004804160046041400440041032d0412003e02cc040d040c040b032c04bc04bb003b0403040104000031002f002b03ff03fe03fd03fb03fa03f803f604b7002a04b3002903f304b1002704b00024032202f30021031c031b03ef031a04ae031903ec031803e904ac03140310000f000d000b030e030802c603060305030400030000) (by decide +kernel) (by decide +kernel)) (z181Ok.routeTo (v:=(q32xRight.drop 233)) (code:=0x01960194018a0188018601840182010a01080106017e04f2017900fe01770176017401720170016e016c016a0168015f018b015c015a015600f800f600f4010000ef00ed039e014f00fb0166016500e600e4014a0164016301460144016200e1013e0158013b00f900dd00dc015400da01530136039800d600d400d200ce00cd00cb00c9013501330131039000c600c500c300c100bf012f00d000bc038c00b800b600b400b3048a0395038703860482048000ad00ac00aa00a900a3012d00ba038d038304840377047b04ec03810483038000af00ae0474009e009a0098047f04ef047104ee00a704e904e7047e00a604e404e300a50095009400a40091009000a1008d008c012900890087012701260083046d046b0469046704660082046404dd04dc0080045c007f007e04da007c007a0079045904d8045600770450044f04d604d5044b044900760074007304d2006f04d1006e006c043f04530446044504440071043404ca007000610060044104cf042f042e04ce006a04c70069005c044004c5005a006804270058005400520425033b004e0422042104c4041f041c04c3004c0419041804c0004a00490047033104150045032e04130040003f040f040e04be04bd003d040a0406003c04b9041104100032003003290405040404ba04b8003a03f903f7040200390038003703f404b2002800260025003302f40022031d03f004af001c03ee001503ed03eb03ea04ad001304ab0010000e000c030f04aa000a0009000804a900040001) (by decide +kernel) (by decide +kernel))
def z192 : Cubes := (q33xInput.drop 0)
theorem z192Ok : Cover pMiddleTwo .small 180 z192 :=
  (q33xDone.slice (offset:=0) (m:=180) (by decide +kernel)).apply (z181Ok.routeTo (v:=(q33xLeft.drop 0)) (code:=0x050402c3050202b7012402b202b002af02ad02ab02a902a702a502a302a202a1029d029b029a029902980296029402920290028e028d028b028902870285028402830281027f027d027b027a02780276027402720270026d026b03de02680266026402620260025e025c025a025803dc025602530251024f024d024b02490247024504a7024303d90241023f023d023702fd04a404a204a00236023402320230049f022d022b02290227022503d2021c021a049c03cf021703cc02140212020d020902070205049903ca049701ff03c801fd01fb01f302fa02f7011d011b01f1011801ef01ee01ec01eb01ea01e801e601e501e401e201e001df01de03b903b801dc01da01d901d801d601d5049101d401d201d001cf01ce01cc01ca01c901c801c701c501c301c1049003b203b101c003af03ad01bf01bd01bc01bb01ba01b801b601b401b301b101b001ae01ac0115011301a9010f01a6010e010d01a1019f019d019b01990197) (by decide +kernel) (by decide +kernel)) (z181Ok.routeTo (v:=(q33xRight.drop 0)) (code:=0x02c502c4050302b8012502b302b102c202ae02ac02aa02a802a602a402c102c0029e029c02bf02be02bd0297029502930291028f02bc028c028a0288028602bb02ba02820280027e027c02b902790277027502730271026e026c026a02690267026502630261025f025d025b025903dd0257025402520250024e024c024a0248024603db024403da02420240023e023803d604a502f202f0026f023502330231022f022e022c022a0228022604a80255021b049d03d00218021602150213020e020a02080206049a02010498020003c901fe01fc01f404a604a30121011c022402230222022101ed0220021f01e901e7021e021d01e301e1021903ce049b03cd01dd01db0211021001d703b303cb020f01d301d1020c020b01cd01cb02040203020201c601c401c2049603c7049501fa03b003ae03ac01be03c601f901f801b901b701b501f701b201f201af01ad0116011401aa011001a701a501a301a201a0019e019c019a0198) (by decide +kernel) (by decide +kernel))
def z193 : Cubes := (q37xInput.drop 119)
theorem z193Ok : Cover pMiddleTwo .small 121 z193 :=
  (q37xDone.slice (offset:=119) (m:=121) (by decide +kernel)).apply (z181Ok.routeTo (v:=(q37xLeft.drop 119)) (code:=0x02ef02b4029f03df03d803d70500012304fe04fc04fa04f804a102fb03d503d303d10120011f04f6049404f302f802f503c501190492011103a501a403a30190018e018c03a1010b0102039f017c017a016000f10151048d048c00e90149013f0139048b03930391048800b9038a012c00b004f1012b04ed037b03790372036e036d036a0369009b036704df04de0461045f035c0359044d0356043d02db02d804cd03500437034d0349034502d30343033f0055004f02d102cf0336033303320042032f032a003500340325002c0323031f001f001d001a00180016001403e7031303120006030d030c0005030a03090002) (by decide +kernel) (by decide +kernel)) (z181Ok.routeTo (v:=(q37xRight.drop 119)) (code:=0x050703e002a002ee023c023b023a023904ff04fd04fb04f902f102fc012203d4049e01f601f504f704f504f402f902f6011e011a0117011203a6048e03a40191018f018d02ec010c010302eb00ff017b016100f2015200eb02ea00ea039b014000de00cf03940392038e02e900b7038400b10382037d037c02e8047d0373036f02e704760475009c02e504e0035f04620460035d02e202dd0357043e02dc02d9043b043a034e0063034a034602d403440340033c005002d202d0041d033402cd00430330040703270326002e002d032403f10020001e001b0019001703160315001203e6000702c803e303e2030b03020303) (by decide +kernel) (by decide +kernel))
def z194 : Cubes := (q40xInput.drop 222)
theorem z194Ok : Cover pMiddleTwo .small 62 z194 :=
  (q40xDone.slice (offset:=222) (m:=62) (by decide +kernel)).apply (z181Ok.routeTo (v:=(q40xLeft.drop 222)) (code:=0x050102b503c303c103bf03bd01f003ba050603b603b4050501ab03a801a8048f03a20180017f0157014c014b014200c7037403700478008a04e10360045a035804d7045104d3035400650352035104390064034b04cc03470341005d005603370335032b0408003603fc03f504b400230320031e03e803e400110307) (by decide +kernel) (by decide +kernel)) (z181Ok.routeTo (v:=(q40xRight.drop 222)) (code:=0x03e102b603c403c203c003be03bc03bb049303b703b503ab03aa03a903a702ed0192010403a000fa039d039c039a03960375037102e6036202e3036102e102e002df045203550067035302da02d702d6034f034c02d503480342033e033d033802ce02cb0409032802ca04b604b503f2032102c9031703e5031102c7) (by decide +kernel) (by decide +kernel))
def z195 : Cubes := (q43xInput.drop 33)
theorem z195Ok : Cover pMiddleTwo .small 2 z195 :=
  (q43xDone.slice (offset:=33) (m:=2) (by decide +kernel)).apply (z181Ok.routeTo (v:=(q43xLeft.drop 33)) (code:=0x02ff02fe) (by decide +kernel) (by decide +kernel)) (z181Ok.routeTo (v:=(q43xRight.drop 33)) (code:=0x03010300) (by decide +kernel) (by decide +kernel))
def z196 : Cubes := z182.append 39 z183
theorem z196Ok : Cover pMiddleTwo .small 209 z196 :=
  z182Ok.append z183Ok
def z197 : Cubes := z184.append 191 z185
theorem z197Ok : Cover pMiddleTwo .small 326 z197 :=
  z184Ok.append z185Ok
def z198 : Cubes := z186.append 40 z187
theorem z198Ok : Cover pMiddleTwo .small 43 z198 :=
  z186Ok.append z187Ok
def z199 : Cubes := z188.append 16 z189
theorem z199Ok : Cover pMiddleTwo .small 17 z199 :=
  z188Ok.append z189Ok
def z200 : Cubes := z190.append 1 z191
theorem z200Ok : Cover pMiddleTwo .small 280 z200 :=
  z190Ok.append z191Ok
def z201 : Cubes := z192.append 180 z193
theorem z201Ok : Cover pMiddleTwo .small 301 z201 :=
  z192Ok.append z193Ok
def z202 : Cubes := z194.append 62 z195
theorem z202Ok : Cover pMiddleTwo .small 64 z202 :=
  z194Ok.append z195Ok
def z203 : Cubes := z196.append 209 z197
theorem z203Ok : Cover pMiddleTwo .small 535 z203 :=
  z196Ok.append z197Ok
def z204 : Cubes := z198.append 43 z199
theorem z204Ok : Cover pMiddleTwo .small 60 z204 :=
  z198Ok.append z199Ok
def z205 : Cubes := z200.append 280 z201
theorem z205Ok : Cover pMiddleTwo .small 581 z205 :=
  z200Ok.append z201Ok
def z206 : Cubes := z203.append 535 z204
theorem z206Ok : Cover pMiddleTwo .small 595 z206 :=
  z203Ok.append z204Ok
def z207 : Cubes := z205.append 581 z202
theorem z207Ok : Cover pMiddleTwo .small 645 z207 :=
  z205Ok.append z202Ok
def z208 : Cubes := z206.append 595 z207
theorem z208Ok : Cover pMiddleTwo .small 1240 z208 :=
  z206Ok.append z207Ok
def z209 : Cubes := (q11xInput.drop 170)
theorem z209Ok : Cover pMiddleTwo .small 22 z209 :=
  (q11xDone.slice (a:=170) (m:=22) (by decide +kernel)).cover
def z210 : Cubes := (q12xInput.drop 0)
theorem z210Ok : Cover pMiddleTwo .small 64 z210 :=
  (q12xDone.slice (a:=0) (m:=64) (by decide +kernel)).cover
def z211 : Cubes := (q17xInput.drop 135)
theorem z211Ok : Cover pMiddleTwo .small 57 z211 :=
  (q17xDone.slice (a:=135) (m:=57) (by decide +kernel)).cover
def z212 : Cubes := q18xInput
theorem z212Ok : Cover pMiddleTwo .small 192 z212 :=
  q18xDone.cover
def z213 : Cubes := (q19xInput.drop 0)
theorem z213Ok : Cover pMiddleTwo .small 36 z213 :=
  (q19xDone.slice (a:=0) (m:=36) (by decide +kernel)).cover
def z214 : Cubes := (q23xInput.drop 140)
theorem z214Ok : Cover pMiddleTwo .small 51 z214 :=
  (q23xDone.slice (a:=140) (m:=51) (by decide +kernel)).cover
def z215 : Cubes := (q25xInput.drop 78)
theorem z215Ok : Cover pMiddleTwo .small 8 z215 :=
  (q25xDone.slice (a:=78) (m:=8) (by decide +kernel)).cover
def z216 : Cubes := (q27xInput.drop 99)
theorem z216Ok : Cover pMiddleTwo .small 27 z216 :=
  (q27xDone.slice (a:=99) (m:=27) (by decide +kernel)).cover
def z217 : Cubes := (q29xInput.drop 3)
theorem z217Ok : Cover pMiddleTwo .small 2 z217 :=
  (q29xDone.slice (a:=3) (m:=2) (by decide +kernel)).cover
def z218 : Cubes := (q30xInput.drop 1)
theorem z218Ok : Cover pMiddleTwo .small 1 z218 :=
  (q30xDone.slice (a:=1) (m:=1) (by decide +kernel)).cover
def z219 : Cubes := (q33xInput.drop 180)
theorem z219Ok : Cover pMiddleTwo .small 284 z219 :=
  (q33xDone.slice (offset:=180) (m:=284) (by decide +kernel)).apply (z208Ok.routeTo (v:=(q33xLeft.drop 180)) (code:=0x0215041e0211020f020d020902080206041d0203020101ff01fd01f701f501f301f101eb01e601e401e201e001dd01d701d301d101cb01c901c701c501bd01bc04d501b601b40414041201ac01a401a1019f019e019d019c01990403019601930190018f018d018a01880187018501840182017f017d017b017a017901770176017403f4017103e8016f016c01690167016501630160015b01590156048e048d048c048a00cf048900ce03d10487015303c60151014e014a0147014501430141013f013c0138013500cb0483048103b004d2047e00c704ce03ab03a7047d04cb01330131012e012c012a01280125012301210120011e011b0119047804760116036601140112011004750474036104c4047300c104c303600238035e010e010c035303510109010701040102010000bc00ba00b9034e034a03490236046a00b400f700f400ee00ec023500b100ac032d00e900e500e3046300a5031d0462031c031b0461031a031500a100d90234045b0459045704bb045502ef02ee009d009b02e9009900d500d402e400d20451044f0092008c008a008702d0022a0081007f02be007b007900750449044704ae044404ab04410071006b006a02a504a702a40068006600650062043c005e043802900435004d0434004a004500420041003f003e003a0220028000390431003704a1049f00350032026e0031049d002c002a0029024900240022049c042d001c042b001b001800160261042800140011025f024204250424042304220008042002170007000602540000) (by decide +kernel) (by decide +kernel)) (z208Ok.routeTo (v:=(q33xRight.drop 180)) (code:=0x0216021402120210020e020a02130207020502040202020001fe01f801f601f401f201ec01e701e501e301e101de01d801d401d201cc01ca01c801c601be01ef041c01e801b501df041301d601a501d501a001d001cf01ce019a0198019701cd019101c401c3018b018901c201c101c00183018001bf017c01ba01b9017801b8017503f5017203e90170016d016a0168016601640161015c015a0157048f03d503d403d3049400d003f603d203ea015403c70152014f014b01480146014401420140013d0139013603d60484048203b104d300c803ae03ad03ac03a804cd04cc014d01320149012d037d013b0126013701220134011f011c011a04c504770117036701150113011104ca037704c8037500c5037404c7037303720470010f010d046f0352010a010801050103010100bd00bb00c0035f034b046d00b600b50346010600f500ef00ed00b300b2032f032e00ea00e600e4033000a6031e0466032c032b032a0329046500a2030c00ab045c045e04580304045602f0009f00a0009c02ea009a00db00d800d300d7045204500093008d008b008804b804b50082008004b2007c007a0076044a04b40446044504b30442007e006c007d006904b1043e0078006700770063043d005f02a2005504a3004e04a2004b00460054005300400437003b00520051027f04320038028304a0004c003304330044049e002d002b0043024a00250023042f042e001d042c042a00190244049b0429001500120499024304270426049a0010000904210259000b000a041f0001) (by decide +kernel) (by decide +kernel))
def z220 : Cubes := (q37xInput.drop 240)
theorem z220Ok : Cover pMiddleTwo .small 176 z220 :=
  (q37xDone.slice (offset:=240) (m:=176) (by decide +kernel)).apply (z208Ok.routeTo (v:=(q37xLeft.drop 240)) (code:=0x020b01bb049601aa04090194019203f203f003ee03ec017303e403e2016e03df016b015d0158048b03cf03ce03cc03ca0155023c03c803c203c0015003bd014c013a03b303b20251024f047f00c903af04cf03a903a1039d039903930391038f0130038c012f0378024d04c9047c037003690364036200c300c20471035c0354034f00be034c046e00b7034803470344034204c0033c046800fe00fd00fb00f90467033500f300f200f100f000af00ad03240322032000e700a900a7031603120310030e00a300dc030a03080306030202fa02f902f702f502f302f1009e009402e702e500d102e202e102df02da02d800910085044d04b602cc044b02c9008402c402bd04af02ba02b902b7007402b202b00060029e029c029b00590057024c0291028e028b028902860048024b003c0281027d021e027b0277027302710036002e002702470246001f0269001a0245021b02620013000c0257000402550002) (by decide +kernel) (by decide +kernel)) (z208Ok.routeTo (v:=(q37xRight.drop 240)) (code:=0x020c041b041a040b01a80195040003f303f103ef03ed03eb03e503e303e103e003de015e03d7024103d0048803cd03cb03c9023d023b03c303c103bf03be03bc03b40240023f0480025000ca023a04d104d003aa03a2039e039a039403920390038e038d038b0379024e037600c60371036a0365036300c402390472035d035504c200bf034d00b80237046c046b0345034304c104bf033b00ff033a00fc00fa03370336033403330332033100b000ae03250323032100e800aa00a8031703130311030f00a4030d030b03090307030302fb045302f802f602f402f202ed009504ba02e602e3022f04b902e0044e02d902d50086022c04b70229044c02ca02c602c504b0044802bb04a902b802b602b302b10061029f043b04a5005a005800560292028f0221028a04a400490047003d0282027e021f027c0278027402720270002f00280248026c0020026a02650017021c02630260025b0258000502560003) (by decide +kernel) (by decide +kernel))
def z221 : Cubes := (q40xInput.drop 284)
theorem z221Ok : Cover pMiddleTwo .small 159 z221 :=
  (q40xDone.slice (offset:=284) (m:=159) (by decide +kernel)).apply (z208Ok.routeTo (v:=(q40xLeft.drop 284)) (code:=0x04d6023e01fb01f901ed01e901db01d904d4041801b3041501b101b0040f01ae040e01ad01ab01a9040701a601a20405019b0401018e018c03fc03fa01860181017e03e603dc03da0162015f0492049003c403ba03b803b6013e048500cc03a503a3039f039b0397039503890387038503830381012b037e012901270124047b0479036e036c011d0118035a03580356010b0469033f033d00f800f60328032700eb00e200e00318046000df00dd00da045a04bd030504bc030002fe00d602fc02eb0097009602de02dc02db02d602d30090008e008902cf02cd02cb02c702c202c0008304ad04ac04aa044002b402ae02ad007300720070006f02a8006e006d006402a0029d04a6043a0299005d02970295005c005b0436028c02870050004f04300279027500340030002600210267001e0264000f000e000d025a0498) (by decide +kernel) (by decide +kernel)) (z208Ok.routeTo (v:=(q40xRight.drop 284)) (code:=0x04d7049701fc01fa01ee01ea01dc01da01b704190417041601b20411041001af0495040d040c040a040801a701a304060404040203ff03fe03fd03fb03f903f803f703e703dd03db03d903d80493049103c503bb03b903b703b5048600cd03a603a403a0039c03980396038a03880386038403820380037f037c037b037a04c6047a036f036d036b0368035b03590357035003410340033e0339033804be04640326031f00e103190314045f00de045d0233023202310230030102ff045402fd02ec009802e8022e02dd022d02d702d402d2008f02d1022b02ce022802c802c302c102bf02bc02270443022602b502af043f02ac04a802ab02aa02a902a702a602a302a1022502240223029a029804390296029402930222028d028802850284021d027a0276026f026d0253026b02680266021a025e025d025c02190218) (by decide +kernel) (by decide +kernel))
def z222 : Cubes := (q43xInput.drop 35)
theorem z222Ok : Cover pMiddleTwo .small 1 z222 :=
  (q43xDone.slice (offset:=35) (m:=1) (by decide +kernel)).apply (z208Ok.routeTo (v:=(q43xLeft.drop 35)) (code:=0x01f0) (by decide +kernel) (by decide +kernel)) (z208Ok.routeTo (v:=(q43xRight.drop 35)) (code:=0x0252) (by decide +kernel) (by decide +kernel))
def z223 : Cubes := z209.append 22 z210
theorem z223Ok : Cover pMiddleTwo .small 86 z223 :=
  z209Ok.append z210Ok
def z224 : Cubes := z211.append 57 z212
theorem z224Ok : Cover pMiddleTwo .small 249 z224 :=
  z211Ok.append z212Ok
def z225 : Cubes := z213.append 36 z214
theorem z225Ok : Cover pMiddleTwo .small 87 z225 :=
  z213Ok.append z214Ok
def z226 : Cubes := z215.append 8 z216
theorem z226Ok : Cover pMiddleTwo .small 35 z226 :=
  z215Ok.append z216Ok
def z227 : Cubes := z217.append 2 z218
theorem z227Ok : Cover pMiddleTwo .small 3 z227 :=
  z217Ok.append z218Ok
def z228 : Cubes := z219.append 284 z220
theorem z228Ok : Cover pMiddleTwo .small 460 z228 :=
  z219Ok.append z220Ok
def z229 : Cubes := z221.append 159 z222
theorem z229Ok : Cover pMiddleTwo .small 160 z229 :=
  z221Ok.append z222Ok
def z230 : Cubes := z223.append 86 z224
theorem z230Ok : Cover pMiddleTwo .small 335 z230 :=
  z223Ok.append z224Ok
def z231 : Cubes := z225.append 87 z226
theorem z231Ok : Cover pMiddleTwo .small 122 z231 :=
  z225Ok.append z226Ok
def z232 : Cubes := z227.append 3 z228
theorem z232Ok : Cover pMiddleTwo .small 463 z232 :=
  z227Ok.append z228Ok
def z233 : Cubes := z230.append 335 z231
theorem z233Ok : Cover pMiddleTwo .small 457 z233 :=
  z230Ok.append z231Ok
def z234 : Cubes := z232.append 463 z229
theorem z234Ok : Cover pMiddleTwo .small 623 z234 :=
  z232Ok.append z229Ok
def z235 : Cubes := z233.append 457 z234
theorem z235Ok : Cover pMiddleTwo .small 1080 z235 :=
  z233Ok.append z234Ok
def z236 : Cubes := (q12xInput.drop 64)
theorem z236Ok : Cover pMiddleTwo .small 31 z236 :=
  (q12xDone.slice (a:=64) (m:=31) (by decide +kernel)).cover
def z237 : Cubes := (q19xInput.drop 36)
theorem z237Ok : Cover pMiddleTwo .small 156 z237 :=
  (q19xDone.slice (a:=36) (m:=156) (by decide +kernel)).cover
def z238 : Cubes := (q20xInput.drop 0)
theorem z238Ok : Cover pMiddleTwo .small 62 z238 :=
  (q20xDone.slice (a:=0) (m:=62) (by decide +kernel)).cover
def z239 : Cubes := (q23xInput.drop 191)
theorem z239Ok : Cover pMiddleTwo .small 1 z239 :=
  (q23xDone.slice (a:=191) (m:=1) (by decide +kernel)).cover
def z240 : Cubes := (q24xInput.drop 0)
theorem z240Ok : Cover pMiddleTwo .small 24 z240 :=
  (q24xDone.slice (a:=0) (m:=24) (by decide +kernel)).cover
def z241 : Cubes := (q25xInput.drop 86)
theorem z241Ok : Cover pMiddleTwo .small 6 z241 :=
  (q25xDone.slice (a:=86) (m:=6) (by decide +kernel)).cover
def z242 : Cubes := (q27xInput.drop 126)
theorem z242Ok : Cover pMiddleTwo .small 23 z242 :=
  (q27xDone.slice (a:=126) (m:=23) (by decide +kernel)).cover
def z243 : Cubes := (q29xInput.drop 5)
theorem z243Ok : Cover pMiddleTwo .small 2 z243 :=
  (q29xDone.slice (a:=5) (m:=2) (by decide +kernel)).cover
def z244 : Cubes := (q30xInput.drop 2)
theorem z244Ok : Cover pMiddleTwo .small 1 z244 :=
  (q30xDone.slice (a:=2) (m:=1) (by decide +kernel)).cover
def z245 : Cubes := (q33xInput.drop 464)
theorem z245Ok : Cover pMiddleTwo .small 48 z245 :=
  (q33xDone.slice (offset:=464) (m:=48) (by decide +kernel)).apply (z235Ok.routeTo (v:=(q33xLeft.drop 464)) (code:=0x0305030403a9030301ff03a803a7001b01fd01fc001a00190302030101fb01c201c1001802fd03a602fb01ef03a301ed0011001001be01ba02f301b902ef039d02ee01dc01db01da02ed0006000401ca000201c9039801d001cd01cc01b001ae) (by decide +kernel) (by decide +kernel)) (z235Ok.routeTo (v:=(q33xRight.drop 464)) (code:=0x030b03b103b003af03ae03ad0028002503ac030a0020001f03090308001e01c401c301f802fe02fc03a503a401ee0014001201c001bf01bb03a0000901e202f2039f039e01e1000f000e000d000a000501d901d2039902ec02e902e801b201af) (by decide +kernel) (by decide +kernel))
def z246 : Cubes := (q34xInput.drop 0)
theorem z246Ok : Cover pMiddleTwo .small 219 z246 :=
  (q34xDone.slice (offset:=0) (m:=219) (by decide +kernel)).apply (z235Ok.routeTo (v:=(q34xLeft.drop 0)) (code:=0x016b01660161015f015e015c0157015602e2015401520150014e014c014a014902df0435013b01340132012e01270125012302d502d40120011c02d0011b0114010c03960108010402c5042b01020100041f02bf00f700f600ed00ea00e600e300de040f00da02920383038203810380037f00d700d200d0040800cc00c9019e0371036f027a0406036b040200c500c300be00bc0364026f00b900b701c701c503f600b000ab019a035d035b035903f103f003ef00a6035702520251009f005200500356024f03530351034f03ed03eb034c034a00970096009400920091008e03460344034202450087008500840082007d0340004e007a00770075033a023b023a03e3019003e203e103e00338033703360335023300700334006d006b018f03df006a0067006503dc03db022c03d903d7032e032c032a03d6004a0228004803d4032800630061032602230325005f005b031d03cb021a03ca031a031903c803180317004103c703c603c5021902180040003f003e003d0214005803150211021003c1031203c0030f03be03bc03bb03b903b7020c0036020a00340033020802060030002f03b60204002b030e0026018003ab017d) (by decide +kernel) (by decide +kernel)) (z235Ok.routeTo (v:=(q34xRight.drop 0)) (code:=0x016c016701620160016a015d015801690155016801530151014f014d014b016302e00141013c01350133012f012801260124013e013d0121011d013701360115010d02c80109010502c6042c011f011a042002c000f8010b00ee010300e700e400df041000db02a60390038f038e038d038c00d800d300d1040900cd00ca005503720370036e04070404040300d400c400cf00bd03f8027000cb00b8036301c603f700b100ac005403620361036003f503f403f300a7035e0265026400ad00530051035c0250035403520350034e03ec034d034b025400a50095009300a400a0034703450343008900880086009c0083007e0341004f007b00780076033b0241024003e8004d03e703e6023f033f033e033d033c023e007c023d0079006c004c03e500740068006603dd022f033003da03d8032f032d032b0329004b0229004903d50225006400620327022402220060005c0323022103d303d20321032003d0021f031f004703cf03ce03cd021e00460045004400430042005a00590316021203c4031403130311031003bf03bd020d03ba03b800380037020b0035003c0209020702050057002e002d002c005600270203030d03b2) (by decide +kernel) (by decide +kernel))
def z247 : Cubes := (q37xInput.drop 416)
theorem z247Ok : Cover pMiddleTwo .small 96 z247 :=
  (q37xDone.slice (offset:=416) (m:=96) (by decide +kernel)).apply (z235Ok.routeTo (v:=(q37xLeft.drop 416)) (code:=0x00fb00fa00f400ef00ec00eb00e802a400e100e002950293037e0291028f0287028600d502830376037501c8027f027d019c04050278040003fe03fc02730272027100c100bf00b500b302690268026600ae0262025e025b025a0256025500a300a1009d024d024a024802470246008f008c008a02420195007101930235006e0231022d022a005d0324022003c90216003b0039020f03b30023002101f501f201eb02f701e802f4001301bc000c000b01b70007039c039a01b601b501b301cb) (by decide +kernel) (by decide +kernel)) (z235Ok.routeTo (v:=(q37xRight.drop 416)) (code:=0x00fc02ad00f500f002a802a700e902a500e2029b01a00294019f037d02900288040a00d600c801aa01a703730280027e019d036d036c040103ff03fd03fb03fa03f900c200c000b600b4026a03f2026700af0263025f0199035a025703ee025300a2009e024e0197024903ea03e90090008d008b02430196007201940236006f018e022e022b005e018803d1031b02170215003a03c303b400240022017a01f301ec03a201e903a101e501bd01e001df01b8000801d8039b000301d701b401ce) (by decide +kernel) (by decide +kernel))
def z248 : Cubes := (q38xInput.drop 0)
theorem z248Ok : Cover pMiddleTwo .small 18 z248 :=
  (q38xDone.slice (offset:=0) (m:=18) (by decide +kernel)).apply (z235Ok.routeTo (v:=(q38xLeft.drop 0)) (code:=0x017102e60159014504360142013001180116010e02c90106042e039302c102bd02ba00fd) (by decide +kernel) (by decide +kernel)) (z235Ok.routeTo (v:=(q38xRight.drop 0)) (code:=0x017202e701a1014602e102de0131011902ce010f010a010702c7010100ff02be02bb00fe) (by decide +kernel) (by decide +kernel))
def z249 : Cubes := (q40xInput.drop 443)
theorem z249Ok : Cover pMiddleTwo .small 69 z249 :=
  (q40xDone.slice (offset:=443) (m:=69) (by decide +kernel)).apply (z235Ok.routeTo (v:=(q40xLeft.drop 443)) (code:=0x00c600bb00ba026c00b200a90260025c025900a8009a0355024b009900980080007f0073023c02390237023400690230033303de033203310226032203cc031e031c021b021303c2020e0031002a0029030c020102000306001d001c01f90017030001f601f4001601f0001502f801ea02f602f501e401e301de01dd01d601d501d301d101cf000101b1) (by decide +kernel) (by decide +kernel)) (z235Ok.routeTo (v:=(q40xRight.drop 443)) (code:=0x0274026e026d035f026b00aa0261025d03580258009b0198024c034903480081024403e401920191023803390232018d018c018b018a018902270187021d021c01860185018401830182003203b502020181017f0307017e03aa01fe01fa01f7017c017b02ff01f1017902fa02f9017801e701e60177017602f102f00175017401d4017302eb02ea0000) (by decide +kernel) (by decide +kernel))
def z250 : Cubes := (q41xInput.drop 0)
theorem z250Ok : Cover pMiddleTwo .small 90 z250 :=
  (q41xDone.slice (offset:=0) (m:=90) (by decide +kernel)).apply (z235Ok.routeTo (v:=(q41xLeft.drop 0)) (code:=0x016f016d016402e502e402e30397015a0147014302dd02dc013904340433012c012a02da02d804370432043102d20430042f02cf02cd02cc02cb02ca042d042a042904270425042404230421041e041d02b802b7041c041b041a0419041802b00417041600f902ab02aa02a90415038a02a2038700e50414041304120411029c00dd00dc0299029802970296040e037b028d037800d9040d040c040b028500ce028202810374027b0279027702760367036500c7) (by decide +kernel) (by decide +kernel)) (z235Ok.routeTo (v:=(q41xRight.drop 0)) (code:=0x0170016e016501a501a401a301a2015b014801440140013f013a02db0138012d012b012902d902d7012202d602d302d1011e01170113011201110110039502c402c30428042602c20394042202bc02b90392039102b602b502b402b302b202b102af02ae02ac00f300f200f102a3038b0389038802a102a0029f029e029d03860385029a01ad01ac01ab0384028e037c037a0379028c028b028a02890377028401a901a801a6027c019b036a0369036803660275) (by decide +kernel) (by decide +kernel))
def z251 : Cubes := z236.append 31 z237
theorem z251Ok : Cover pMiddleTwo .small 187 z251 :=
  z236Ok.append z237Ok
def z252 : Cubes := z238.append 62 z239
theorem z252Ok : Cover pMiddleTwo .small 63 z252 :=
  z238Ok.append z239Ok
def z253 : Cubes := z240.append 24 z241
theorem z253Ok : Cover pMiddleTwo .small 30 z253 :=
  z240Ok.append z241Ok
def z254 : Cubes := z242.append 23 z243
theorem z254Ok : Cover pMiddleTwo .small 25 z254 :=
  z242Ok.append z243Ok
def z255 : Cubes := z244.append 1 z245
theorem z255Ok : Cover pMiddleTwo .small 49 z255 :=
  z244Ok.append z245Ok
def z256 : Cubes := z246.append 219 z247
theorem z256Ok : Cover pMiddleTwo .small 315 z256 :=
  z246Ok.append z247Ok
def z257 : Cubes := z248.append 18 z249
theorem z257Ok : Cover pMiddleTwo .small 87 z257 :=
  z248Ok.append z249Ok
def z258 : Cubes := z251.append 187 z252
theorem z258Ok : Cover pMiddleTwo .small 250 z258 :=
  z251Ok.append z252Ok
def z259 : Cubes := z253.append 30 z254
theorem z259Ok : Cover pMiddleTwo .small 55 z259 :=
  z253Ok.append z254Ok
def z260 : Cubes := z255.append 49 z256
theorem z260Ok : Cover pMiddleTwo .small 364 z260 :=
  z255Ok.append z256Ok
def z261 : Cubes := z257.append 87 z250
theorem z261Ok : Cover pMiddleTwo .small 177 z261 :=
  z257Ok.append z250Ok
def z262 : Cubes := z258.append 250 z259
theorem z262Ok : Cover pMiddleTwo .small 305 z262 :=
  z258Ok.append z259Ok
def z263 : Cubes := z260.append 364 z261
theorem z263Ok : Cover pMiddleTwo .small 541 z263 :=
  z260Ok.append z261Ok
def z264 : Cubes := z262.append 305 z263
theorem z264Ok : Cover pMiddleTwo .small 846 z264 :=
  z262Ok.append z263Ok
def z265 : Cubes := (q12xInput.drop 95)
theorem z265Ok : Cover pMiddleTwo .small 23 z265 :=
  (q12xDone.slice (a:=95) (m:=23) (by decide +kernel)).cover
def z266 : Cubes := (q20xInput.drop 62)
theorem z266Ok : Cover pMiddleTwo .small 130 z266 :=
  (q20xDone.slice (a:=62) (m:=130) (by decide +kernel)).cover
def z267 : Cubes := (q21xInput.drop 0)
theorem z267Ok : Cover pMiddleTwo .small 23 z267 :=
  (q21xDone.slice (a:=0) (m:=23) (by decide +kernel)).cover
def z268 : Cubes := (q24xInput.drop 24)
theorem z268Ok : Cover pMiddleTwo .small 21 z268 :=
  (q24xDone.slice (a:=24) (m:=21) (by decide +kernel)).cover
def z269 : Cubes := (q25xInput.drop 92)
theorem z269Ok : Cover pMiddleTwo .small 3 z269 :=
  (q25xDone.slice (a:=92) (m:=3) (by decide +kernel)).cover
def z270 : Cubes := (q27xInput.drop 149)
theorem z270Ok : Cover pMiddleTwo .small 20 z270 :=
  (q27xDone.slice (a:=149) (m:=20) (by decide +kernel)).cover
def z271 : Cubes := (q28xInput.drop 9)
theorem z271Ok : Cover pMiddleTwo .small 2 z271 :=
  (q28xDone.slice (a:=9) (m:=2) (by decide +kernel)).cover
def z272 : Cubes := (q29xInput.drop 7)
theorem z272Ok : Cover pMiddleTwo .small 1 z272 :=
  (q29xDone.slice (a:=7) (m:=1) (by decide +kernel)).cover
def z273 : Cubes := (q34xInput.drop 219)
theorem z273Ok : Cover pMiddleTwo .small 218 z273 :=
  (q34xDone.slice (offset:=219) (m:=218) (by decide +kernel)).apply (z264Ok.routeTo (v:=(q34xLeft.drop 219)) (code:=0x00f700f500f300f100ea00e900e800e700e500e300e100df00d900d500c600c5034c00c000bf00be00bd00bc00bb00ba00b9023b034b00b800b700b602ad00b5034a03490347023402320231023000af00ad00ab00a900a700a300a1009f022b03390338022002a6021d02a5021c00940093009102a30219008e008d008c032f02a00324029c031b0212029a008800860085008302970296020e0080007e0306030503040303028c0203028b00750074007300720071020002ff02fe01ff007001fe006f028202f702f502f30280027e027c01f5027a006c006800660064001d02f101ef006202780060005e001c001b012e0056027002eb02ea026f026e01e2026d026c005400520051026b005002e9004f004d004c01dc01da02e802e502660265004902630047004301c502e301c40040003e0039025f01be010b025d01ae0036003501ad00320031010a02da02d80199002e001a002b019400290027010802d302560018025502540253002302d002ce00160014001f024f02c9001102c802c7001002c601280126015002c20101024d02c000fe02bd000a00080007014601230121000500040245000200010242011a0118) (by decide +kernel) (by decide +kernel)) (z264Ok.routeTo (v:=(q34xRight.drop 219)) (code:=0x00f800f600f400f200ee00ed00ec00eb00e600e400e200e000da00d600d800d700c200d200d100d000cf00ce00cd00cc00cb00ca02ae00c900c800c7034d00c400b400c303480235023300b200b100b000ae00ac00aa00a800a400a200a0009e03430342009d02a8009c02260225009b009a00990224009800970096009502a202150325029d029b008a0211008900870090008f0298020f00820081007f0316031503140313030e020d0294007d007c007b007a0079020b030d030c00780077020a0076028302f802f602f40281027f027d01f6027b006d006900670065001e02f201f0006302790061005f006e028a0289005701ec02f002ef0277027601eb02750274005d0053005a01ea005902ee0058004e005501dd01db026a02e6026701ce004a02640048004401c602e400420041003f003a026201c301ba01c101c0003d003c01bf00330037025c02db02d90030002f002d002c0259002a0028025802d60257001902d502d4002600250252016e001700150020025002cd0013025102cc00120165012a012902c502c3024e02c1000c02bf02be000b00090125024701240122000602b902460003024302b7011b0119) (by decide +kernel) (by decide +kernel))
def z274 : Cubes := (q38xInput.drop 18)
theorem z274Ok : Cover pMiddleTwo .small 120 z274 :=
  (q38xDone.slice (offset:=18) (m:=120) (by decide +kernel)).apply (z264Ok.routeTo (v:=(q38xLeft.drop 18)) (code:=0x00ef00dd00db00d3023c023600a5022e034503440111033f0228033e033c033a0335033403320330009203290327032603220320031e031c03190299008403170311030f020c030a03080291020803070301028d020102fc0288028701fc02f901f7006b006a012d005b01e9027101e501e301d801d701d501d101cf004b004501c201bc01b901b701a901a701a601a4019c01970195019201880186018400240181017f02d1017d017b0177017501730171016c016a0168002102ca0161015f015d015b0158015601540152000d014c014a024a02ba01470144011d00f901420140013a02b50138013701340133011c) (by decide +kernel) (by decide +kernel)) (z264Ok.routeTo (v:=(q38xRight.drop 18)) (code:=0x00f000de00dc00d400c102ac00a6022f022d02ab02aa034002290227033d033b033602a70333033102a4032a029f029e03230321031f031d031a031802100295031203100293030b030902920209028e03020300020202fd011702fb01fd028401f801f401f30114005c010e010d01e601e40269026801d601d201d001cd0046026101bd02de01b801aa01a8025b01a502d70198019602d20189018701850183018201800106017e02cf0178017601740172016d016b01690166016401620160015e015c0159015701550153000e014d014b02bc02bb01480131011e00fa0143014101300139012f02b2013502af0132) (by decide +kernel) (by decide +kernel))
def z275 : Cubes := (q41xInput.drop 90)
theorem z275Ok : Cover pMiddleTwo .small 85 z275 :=
  (q41xDone.slice (offset:=90) (m:=85) (by decide +kernel)).apply (z264Ok.routeTo (v:=(q41xLeft.drop 90)) (code:=0x02390238034602a9034102220337021e021a0217032e032d032c032b0328021302060204028f01fb02fa01f901f101ee01ed012c01e802ed02ec01e001de012b02e701d301cb01c901c702e2003802e102df01bb01b501b301b101af01ab02dd02dc01a2025a019f019d019a01930190018e018c018a017c0179016f002202cb0163000f012702c4014f014e024b02490149014502b801200244013e013c00000240023e02b302b102b0) (by decide +kernel) (by decide +kernel)) (z264Ok.routeTo (v:=(q41xRight.drop 90)) (code:=0x023a00b30237022c022a02230221021f021b02180110010f0216008b02a102140207020502900286028501fa01f2011601150113027301e7027201e101df011201d901d401cc01ca01c8003b0260010c02e0025e01b601b401b201b001ac0034010901a301a101a0019e019b01070191018f018d018b0105017a0170016701040103015a01510102010000ff024c00fd024800fc00fb02b6011f013f013d013b0241023f02b40136023d) (by decide +kernel) (by decide +kernel))
def z276 : Cubes := z265.append 23 z266
theorem z276Ok : Cover pMiddleTwo .small 153 z276 :=
  z265Ok.append z266Ok
def z277 : Cubes := z267.append 23 z268
theorem z277Ok : Cover pMiddleTwo .small 44 z277 :=
  z267Ok.append z268Ok
def z278 : Cubes := z269.append 3 z270
theorem z278Ok : Cover pMiddleTwo .small 23 z278 :=
  z269Ok.append z270Ok
def z279 : Cubes := z271.append 2 z272
theorem z279Ok : Cover pMiddleTwo .small 3 z279 :=
  z271Ok.append z272Ok
def z280 : Cubes := z273.append 218 z274
theorem z280Ok : Cover pMiddleTwo .small 338 z280 :=
  z273Ok.append z274Ok
def z281 : Cubes := z276.append 153 z277
theorem z281Ok : Cover pMiddleTwo .small 197 z281 :=
  z276Ok.append z277Ok
def z282 : Cubes := z278.append 23 z279
theorem z282Ok : Cover pMiddleTwo .small 26 z282 :=
  z278Ok.append z279Ok
def z283 : Cubes := z280.append 338 z275
theorem z283Ok : Cover pMiddleTwo .small 423 z283 :=
  z280Ok.append z275Ok
def z284 : Cubes := z281.append 197 z282
theorem z284Ok : Cover pMiddleTwo .small 223 z284 :=
  z281Ok.append z282Ok
def z285 : Cubes := z284.append 223 z283
theorem z285Ok : Cover pMiddleTwo .small 646 z285 :=
  z284Ok.append z283Ok
def z286 : Cubes := (q12xInput.drop 118)
theorem z286Ok : Cover pMiddleTwo .small 11 z286 :=
  (q12xDone.slice (a:=118) (m:=11) (by decide +kernel)).cover
def z287 : Cubes := (q21xInput.drop 23)
theorem z287Ok : Cover pMiddleTwo .small 99 z287 :=
  (q21xDone.slice (a:=23) (m:=99) (by decide +kernel)).cover
def z288 : Cubes := (q24xInput.drop 45)
theorem z288Ok : Cover pMiddleTwo .small 13 z288 :=
  (q24xDone.slice (a:=45) (m:=13) (by decide +kernel)).cover
def z289 : Cubes := (q25xInput.drop 95)
theorem z289Ok : Cover pMiddleTwo .small 4 z289 :=
  (q25xDone.slice (a:=95) (m:=4) (by decide +kernel)).cover
def z290 : Cubes := (q27xInput.drop 169)
theorem z290Ok : Cover pMiddleTwo .small 16 z290 :=
  (q27xDone.slice (a:=169) (m:=16) (by decide +kernel)).cover
def z291 : Cubes := (q28xInput.drop 11)
theorem z291Ok : Cover pMiddleTwo .small 1 z291 :=
  (q28xDone.slice (a:=11) (m:=1) (by decide +kernel)).cover
def z292 : Cubes := (q29xInput.drop 8)
theorem z292Ok : Cover pMiddleTwo .small 1 z292 :=
  (q29xDone.slice (a:=8) (m:=1) (by decide +kernel)).cover
def z293 : Cubes := (q34xInput.drop 437)
theorem z293Ok : Cover pMiddleTwo .small 75 z293 :=
  (q34xDone.slice (offset:=437) (m:=75) (by decide +kernel)).apply (z285Ok.routeTo (v:=(q34xLeft.drop 437)) (code:=0x0227027f0220021f021e021d00580057027a02780277021902170215021302120055005200500209020802070206004b004a0048020502030200015501fe014a0149026f01480044004200400135003b0015012f003801f30127001300120011003100d7011b02560027002500230022001f000d000c000800d4001700d200f201c7023e00ca000000e300e200b400b300c800de01b9) (by decide +kernel) (by decide +kernel)) (z285Ok.routeTo (v:=(q34xRight.drop 437)) (code:=0x022802810225022402230222005c005b027b0279021b021a0218021602140170016f0053005102110210020f020e004f004e004d020d020c0169016801ff015e015d015c015b00450049004101fc003e0016013f003d01f401f2003500390014003200d901f00260002e0026002400290020000f000e000900d5001800d30242023f01c600cb000100e5023c023b00e400c901bf01ba) (by decide +kernel) (by decide +kernel))
def z294 : Cubes := (q35xInput.drop 0)
theorem z294Ok : Cover pMiddleTwo .small 33 z294 :=
  (q35xDone.slice (offset:=0) (m:=33) (by decide +kernel)).apply (z285Ok.routeTo (v:=(q35xLeft.drop 0)) (code:=0x00ae00aa00a901b700a800a600a2009f009d009c009a009800960092008d008c00890084007e007c00760071022e006c01a8022c0065006401980196028300600229) (by decide +kernel) (by decide +kernel)) (z285Ok.routeTo (v:=(q35xRight.drop 0)) (code:=0x00af00ad00ac01b800ab00a700a500a400c700a3009b00990097009300910090008f008e007f007d00770072022f006d01ab022d006b006a0199019702840061022a) (by decide +kernel) (by decide +kernel))
def z295 : Cubes := (q38xInput.drop 138)
theorem z295Ok : Cover pMiddleTwo .small 128 z295 :=
  (q38xDone.slice (offset:=138) (m:=128) (by decide +kernel)).apply (z285Ok.routeTo (v:=(q38xLeft.drop 138)) (code:=0x00a0009e0094023000870085008101b20080007a01b0007301a601a401a2006801a0019e019c00dd019401920190005f018b005e00dc018701820180017b027c016b020a0274015702040270015601510144004301410140026d01fd00db0269013e01f8013c02670130003a00da012c026501f5012a00360262012301210034003300d8002f025e01ef00bc025c025a011a0119002d0115002a0113011201eb025302510250010f010d01090108024e024d024b01e301e1001d0104010201dd0101010000fe000a01d600d60007000500f90244000300f500d000f400ce00f1024001c800eb01c500cd00e800cc00e601c301c201c00237023301bc023100df) (by decide +kernel) (by decide +kernel)) (z285Ok.routeTo (v:=(q38xRight.drop 138)) (code:=0x00a101b6009501b500880086008201b301b1007b0075007401a701a501a3006901a1019f019d019a019501930191018d018c018a0221018801830181017c0179016c020b0275015800c6027102010152014501430142003f026e00c5026c026a01fa01f9013d02680131012e0266012d012b01f6026401240263026101220120011f00100030011d011c00bd025d025b02590258011801ec002b00bb025501110254025201e80110010e00ba024f01e50107024c01e401e2001e0105010301de024a024800ff000b01d7001900fc0006024500f6000401ca00d1024300cf00b6024100ed00ec023d00ea00e900e70002023900b501c1023801be01bd023200e0) (by decide +kernel) (by decide +kernel))
def z296 : Cubes := (q41xInput.drop 175)
theorem z296Ok : Cover pMiddleTwo .small 87 z296 :=
  (q41xDone.slice (offset:=175) (m:=87) (by decide +kernel)).apply (z285Ok.routeTo (v:=(q41xLeft.drop 175)) (code:=0x008a01b4007801ae006f006e00c401a9006600630285022b018e005d01890280027e0184027d005a017d005902760176017401720056016d00540273016601640162004c015f015902720153014f014d004700460146026b013b013901380136003c013201f70128012501f1025f01ed002c0257002801e901e6010b00210106001c001a024901da01d8024700fd024601d300fa00f701d101cf01cd01cb00f300ef01c9023a02360235023401bb) (by decide +kernel) (by decide +kernel)) (z285Ok.routeTo (v:=(q41xRight.drop 175)) (code:=0x008b0083007901af007001ad01ac01aa0067019b006200c3018f0226028200c201860185021c017f017e017a01780177017501730171016e016a00c101670165016301610160015a020201540150014e014c014b014701fb00c0013a00bf01370134013300be012901260037011e01ee01170116011401ea01e7010c010a01e001df001b01dc01db01d901d501d400b900b800fb00f801d201d001ce01cc00b700f000ee01c400e100b200b100b0) (by decide +kernel) (by decide +kernel))
def z297 : Cubes := z286.append 11 z287
theorem z297Ok : Cover pMiddleTwo .small 110 z297 :=
  z286Ok.append z287Ok
def z298 : Cubes := z288.append 13 z289
theorem z298Ok : Cover pMiddleTwo .small 17 z298 :=
  z288Ok.append z289Ok
def z299 : Cubes := z290.append 16 z291
theorem z299Ok : Cover pMiddleTwo .small 17 z299 :=
  z290Ok.append z291Ok
def z300 : Cubes := z292.append 1 z293
theorem z300Ok : Cover pMiddleTwo .small 76 z300 :=
  z292Ok.append z293Ok
def z301 : Cubes := z294.append 33 z295
theorem z301Ok : Cover pMiddleTwo .small 161 z301 :=
  z294Ok.append z295Ok
def z302 : Cubes := z297.append 110 z298
theorem z302Ok : Cover pMiddleTwo .small 127 z302 :=
  z297Ok.append z298Ok
def z303 : Cubes := z299.append 17 z300
theorem z303Ok : Cover pMiddleTwo .small 93 z303 :=
  z299Ok.append z300Ok
def z304 : Cubes := z301.append 161 z296
theorem z304Ok : Cover pMiddleTwo .small 248 z304 :=
  z301Ok.append z296Ok
def z305 : Cubes := z302.append 127 z303
theorem z305Ok : Cover pMiddleTwo .small 220 z305 :=
  z302Ok.append z303Ok
def z306 : Cubes := z305.append 220 z304
theorem z306Ok : Cover pMiddleTwo .small 468 z306 :=
  z305Ok.append z304Ok
def z307 : Cubes := (q12xInput.drop 129)
theorem z307Ok : Cover pMiddleTwo .small 2 z307 :=
  (q12xDone.slice (a:=129) (m:=2) (by decide +kernel)).cover
def z308 : Cubes := (q21xInput.drop 122)
theorem z308Ok : Cover pMiddleTwo .small 38 z308 :=
  (q21xDone.slice (a:=122) (m:=38) (by decide +kernel)).cover
def z309 : Cubes := (q24xInput.drop 58)
theorem z309Ok : Cover pMiddleTwo .small 13 z309 :=
  (q24xDone.slice (a:=58) (m:=13) (by decide +kernel)).cover
def z310 : Cubes := (q25xInput.drop 99)
theorem z310Ok : Cover pMiddleTwo .small 6 z310 :=
  (q25xDone.slice (a:=99) (m:=6) (by decide +kernel)).cover
def z311 : Cubes := (q27xInput.drop 185)
theorem z311Ok : Cover pMiddleTwo .small 2 z311 :=
  (q27xDone.slice (a:=185) (m:=2) (by decide +kernel)).cover
def z312 : Cubes := (q28xInput.drop 12)
theorem z312Ok : Cover pMiddleTwo .small 1 z312 :=
  (q28xDone.slice (a:=12) (m:=1) (by decide +kernel)).cover
def z313 : Cubes := (q35xInput.drop 33)
theorem z313Ok : Cover pMiddleTwo .small 81 z313 :=
  (q35xDone.slice (offset:=33) (m:=81) (by decide +kernel)).apply (z306Ok.routeTo (v:=(q35xLeft.drop 33)) (code:=0x006d006b00640063005a005900580057005600f7004b00f200f00049017a00ef017900480047004601d001cf01cd003e003d01c501c10038015d01b8015c00330032002f01ae01aa01a90028002601450144014100ae000a013e013d001d00ab001c001b013b001a008d01310130012f012e001300030002019500a3001200010011008a0089000e0072011b011a000b00840083006e00810098017f017e00ff017d) (by decide +kernel) (by decide +kernel)) (z306Ok.routeTo (v:=(q35xRight.drop 33)) (code:=0x007e006c00660065007b005f005e005d005c005b005300f60050004f017c00f5017b004e004d004c01d2017600400042004101c601620039016101bf015e00370079003001b501b101b0002d002b01a8014d019e00b400b3014800b2002200b1002100200146001f008e019d013a0139013800a400070006019900a7001500050014008c008b0010012701940120000c00000086009d0082010501810104010000fe) (by decide +kernel) (by decide +kernel))
def z314 : Cubes := (q38xInput.drop 266)
theorem z314Ok : Cover pMiddleTwo .small 66 z314 :=
  (q38xDone.slice (offset:=266) (m:=66) (by decide +kernel)).apply (z306Ok.routeTo (v:=(q38xLeft.drop 266)) (code:=0x007d006800f8005400ee0174004300e900e6003f00e3016b008f00df00de00db00da01c300d6007a00d500d201bd00ce01ba00ca003400c800c601b3002c0077015701ac00bb00b901520027015100ac0009001700a8019800a60196012500a1011e01920191018f00a0018d011501870185009c0182009a008000960095007f009200fd) (by decide +kernel) (by decide +kernel)) (z306Ok.routeTo (v:=(q38xRight.drop 266)) (code:=0x006a006900f9005500450175004400ea01ce00e500e4016c016900e001c900dc01c400d900d701c001be00d300d100cf01bb01b7003501b600c701b400c2007801af01ad00bc00ba00b700b6002500ad0019019b019a012d01280197012600a2011f0193011c01900119018e0116018801860184010c009b009900970103009300900091) (by decide +kernel) (by decide +kernel))
def z315 : Cubes := (q41xInput.drop 262)
theorem z315Ok : Cover pMiddleTwo .small 87 z315 :=
  (q41xDone.slice (offset:=262) (m:=87) (by decide +kernel)).apply (z306Ok.routeTo (v:=(q41xLeft.drop 262)) (code:=0x007c0061006000fa005100f300f101d3017800eb01d1017200e701cc016f016d00e2003b01ca0168016600dd003a016301c2015f003601bc01b900cb0031015a01b200c4002e00c100c0015600be015501ab00b800290150014e014c014a01a601a401a301a2002301a1014201a0019f013f001e00aa0136019c013401320008012b012900040123012100880087011d0118009f0085018c018a018901120110010e0183010a0108010601010180) (by decide +kernel) (by decide +kernel)) (z306Ok.routeTo (v:=(q41xRight.drop 262)) (code:=0x0067006200fc00fb005200f4004a00ed00ec0177017300e80171003c0170016e01cb00e1016a01c8016701c70165016400d8016000d400d000cd00cc00c9015b00c5015900c3002a0158007600bf007500bd015401530024014f0074014b01a701a500b5014901470073014300b000af0140013c0018013700a9013501330016012c012a00a501240122000f000d007100700117009e006f018b011401130111010f010d010b0109010701020094) (by decide +kernel) (by decide +kernel))
def z316 : Cubes := z307.append 2 z308
theorem z316Ok : Cover pMiddleTwo .small 40 z316 :=
  z307Ok.append z308Ok
def z317 : Cubes := z309.append 13 z310
theorem z317Ok : Cover pMiddleTwo .small 19 z317 :=
  z309Ok.append z310Ok
def z318 : Cubes := z311.append 2 z312
theorem z318Ok : Cover pMiddleTwo .small 3 z318 :=
  z311Ok.append z312Ok
def z319 : Cubes := z313.append 81 z314
theorem z319Ok : Cover pMiddleTwo .small 147 z319 :=
  z313Ok.append z314Ok
def z320 : Cubes := z316.append 40 z317
theorem z320Ok : Cover pMiddleTwo .small 59 z320 :=
  z316Ok.append z317Ok
def z321 : Cubes := z318.append 3 z319
theorem z321Ok : Cover pMiddleTwo .small 150 z321 :=
  z318Ok.append z319Ok
def z322 : Cubes := z320.append 59 z321
theorem z322Ok : Cover pMiddleTwo .small 209 z322 :=
  z320Ok.append z321Ok
def z323 : Cubes := z322.append 209 z315
theorem z323Ok : Cover pMiddleTwo .small 296 z323 :=
  z322Ok.append z315Ok
def z324 : Cubes := (q21xInput.drop 160)
theorem z324Ok : Cover pMiddleTwo .small 16 z324 :=
  (q21xDone.slice (a:=160) (m:=16) (by decide +kernel)).cover
def z325 : Cubes := (q24xInput.drop 71)
theorem z325Ok : Cover pMiddleTwo .small 7 z325 :=
  (q24xDone.slice (a:=71) (m:=7) (by decide +kernel)).cover
def z326 : Cubes := (q25xInput.drop 105)
theorem z326Ok : Cover pMiddleTwo .small 33 z326 :=
  (q25xDone.slice (a:=105) (m:=33) (by decide +kernel)).cover
def z327 : Cubes := (q28xInput.drop 13)
theorem z327Ok : Cover pMiddleTwo .small 4 z327 :=
  (q28xDone.slice (a:=13) (m:=4) (by decide +kernel)).cover
def z328 : Cubes := (q35xInput.drop 114)
theorem z328Ok : Cover pMiddleTwo .small 63 z328 :=
  (q35xDone.slice (offset:=114) (m:=63) (by decide +kernel)).apply (z323Ok.routeTo (v:=(q35xLeft.drop 114)) (code:=0x0026002300220037001700140010012100c9011d011c011b00c8007800c7000900c300c201140113011200080111000700c1011000bb00ba010c00b700b60109000300b0010200ff00fe00fd00ab00f100f0006500ef00ee00e700e600a400e5005500e0009e009d009c00df009b00de003c002b002a009700d6009600d5) (by decide +kernel) (by decide +kernel)) (z323Ok.routeTo (v:=(q35xRight.drop 114)) (code:=0x0027002500240039001a00160015012300cc0120011f011e00cb000c00ca000a011a00c6011901180117000b0116003400c5011500c000bf010f00bc0073010d0004010800b501070106010500b200f800f700f600f500f400ea00e900a700e8005800a200e400e300a100a0009f00e2000000dc009a00db00da009900d9) (by decide +kernel) (by decide +kernel))
def z329 : Cubes := (q38xInput.drop 332)
theorem z329Ok : Cover pMiddleTwo .small 45 z329 :=
  (q38xDone.slice (offset:=332) (m:=45) (by decide +kernel)).apply (z323Ok.routeTo (v:=(q38xLeft.drop 332)) (code:=0x002000d0001f001d01270019012500ce001200cd0076003d0005010a00700002010300b1006c00ae00ac00aa00fb002f0066006300a9005e00a8005a00eb0059005600530051004f0001004a0048003b0094009300410091003f) (by decide +kernel) (by decide +kernel)) (z323Ok.routeTo (v:=(q38xRight.drop 332)) (code:=0x0021008d0038001e00cf00360126012400850011007700750006010b0071006d010400310101006b0069006800fc0030006700640060005f005b00ed00ec00a60057005400520050004c002c0049004300d3004200d100400090) (by decide +kernel) (by decide +kernel))
def z330 : Cubes := (q41xInput.drop 349)
theorem z330Ok : Cover pMiddleTwo .small 40 z330 :=
  (q41xDone.slice (offset:=349) (m:=40) (by decide +kernel)).apply (z323Ok.routeTo (v:=(q41xLeft.drop 349)) (code:=0x003a001b0018008b008900880086012200830081007f007d000e000d00790033010e00bd007200b8006e00b300af006a00f900f20061005c00a500a3004d00e100dd004500d800d700d400d2003e008f) (by decide +kernel) (by decide +kernel)) (z323Ok.routeTo (v:=(q41xRight.drop 349)) (code:=0x008e001c0035008c008a00130087000f008400820080007e007c007b007a00c400be0074003200b9006f00b4010000ad00fa00f30062005d002e002d004e004b00470046009800440095009200290028) (by decide +kernel) (by decide +kernel))
def z331 : Cubes := z324.append 16 z325
theorem z331Ok : Cover pMiddleTwo .small 23 z331 :=
  z324Ok.append z325Ok
def z332 : Cubes := z326.append 33 z327
theorem z332Ok : Cover pMiddleTwo .small 37 z332 :=
  z326Ok.append z327Ok
def z333 : Cubes := z328.append 63 z329
theorem z333Ok : Cover pMiddleTwo .small 108 z333 :=
  z328Ok.append z329Ok
def z334 : Cubes := z331.append 23 z332
theorem z334Ok : Cover pMiddleTwo .small 60 z334 :=
  z331Ok.append z332Ok
def z335 : Cubes := z333.append 108 z330
theorem z335Ok : Cover pMiddleTwo .small 148 z335 :=
  z333Ok.append z330Ok
def z336 : Cubes := z334.append 60 z335
theorem z336Ok : Cover pMiddleTwo .small 208 z336 :=
  z334Ok.append z335Ok
def z337 : Cubes := (q21xInput.drop 176)
theorem z337Ok : Cover pMiddleTwo .small 2 z337 :=
  (q21xDone.slice (a:=176) (m:=2) (by decide +kernel)).cover
def z338 : Cubes := (q24xInput.drop 78)
theorem z338Ok : Cover pMiddleTwo .small 4 z338 :=
  (q24xDone.slice (a:=78) (m:=4) (by decide +kernel)).cover
def z339 : Cubes := (q25xInput.drop 138)
theorem z339Ok : Cover pMiddleTwo .small 11 z339 :=
  (q25xDone.slice (a:=138) (m:=11) (by decide +kernel)).cover
def z340 : Cubes := (q28xInput.drop 17)
theorem z340Ok : Cover pMiddleTwo .small 15 z340 :=
  (q28xDone.slice (a:=17) (m:=15) (by decide +kernel)).cover
def z341 : Cubes := (q35xInput.drop 177)
theorem z341Ok : Cover pMiddleTwo .small 22 z341 :=
  (q35xDone.slice (offset:=177) (m:=22) (by decide +kernel)).apply (z336Ok.routeTo (v:=(q35xLeft.drop 177)) (code:=0x000e000a0009000500720071006d0002006b009c00bc009a009800b9009100b600b300b200af001300a900a8) (by decide +kernel) (by decide +kernel)) (z336Ok.routeTo (v:=(q35xRight.drop 177)) (code:=0x000f001c001b000600c800c700380003000100c000bf00be000000ba009700b70089008800b00041007d007c) (by decide +kernel) (by decide +kernel))
def z342 : Cubes := (q38xInput.drop 377)
theorem z342Ok : Cover pMiddleTwo .small 52 z342 :=
  (q38xDone.slice (offset:=377) (m:=52) (by decide +kernel)).apply (z336Ok.routeTo (v:=(q38xLeft.drop 377)) (code:=0x0036003400320030002e002c002a0028002600240022000c001d00cf007900a7003b00a500ce003a000700a200cc0039000400cb00c900c400c2006e006900160060005e00940056009300920052008e00b5008d004d0086008400830049004700420080003e00aa) (by decide +kernel) (by decide +kernel)) (z336Ok.routeTo (v:=(q38xRight.drop 377)) (code:=0x0037003500330031002f002d002b0029002700250023001e000b007a0019007800a6001800a400a30077001700cd00a10076007500ca00c500c300c1006a009b00bd005f005700b800550054005300510050004f004e004a008500b10082004800ae00ac003f007e) (by decide +kernel) (by decide +kernel))
def z343 : Cubes := (q41xInput.drop 389)
theorem z343Ok : Cover pMiddleTwo .small 30 z343 :=
  (q41xDone.slice (offset:=389) (m:=30) (by decide +kernel)).apply (z336Ok.routeTo (v:=(q41xLeft.drop 389)) (code:=0x0020000d0008009f007400c6006f009d0067006500630061005d00bb005a00590095008f00b4008a0087004b00460045004300ad003c00ab007f007b) (by decide +kernel) (by decide +kernel)) (z336Ok.routeTo (v:=(q41xRight.drop 389)) (code:=0x0021001f001a00a0009e00730070006c00680066006400620099005c005b009600580090008c008b0015004c0081001400440040003d001200110010) (by decide +kernel) (by decide +kernel))
def z344 : Cubes := z337.append 2 z338
theorem z344Ok : Cover pMiddleTwo .small 6 z344 :=
  z337Ok.append z338Ok
def z345 : Cubes := z339.append 11 z340
theorem z345Ok : Cover pMiddleTwo .small 26 z345 :=
  z339Ok.append z340Ok
def z346 : Cubes := z341.append 22 z342
theorem z346Ok : Cover pMiddleTwo .small 74 z346 :=
  z341Ok.append z342Ok
def z347 : Cubes := z344.append 6 z345
theorem z347Ok : Cover pMiddleTwo .small 32 z347 :=
  z344Ok.append z345Ok
def z348 : Cubes := z346.append 74 z343
theorem z348Ok : Cover pMiddleTwo .small 104 z348 :=
  z346Ok.append z343Ok
def z349 : Cubes := z347.append 32 z348
theorem z349Ok : Cover pMiddleTwo .small 136 z349 :=
  z347Ok.append z348Ok
def z350 : Cubes := (q21xInput.drop 178)
theorem z350Ok : Cover pMiddleTwo .small 4 z350 :=
  (q21xDone.slice (a:=178) (m:=4) (by decide +kernel)).cover
def z351 : Cubes := (q24xInput.drop 82)
theorem z351Ok : Cover pMiddleTwo .small 2 z351 :=
  (q24xDone.slice (a:=82) (m:=2) (by decide +kernel)).cover
def z352 : Cubes := (q25xInput.drop 149)
theorem z352Ok : Cover pMiddleTwo .small 43 z352 :=
  (q25xDone.slice (a:=149) (m:=43) (by decide +kernel)).cover
def z353 : Cubes := (q26xInput.drop 0)
theorem z353Ok : Cover pMiddleTwo .small 13 z353 :=
  (q26xDone.slice (a:=0) (m:=13) (by decide +kernel)).cover
def z354 : Cubes := (q35xInput.drop 199)
theorem z354Ok : Cover pMiddleTwo .small 8 z354 :=
  (q35xDone.slice (offset:=199) (m:=8) (by decide +kernel)).apply (z349Ok.routeTo (v:=(q35xLeft.drop 199)) (code:=0x000e000100830081004a006c006b006a) (by decide +kernel) (by decide +kernel)) (z349Ok.routeTo (v:=(q35xRight.drop 199)) (code:=0x0010000f00510082002d006e00380036) (by decide +kernel) (by decide +kernel))
def z355 : Cubes := (q38xInput.drop 429)
theorem z355Ok : Cover pMiddleTwo .small 41 z355 :=
  (q38xDone.slice (offset:=429) (m:=41) (by decide +kernel)).apply (z349Ok.routeTo (v:=(q38xLeft.drop 429)) (code:=0x001f001e001d001c001b001a00190018001700160015000c0009005e00140034008500130005001200110030002f002e007f007d002c0048002a002900770047004500260042004000740025003e00390020) (by decide +kernel) (by decide +kernel)) (z349Ok.routeTo (v:=(q38xRight.drop 429)) (code:=0x0069006800670066006500640063006200610060005f000d000a0008005d00070033005c00550084004e0031004c0080004b007e007c0049002b007900780028004600760043004100750073002400230021) (by decide +kernel) (by decide +kernel))
def z356 : Cubes := (q41xInput.drop 419)
theorem z356Ok : Cover pMiddleTwo .small 19 z356 :=
  (q41xDone.slice (offset:=419) (m:=19) (by decide +kernel)).apply (z349Ok.routeTo (v:=(q41xLeft.drop 419)) (code:=0x00350086005a00060057000000530032004f0004007a00270072003c003b0071006f0037006d) (by decide +kernel) (by decide +kernel)) (z349Ok.routeTo (v:=(q41xRight.drop 419)) (code:=0x000b0087005b005900580056005400520050004d007b0044003f003d0003003a007000020022) (by decide +kernel) (by decide +kernel))
def z357 : Cubes := z350.append 4 z351
theorem z357Ok : Cover pMiddleTwo .small 6 z357 :=
  z350Ok.append z351Ok
def z358 : Cubes := z352.append 43 z353
theorem z358Ok : Cover pMiddleTwo .small 56 z358 :=
  z352Ok.append z353Ok
def z359 : Cubes := z354.append 8 z355
theorem z359Ok : Cover pMiddleTwo .small 49 z359 :=
  z354Ok.append z355Ok
def z360 : Cubes := z357.append 6 z358
theorem z360Ok : Cover pMiddleTwo .small 62 z360 :=
  z357Ok.append z358Ok
def z361 : Cubes := z359.append 49 z356
theorem z361Ok : Cover pMiddleTwo .small 68 z361 :=
  z359Ok.append z356Ok
def z362 : Cubes := z360.append 62 z361
theorem z362Ok : Cover pMiddleTwo .small 130 z362 :=
  z360Ok.append z361Ok
def z363 : Cubes := (q21xInput.drop 182)
theorem z363Ok : Cover pMiddleTwo .small 1 z363 :=
  (q21xDone.slice (a:=182) (m:=1) (by decide +kernel)).cover
def z364 : Cubes := (q24xInput.drop 84)
theorem z364Ok : Cover pMiddleTwo .small 3 z364 :=
  (q24xDone.slice (a:=84) (m:=3) (by decide +kernel)).cover
def z365 : Cubes := (q26xInput.drop 13)
theorem z365Ok : Cover pMiddleTwo .small 11 z365 :=
  (q26xDone.slice (a:=13) (m:=11) (by decide +kernel)).cover
def z366 : Cubes := (q35xInput.drop 207)
theorem z366Ok : Cover pMiddleTwo .small 2 z366 :=
  (q35xDone.slice (offset:=207) (m:=2) (by decide +kernel)).apply (z362Ok.routeTo (v:=(q35xLeft.drop 207)) (code:=0x00020058) (by decide +kernel) (by decide +kernel)) (z362Ok.routeTo (v:=(q35xRight.drop 207)) (code:=0x0003005a) (by decide +kernel) (by decide +kernel))
def z367 : Cubes := (q38xInput.drop 470)
theorem z367Ok : Cover pMiddleTwo .small 25 z367 :=
  (q38xDone.slice (offset:=470) (m:=25) (by decide +kernel)).apply (z362Ok.routeTo (v:=(q38xLeft.drop 470)) (code:=0x003c00370032002d00280023001e00190014000f000a007e007c007a005b0004004200520051004f004c0047006f003f0046) (by decide +kernel) (by decide +kernel)) (z362Ok.routeTo (v:=(q38xRight.drop 470)) (code:=0x003d00380033002e00290024001f001a00150010000b007f007d007b007900780059005300770050004d007100700040003e) (by decide +kernel) (by decide +kernel))
def z368 : Cubes := (q41xInput.drop 438)
theorem z368Ok : Cover pMiddleTwo .small 38 z368 :=
  (q41xDone.slice (offset:=438) (m:=38) (by decide +kernel)).apply (z362Ok.routeTo (v:=(q41xLeft.drop 438)) (code:=0x003a006e0035006d0030006c002b006b0026006a00210069001c00680017006700120066000d0065004500640081000800610007005e0006000100050000005500410076004a007500740072) (by decide +kernel) (by decide +kernel)) (z362Ok.routeTo (v:=(q41xRight.drop 438)) (code:=0x003b0039003600340031002f002c002a0027002500220020001d001b0018001600130011000e000c000900440063008000620060005f005d005c0043005700560054004e004b004900480073) (by decide +kernel) (by decide +kernel))
def z369 : Cubes := z363.append 1 z364
theorem z369Ok : Cover pMiddleTwo .small 4 z369 :=
  z363Ok.append z364Ok
def z370 : Cubes := z365.append 11 z366
theorem z370Ok : Cover pMiddleTwo .small 13 z370 :=
  z365Ok.append z366Ok
def z371 : Cubes := z367.append 25 z368
theorem z371Ok : Cover pMiddleTwo .small 63 z371 :=
  z367Ok.append z368Ok
def z372 : Cubes := z369.append 4 z370
theorem z372Ok : Cover pMiddleTwo .small 17 z372 :=
  z369Ok.append z370Ok
def z373 : Cubes := z372.append 17 z371
theorem z373Ok : Cover pMiddleTwo .small 80 z373 :=
  z372Ok.append z371Ok
def z374 : Cubes := (q21xInput.drop 183)
theorem z374Ok : Cover pMiddleTwo .small 1 z374 :=
  (q21xDone.slice (a:=183) (m:=1) (by decide +kernel)).cover
def z375 : Cubes := (q26xInput.drop 24)
theorem z375Ok : Cover pMiddleTwo .small 1 z375 :=
  (q26xDone.slice (a:=24) (m:=1) (by decide +kernel)).cover
def z376 : Cubes := (q35xInput.drop 209)
theorem z376Ok : Cover pMiddleTwo .small 8 z376 :=
  (q35xDone.slice (offset:=209) (m:=8) (by decide +kernel)).apply (z373Ok.routeTo (v:=(q35xLeft.drop 209)) (code:=0x0010001d001b00310015002d002a0014) (by decide +kernel) (by decide +kernel)) (z373Ok.routeTo (v:=(q35xRight.drop 209)) (code:=0x0000001e001c001a0016002e002c002b) (by decide +kernel) (by decide +kernel))
def z377 : Cubes := (q38xInput.drop 495)
theorem z377Ok : Cover pMiddleTwo .small 7 z377 :=
  (q38xDone.slice (offset:=495) (m:=7) (by decide +kernel)).apply (z373Ok.routeTo (v:=(q38xLeft.drop 495)) (code:=0x0038003600340002000f002f0012) (by decide +kernel) (by decide +kernel)) (z373Ok.routeTo (v:=(q38xRight.drop 495)) (code:=0x0039003700350032001900300013) (by decide +kernel) (by decide +kernel))
def z378 : Cubes := (q41xInput.drop 476)
theorem z378Ok : Cover pMiddleTwo .small 25 z378 :=
  (q41xDone.slice (offset:=476) (m:=25) (by decide +kernel)).apply (z373Ok.routeTo (v:=(q41xLeft.drop 476)) (code:=0x004f000e004d000d004b000c0049000b0047000a004500090043000800410007003f0006003d0005003b0004000300170011) (by decide +kernel) (by decide +kernel)) (z373Ok.routeTo (v:=(q41xRight.drop 476)) (code:=0x0029004e0028004c0027004a00260048002500460024004400230042002200400021003e0020003c001f003a003300180001) (by decide +kernel) (by decide +kernel))
def z379 : Cubes := z374.append 1 z375
theorem z379Ok : Cover pMiddleTwo .small 2 z379 :=
  z374Ok.append z375Ok
def z380 : Cubes := z376.append 8 z377
theorem z380Ok : Cover pMiddleTwo .small 15 z380 :=
  z376Ok.append z377Ok
def z381 : Cubes := z379.append 2 z380
theorem z381Ok : Cover pMiddleTwo .small 17 z381 :=
  z379Ok.append z380Ok
def z382 : Cubes := z381.append 17 z378
theorem z382Ok : Cover pMiddleTwo .small 42 z382 :=
  z381Ok.append z378Ok
def z383 : Cubes := (q26xInput.drop 25)
theorem z383Ok : Cover pMiddleTwo .small 11 z383 :=
  (q26xDone.slice (a:=25) (m:=11) (by decide +kernel)).cover
def z384 : Cubes := (q35xInput.drop 217)
theorem z384Ok : Cover pMiddleTwo .small 6 z384 :=
  (q35xDone.slice (offset:=217) (m:=6) (by decide +kernel)).apply (z382Ok.routeTo (v:=(q35xLeft.drop 217)) (code:=0x000f00000008001300120011) (by decide +kernel) (by decide +kernel)) (z382Ok.routeTo (v:=(q35xRight.drop 217)) (code:=0x00100001000e0009000b000a) (by decide +kernel) (by decide +kernel))
def z385 : Cubes := (q38xInput.drop 502)
theorem z385Ok : Cover pMiddleTwo .small 10 z385 :=
  (q38xDone.slice (offset:=502) (m:=10) (by decide +kernel)).apply (z382Ok.routeTo (v:=(q38xLeft.drop 502)) (code:=0x002400220020001e001c001a0018001600140002) (by decide +kernel) (by decide +kernel)) (z382Ok.routeTo (v:=(q38xRight.drop 502)) (code:=0x002500230021001f001d001b0019001700150003) (by decide +kernel) (by decide +kernel))
def z386 : Cubes := q39xInput
theorem z386Ok : Cover pMiddleTwo .small 2 z386 :=
  q39xDone.apply (z382Ok.routeTo (v:=q39xLeft) (code:=0x00280026) (by decide +kernel) (by decide +kernel)) (z382Ok.routeTo (v:=q39xRight) (code:=0x00290027) (by decide +kernel) (by decide +kernel))
def z387 : Cubes := (q41xInput.drop 501)
theorem z387Ok : Cover pMiddleTwo .small 3 z387 :=
  (q41xDone.slice (offset:=501) (m:=3) (by decide +kernel)).apply (z382Ok.routeTo (v:=(q41xLeft.drop 501)) (code:=0x000d00060004) (by decide +kernel) (by decide +kernel)) (z382Ok.routeTo (v:=(q41xRight.drop 501)) (code:=0x0007000c0005) (by decide +kernel) (by decide +kernel))
def z388 : Cubes := z383.append 11 z384
theorem z388Ok : Cover pMiddleTwo .small 17 z388 :=
  z383Ok.append z384Ok
def z389 : Cubes := z385.append 10 z386
theorem z389Ok : Cover pMiddleTwo .small 12 z389 :=
  z385Ok.append z386Ok
def z390 : Cubes := z388.append 17 z389
theorem z390Ok : Cover pMiddleTwo .small 29 z390 :=
  z388Ok.append z389Ok
def z391 : Cubes := z390.append 29 z387
theorem z391Ok : Cover pMiddleTwo .small 32 z391 :=
  z390Ok.append z387Ok
def z392 : Cubes := (q35xInput.drop 223)
theorem z392Ok : Cover pMiddleTwo .small 3 z392 :=
  (q35xDone.slice (offset:=223) (m:=3) (by decide +kernel)).apply (z391Ok.routeTo (v:=(q35xLeft.drop 223)) (code:=0x001e001d000b) (by decide +kernel) (by decide +kernel)) (z391Ok.routeTo (v:=(q35xRight.drop 223)) (code:=0x001f000c0011) (by decide +kernel) (by decide +kernel))
def z393 : Cubes := (q41xInput.drop 504)
theorem z393Ok : Cover pMiddleTwo .small 8 z393 :=
  (q41xDone.slice (offset:=504) (m:=8) (by decide +kernel)).apply (z391Ok.routeTo (v:=(q41xLeft.drop 504)) (code:=0x000500040003000200010000000f000d) (by decide +kernel) (by decide +kernel)) (z391Ok.routeTo (v:=(q41xRight.drop 504)) (code:=0x0017001600150014001300120010000e) (by decide +kernel) (by decide +kernel))
def z394 : Cubes := q42xInput
theorem z394Ok : Cover pMiddleTwo .small 5 z394 :=
  q42xDone.apply (z391Ok.routeTo (v:=q42xLeft) (code:=0x000a0009000800070006) (by decide +kernel) (by decide +kernel)) (z391Ok.routeTo (v:=q42xRight) (code:=0x001c001b001a00190018) (by decide +kernel) (by decide +kernel))
def z395 : Cubes := z392.append 3 z393
theorem z395Ok : Cover pMiddleTwo .small 11 z395 :=
  z392Ok.append z393Ok
def z396 : Cubes := z395.append 11 z394
theorem z396Ok : Cover pMiddleTwo .small 16 z396 :=
  z395Ok.append z394Ok
def z397 : Cubes := (q35xInput.drop 226)
theorem z397Ok : Cover pMiddleTwo .small 8 z397 :=
  (q35xDone.slice (offset:=226) (m:=8) (by decide +kernel)).apply (z396Ok.routeTo (v:=(q35xLeft.drop 226)) (code:=0x000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z396Ok.routeTo (v:=(q35xRight.drop 226)) (code:=0x000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z398 : Cubes := (q35xInput.drop 234)
theorem z398Ok : Cover pMiddleTwo .small 4 z398 :=
  (q35xDone.slice (offset:=234) (m:=4) (by decide +kernel)).apply (z397Ok.routeTo (v:=(q35xLeft.drop 234)) (code:=0x0006000400020000) (by decide +kernel) (by decide +kernel)) (z397Ok.routeTo (v:=(q35xRight.drop 234)) (code:=0x0007000500030001) (by decide +kernel) (by decide +kernel))
def z399 : Cubes := (q35xInput.drop 238)
theorem z399Ok : Cover pMiddleTwo .small 2 z399 :=
  (q35xDone.slice (offset:=238) (m:=2) (by decide +kernel)).apply (z398Ok.routeTo (v:=(q35xLeft.drop 238)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z398Ok.routeTo (v:=(q35xRight.drop 238)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z400 : Cubes := (q35xInput.drop 240)
theorem z400Ok : Cover pMiddleTwo .small 1 z400 :=
  (q35xDone.slice (offset:=240) (m:=1) (by decide +kernel)).apply (z399Ok.routeTo (v:=(q35xLeft.drop 240)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z399Ok.routeTo (v:=(q35xRight.drop 240)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
theorem complete : Certified pMiddleTwo .small (start pMiddleTwo .small) :=
  z400Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenTwoSmall
