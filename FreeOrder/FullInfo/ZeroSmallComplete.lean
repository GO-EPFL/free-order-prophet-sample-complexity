import FreeOrder.FullInfo.ZeroSmall.B0001
import FreeOrder.FullInfo.ZeroSmall.B0002
import FreeOrder.FullInfo.ZeroSmall.B0003
import FreeOrder.FullInfo.ZeroSmall.B0004
import FreeOrder.FullInfo.ZeroSmall.B0005
import FreeOrder.FullInfo.ZeroSmall.B0006
import FreeOrder.FullInfo.ZeroSmall.B0007
import FreeOrder.FullInfo.ZeroSmall.B0008
import FreeOrder.FullInfo.ZeroSmall.B0009
import FreeOrder.FullInfo.ZeroSmall.B0010
import FreeOrder.FullInfo.ZeroSmall.B0011
import FreeOrder.FullInfo.ZeroSmall.B0012
import FreeOrder.FullInfo.ZeroSmall.B0013
import FreeOrder.FullInfo.ZeroSmall.B0014
import FreeOrder.FullInfo.ZeroSmall.B0015
import FreeOrder.FullInfo.ZeroSmall.B0016
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenZeroSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q8xInput.drop 0)
theorem z1Ok : Cover pMiddleZero .small 2 z1 :=
  (q8xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z2 : Cubes := (q1xInput.drop 0)
theorem z2Ok : Cover pMiddleZero .small 2 z2 :=
  (q1xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z3 : Cubes := (q8xInput.drop 2)
theorem z3Ok : Cover pMiddleZero .small 1 z3 :=
  (q8xDone.slice (a:=2) (m:=1) (by decide +kernel)).cover
def z4 : Cubes := (q14xInput.drop 0)
theorem z4Ok : Cover pMiddleZero .small 1 z4 :=
  (q14xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z1Ok.routeTo (v:=(q14xLeft.drop 0)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z1Ok.routeTo (v:=(q14xRight.drop 0)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
def z5 : Cubes := z2.append 2 z3
theorem z5Ok : Cover pMiddleZero .small 3 z5 :=
  z2Ok.append z3Ok
def z6 : Cubes := z5.append 3 z4
theorem z6Ok : Cover pMiddleZero .small 4 z6 :=
  z5Ok.append z4Ok
def z7 : Cubes := (q1xInput.drop 2)
theorem z7Ok : Cover pMiddleZero .small 32 z7 :=
  (q1xDone.slice (a:=2) (m:=32) (by decide +kernel)).cover
def z8 : Cubes := (q9xInput.drop 0)
theorem z8Ok : Cover pMiddleZero .small 2 z8 :=
  (q9xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z9 : Cubes := (q12xInput.drop 0)
theorem z9Ok : Cover pMiddleZero .small 2 z9 :=
  (q12xDone.slice (offset:=0) (m:=2) (by decide +kernel)).apply (z6Ok.routeTo (v:=(q12xLeft.drop 0)) (code:=0x00000003) (by decide +kernel) (by decide +kernel)) (z6Ok.routeTo (v:=(q12xRight.drop 0)) (code:=0x00010002) (by decide +kernel) (by decide +kernel))
def z10 : Cubes := z7.append 32 z8
theorem z10Ok : Cover pMiddleZero .small 34 z10 :=
  z7Ok.append z8Ok
def z11 : Cubes := z10.append 34 z9
theorem z11Ok : Cover pMiddleZero .small 36 z11 :=
  z10Ok.append z9Ok
def z12 : Cubes := (q1xInput.drop 34)
theorem z12Ok : Cover pMiddleZero .small 64 z12 :=
  (q1xDone.slice (a:=34) (m:=64) (by decide +kernel)).cover
def z13 : Cubes := (q9xInput.drop 2)
theorem z13Ok : Cover pMiddleZero .small 6 z13 :=
  (q9xDone.slice (a:=2) (m:=6) (by decide +kernel)).cover
def z14 : Cubes := (q12xInput.drop 2)
theorem z14Ok : Cover pMiddleZero .small 11 z14 :=
  (q12xDone.slice (offset:=2) (m:=11) (by decide +kernel)).apply (z11Ok.routeTo (v:=(q12xLeft.drop 2)) (code:=0x001e001c001800160011000f000d000b000700030000) (by decide +kernel) (by decide +kernel)) (z11Ok.routeTo (v:=(q12xRight.drop 2)) (code:=0x001f001d0019001700120010000e000c000800040001) (by decide +kernel) (by decide +kernel))
def z15 : Cubes := (q14xInput.drop 1)
theorem z15Ok : Cover pMiddleZero .small 6 z15 :=
  (q14xDone.slice (offset:=1) (m:=6) (by decide +kernel)).apply (z11Ok.routeTo (v:=(q14xLeft.drop 1)) (code:=0x001a00230013000900050002) (by decide +kernel) (by decide +kernel)) (z11Ok.routeTo (v:=(q14xRight.drop 1)) (code:=0x001b00150014000a00060021) (by decide +kernel) (by decide +kernel))
def z16 : Cubes := (q16xInput.drop 0)
theorem z16Ok : Cover pMiddleZero .small 1 z16 :=
  (q16xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z11Ok.routeTo (v:=(q16xLeft.drop 0)) (code:=0x0022) (by decide +kernel) (by decide +kernel)) (z11Ok.routeTo (v:=(q16xRight.drop 0)) (code:=0x0020) (by decide +kernel) (by decide +kernel))
def z17 : Cubes := z12.append 64 z13
theorem z17Ok : Cover pMiddleZero .small 70 z17 :=
  z12Ok.append z13Ok
def z18 : Cubes := z14.append 11 z15
theorem z18Ok : Cover pMiddleZero .small 17 z18 :=
  z14Ok.append z15Ok
def z19 : Cubes := z17.append 70 z18
theorem z19Ok : Cover pMiddleZero .small 87 z19 :=
  z17Ok.append z18Ok
def z20 : Cubes := z19.append 87 z16
theorem z20Ok : Cover pMiddleZero .small 88 z20 :=
  z19Ok.append z16Ok
def z21 : Cubes := (q1xInput.drop 98)
theorem z21Ok : Cover pMiddleZero .small 63 z21 :=
  (q1xDone.slice (a:=98) (m:=63) (by decide +kernel)).cover
def z22 : Cubes := (q9xInput.drop 8)
theorem z22Ok : Cover pMiddleZero .small 7 z22 :=
  (q9xDone.slice (a:=8) (m:=7) (by decide +kernel)).cover
def z23 : Cubes := (q12xInput.drop 13)
theorem z23Ok : Cover pMiddleZero .small 23 z23 :=
  (q12xDone.slice (offset:=13) (m:=23) (by decide +kernel)).apply (z20Ok.routeTo (v:=(q12xLeft.drop 13)) (code:=0x003e003d00370045004f00340032002e004d0025002300430019001700160053000e000b00410006000400020000) (by decide +kernel) (by decide +kernel)) (z20Ok.routeTo (v:=(q12xRight.drop 13)) (code:=0x003f005000380036003500560033002f004e00260024001b001a001800490015000f000c00070008000500030001) (by decide +kernel) (by decide +kernel))
def z24 : Cubes := (q14xInput.drop 7)
theorem z24Ok : Cover pMiddleZero .small 15 z24 :=
  (q14xDone.slice (offset:=7) (m:=15) (by decide +kernel)).apply (z20Ok.routeTo (v:=(q14xLeft.drop 7)) (code:=0x003b00390030002c002a002800270020004c00130010000d000900470046) (by decide +kernel) (by decide +kernel)) (z20Ok.routeTo (v:=(q14xRight.drop 7)) (code:=0x003c003a0031002d002b002900440021001e001400110042000a00520051) (by decide +kernel) (by decide +kernel))
def z25 : Cubes := (q16xInput.drop 1)
theorem z25Ok : Cover pMiddleZero .small 6 z25 :=
  (q16xDone.slice (offset:=1) (m:=6) (by decide +kernel)).apply (z20Ok.routeTo (v:=(q16xLeft.drop 1)) (code:=0x0022001f001d001c00120057) (by decide +kernel) (by decide +kernel)) (z20Ok.routeTo (v:=(q16xRight.drop 1)) (code:=0x00550054004b004a00480040) (by decide +kernel) (by decide +kernel))
def z26 : Cubes := z21.append 63 z22
theorem z26Ok : Cover pMiddleZero .small 70 z26 :=
  z21Ok.append z22Ok
def z27 : Cubes := z23.append 23 z24
theorem z27Ok : Cover pMiddleZero .small 38 z27 :=
  z23Ok.append z24Ok
def z28 : Cubes := z26.append 70 z27
theorem z28Ok : Cover pMiddleZero .small 108 z28 :=
  z26Ok.append z27Ok
def z29 : Cubes := z28.append 108 z25
theorem z29Ok : Cover pMiddleZero .small 114 z29 :=
  z28Ok.append z25Ok
def z30 : Cubes := (q1xInput.drop 161)
theorem z30Ok : Cover pMiddleZero .small 15 z30 :=
  (q1xDone.slice (a:=161) (m:=15) (by decide +kernel)).cover
def z31 : Cubes := (q2xInput.drop 0)
theorem z31Ok : Cover pMiddleZero .small 93 z31 :=
  (q2xDone.slice (a:=0) (m:=93) (by decide +kernel)).cover
def z32 : Cubes := (q9xInput.drop 15)
theorem z32Ok : Cover pMiddleZero .small 9 z32 :=
  (q9xDone.slice (a:=15) (m:=9) (by decide +kernel)).cover
def z33 : Cubes := (q12xInput.drop 36)
theorem z33Ok : Cover pMiddleZero .small 27 z33 :=
  (q12xDone.slice (offset:=36) (m:=27) (by decide +kernel)).apply (z29Ok.routeTo (v:=(q12xLeft.drop 36)) (code:=0x003b00380037006a002e002c006900230067006500520071001c0063006e004f001a00180041005e000f004800090008000700030001) (by decide +kernel) (by decide +kernel)) (z29Ok.routeTo (v:=(q12xRight.drop 36)) (code:=0x003c003e003d006b002f002d00260024006800660053001d00640070006f0050001b0019005f001300100049000a0047004600040002) (by decide +kernel) (by decide +kernel))
def z34 : Cubes := (q14xInput.drop 22)
theorem z34Ok : Cover pMiddleZero .small 23 z34 :=
  (q14xDone.slice (offset:=22) (m:=23) (by decide +kernel)).apply (z29Ok.routeTo (v:=(q14xLeft.drop 22)) (code:=0x0039005c003400320030002a0059002700550021001f00510016006d0014004c004b0011000d004a000b0005006c) (by decide +kernel) (by decide +kernel)) (z29Ok.routeTo (v:=(q14xRight.drop 22)) (code:=0x003a0036003500330031002b004400280025002200200042004d00620015006100600012000e003f000c00060000) (by decide +kernel) (by decide +kernel))
def z35 : Cubes := (q16xInput.drop 7)
theorem z35Ok : Cover pMiddleZero .small 7 z35 :=
  (q16xDone.slice (offset:=7) (m:=7) (by decide +kernel)).apply (z29Ok.routeTo (v:=(q16xLeft.drop 7)) (code:=0x005b002900580056001e0017005d) (by decide +kernel) (by decide +kernel)) (z29Ok.routeTo (v:=(q16xRight.drop 7)) (code:=0x0045005a004300570054004e0040) (by decide +kernel) (by decide +kernel))
def z36 : Cubes := z30.append 15 z31
theorem z36Ok : Cover pMiddleZero .small 108 z36 :=
  z30Ok.append z31Ok
def z37 : Cubes := z32.append 9 z33
theorem z37Ok : Cover pMiddleZero .small 36 z37 :=
  z32Ok.append z33Ok
def z38 : Cubes := z34.append 23 z35
theorem z38Ok : Cover pMiddleZero .small 30 z38 :=
  z34Ok.append z35Ok
def z39 : Cubes := z36.append 108 z37
theorem z39Ok : Cover pMiddleZero .small 144 z39 :=
  z36Ok.append z37Ok
def z40 : Cubes := z39.append 144 z38
theorem z40Ok : Cover pMiddleZero .small 174 z40 :=
  z39Ok.append z38Ok
def z41 : Cubes := (q2xInput.drop 93)
theorem z41Ok : Cover pMiddleZero .small 83 z41 :=
  (q2xDone.slice (a:=93) (m:=83) (by decide +kernel)).cover
def z42 : Cubes := (q3xInput.drop 0)
theorem z42Ok : Cover pMiddleZero .small 18 z42 :=
  (q3xDone.slice (a:=0) (m:=18) (by decide +kernel)).cover
def z43 : Cubes := (q9xInput.drop 24)
theorem z43Ok : Cover pMiddleZero .small 10 z43 :=
  (q9xDone.slice (a:=24) (m:=10) (by decide +kernel)).cover
def z44 : Cubes := (q12xInput.drop 63)
theorem z44Ok : Cover pMiddleZero .small 33 z44 :=
  (q12xDone.slice (offset:=63) (m:=33) (by decide +kernel)).apply (z40Ok.routeTo (v:=(q12xLeft.drop 63)) (code:=0x006800660064006200520050004c008f00740040003d003b003500a200330031002e002c0025009c0022001400970011007d000f000d0070006e0007000400020000) (by decide +kernel) (by decide +kernel)) (z40Ok.routeTo (v:=(q12xRight.drop 63)) (code:=0x006900670065006300530051004d004b008e00410045003c004400a300340032002f002d0026009d002300160099001200960015000e000c000b0008000500030001) (by decide +kernel) (by decide +kernel))
def z45 : Cubes := (q14xInput.drop 45)
theorem z45Ok : Cover pMiddleZero .small 41 z45 :=
  (q14xDone.slice (offset:=45) (m:=41) (by decide +kernel)).apply (z40Ok.routeTo (v:=(q14xLeft.drop 45)) (code:=0x006a0060005e005c005a005800560054004e0049004700460042003f00390037008b008a00ac00ab0029002700a9008500240020001e001c00830081007100800019001800a8007b000a007a000900770075) (by decide +kernel) (by decide +kernel)) (z40Ok.routeTo (v:=(q14xRight.drop 45)) (code:=0x006b0061005f005d005b005900570055004f004a004800a60043008d003a0038008c003000a100a0008900280087008600840021001f001d001b00820072009b001a007f007e009500940093009200780076) (by decide +kernel) (by decide +kernel))
def z46 : Cubes := (q16xInput.drop 14)
theorem z46Ok : Cover pMiddleZero .small 13 z46 :=
  (q16xDone.slice (offset:=14) (m:=13) (by decide +kernel)).apply (z40Ok.routeTo (v:=(q16xLeft.drop 14)) (code:=0x003e003600ad002b002a008800170013001000a7000600910090) (by decide +kernel) (by decide +kernel)) (z40Ok.routeTo (v:=(q16xRight.drop 14)) (code:=0x00a500a40073009f00aa009e009a0098007c006f0079006d006c) (by decide +kernel) (by decide +kernel))
def z47 : Cubes := z41.append 83 z42
theorem z47Ok : Cover pMiddleZero .small 101 z47 :=
  z41Ok.append z42Ok
def z48 : Cubes := z43.append 10 z44
theorem z48Ok : Cover pMiddleZero .small 43 z48 :=
  z43Ok.append z44Ok
def z49 : Cubes := z45.append 41 z46
theorem z49Ok : Cover pMiddleZero .small 54 z49 :=
  z45Ok.append z46Ok
def z50 : Cubes := z47.append 101 z48
theorem z50Ok : Cover pMiddleZero .small 144 z50 :=
  z47Ok.append z48Ok
def z51 : Cubes := z50.append 144 z49
theorem z51Ok : Cover pMiddleZero .small 198 z51 :=
  z50Ok.append z49Ok
def z52 : Cubes := (q3xInput.drop 18)
theorem z52Ok : Cover pMiddleZero .small 86 z52 :=
  (q3xDone.slice (a:=18) (m:=86) (by decide +kernel)).cover
def z53 : Cubes := (q8xInput.drop 3)
theorem z53Ok : Cover pMiddleZero .small 1 z53 :=
  (q8xDone.slice (a:=3) (m:=1) (by decide +kernel)).cover
def z54 : Cubes := (q9xInput.drop 34)
theorem z54Ok : Cover pMiddleZero .small 19 z54 :=
  (q9xDone.slice (a:=34) (m:=19) (by decide +kernel)).cover
def z55 : Cubes := (q10xInput.drop 0)
theorem z55Ok : Cover pMiddleZero .small 1 z55 :=
  (q10xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z56 : Cubes := (q12xInput.drop 96)
theorem z56Ok : Cover pMiddleZero .small 49 z56 :=
  (q12xDone.slice (offset:=96) (m:=49) (by decide +kernel)).apply (z51Ok.routeTo (v:=(q12xLeft.drop 96)) (code:=0x0063005f005d005900b8006d008f00520050004f008e006c008d004c004a004500b3003c003600b000ae00ad00c5008400a9008000280026006a00a500a4002100a100a0007b001c009e009d0019001700bc000a006800930092007100040002006f) (by decide +kernel) (by decide +kernel)) (z51Ok.routeTo (v:=(q12xRight.drop 96)) (code:=0x00640060005e006200610055005400530051005c005b004e004d008c004b005a003e003d0037003300af003200ab008500aa002f0029002700c300a8002a002200a200200025001d009f001b001a00180095000b00730094000c00bb000500030001) (by decide +kernel) (by decide +kernel))
def z57 : Cubes := (q14xInput.drop 86)
theorem z57Ok : Cover pMiddleZero .small 32 z57 :=
  (q14xDone.slice (offset:=86) (m:=32) (by decide +kernel)).apply (z51Ok.routeTo (v:=(q14xLeft.drop 86)) (code:=0x0057005600490046004300410038008b008a008600830081002d0023007e00c100c0007c001e009b00990014001300bf001100be0078000e00740072000600b9) (by decide +kernel) (by decide +kernel)) (z51Ok.routeTo (v:=(q14xRight.drop 86)) (code:=0x0058006e00b7004700440042003900350034003000c40082002e0024007f00c200a3007d001f009c009a0015009700960012007a000f00760069000900700000) (by decide +kernel) (by decide +kernel))
def z58 : Cubes := (q16xInput.drop 27)
theorem z58Ok : Cover pMiddleZero .small 18 z58 :=
  (q16xDone.slice (offset:=27) (m:=18) (by decide +kernel)).apply (z51Ok.routeTo (v:=(q16xLeft.drop 27)) (code:=0x00480040003f003b003a008800870031002c002b0016001000bd000d0091000700ba0090) (by decide +kernel) (by decide +kernel)) (z51Ok.routeTo (v:=(q16xRight.drop 27)) (code:=0x00b600b500b400b200b10089006b00ac00a700a600980079007700750067000800660065) (by decide +kernel) (by decide +kernel))
def z59 : Cubes := z52.append 86 z53
theorem z59Ok : Cover pMiddleZero .small 87 z59 :=
  z52Ok.append z53Ok
def z60 : Cubes := z54.append 19 z55
theorem z60Ok : Cover pMiddleZero .small 20 z60 :=
  z54Ok.append z55Ok
def z61 : Cubes := z56.append 49 z57
theorem z61Ok : Cover pMiddleZero .small 81 z61 :=
  z56Ok.append z57Ok
def z62 : Cubes := z59.append 87 z60
theorem z62Ok : Cover pMiddleZero .small 107 z62 :=
  z59Ok.append z60Ok
def z63 : Cubes := z61.append 81 z58
theorem z63Ok : Cover pMiddleZero .small 99 z63 :=
  z61Ok.append z58Ok
def z64 : Cubes := z62.append 107 z63
theorem z64Ok : Cover pMiddleZero .small 206 z64 :=
  z62Ok.append z63Ok
def z65 : Cubes := (q3xInput.drop 104)
theorem z65Ok : Cover pMiddleZero .small 72 z65 :=
  (q3xDone.slice (a:=104) (m:=72) (by decide +kernel)).cover
def z66 : Cubes := (q4xInput.drop 0)
theorem z66Ok : Cover pMiddleZero .small 58 z66 :=
  (q4xDone.slice (a:=0) (m:=58) (by decide +kernel)).cover
def z67 : Cubes := (q9xInput.drop 53)
theorem z67Ok : Cover pMiddleZero .small 14 z67 :=
  (q9xDone.slice (a:=53) (m:=14) (by decide +kernel)).cover
def z68 : Cubes := (q10xInput.drop 1)
theorem z68Ok : Cover pMiddleZero .small 1 z68 :=
  (q10xDone.slice (a:=1) (m:=1) (by decide +kernel)).cover
def z69 : Cubes := (q12xInput.drop 145)
theorem z69Ok : Cover pMiddleZero .small 43 z69 :=
  (q12xDone.slice (offset:=145) (m:=43) (by decide +kernel)).apply (z64Ok.routeTo (v:=(q12xLeft.drop 145)) (code:=0x00540052004e004c004300ba006900680040003f00cd00b600cb003a008900b30030002e0066002d002700b200b00023002000ae00ad00ac00aa001b001900170014001200a7001100a600a4000f000d00060000009c) (by decide +kernel) (by decide +kernel)) (z64Ok.routeTo (v:=(q12xRight.drop 145)) (code:=0x00550053004f004d005000bb004800410093004600b900b700cc003b00b500b40031002f008a0034002800c600b10024002100af00c500c400ab0022001a001f0015001300a8007400c300a50010000e000700010056) (by decide +kernel) (by decide +kernel))
def z70 : Cubes := (q14xInput.drop 118)
theorem z70Ok : Cover pMiddleZero .small 31 z70 :=
  (q14xDone.slice (offset:=118) (m:=31) (by decide +kernel)).apply (z64Ok.routeTo (v:=(q14xLeft.drop 118)) (code:=0x0099004400940091003c0038003600330087002b002900c700830080007f007c001c0079007600160060000a00c200c10008007300050071000400030002) (by decide +kernel) (by decide +kernel)) (z64Ok.routeTo (v:=(q14xRight.drop 118)) (code:=0x0047004500420092008b00390037008800c8002c002a0065008400810064001d006200a9007700750061000b00a200a100c0009f0072005f006a00be00bd) (by decide +kernel) (by decide +kernel))
def z71 : Cubes := (q16xInput.drop 45)
theorem z71Ok : Cover pMiddleZero .small 29 z71 :=
  (q16xDone.slice (offset:=45) (m:=29) (by decide +kernel)).apply (z64Ok.routeTo (v:=(q16xLeft.drop 45)) (code:=0x0051004b004900970095008f008d003e003d00ca00c9003200260025007e001e007a0018000c0009006f009e006e00bf009d006d006c00bc006b) (by decide +kernel) (by decide +kernel)) (z64Ok.routeTo (v:=(q16xRight.drop 45)) (code:=0x009b009a004a009800960090008e00b8008c003500670086008500820063007d007b007800a300a00070005e005d005c005b005a005900580057) (by decide +kernel) (by decide +kernel))
def z72 : Cubes := z65.append 72 z66
theorem z72Ok : Cover pMiddleZero .small 130 z72 :=
  z65Ok.append z66Ok
def z73 : Cubes := z67.append 14 z68
theorem z73Ok : Cover pMiddleZero .small 15 z73 :=
  z67Ok.append z68Ok
def z74 : Cubes := z69.append 43 z70
theorem z74Ok : Cover pMiddleZero .small 74 z74 :=
  z69Ok.append z70Ok
def z75 : Cubes := z72.append 130 z73
theorem z75Ok : Cover pMiddleZero .small 145 z75 :=
  z72Ok.append z73Ok
def z76 : Cubes := z74.append 74 z71
theorem z76Ok : Cover pMiddleZero .small 103 z76 :=
  z74Ok.append z71Ok
def z77 : Cubes := z75.append 145 z76
theorem z77Ok : Cover pMiddleZero .small 248 z77 :=
  z75Ok.append z76Ok
def z78 : Cubes := (q4xInput.drop 58)
theorem z78Ok : Cover pMiddleZero .small 118 z78 :=
  (q4xDone.slice (a:=58) (m:=118) (by decide +kernel)).cover
def z79 : Cubes := (q5xInput.drop 0)
theorem z79Ok : Cover pMiddleZero .small 56 z79 :=
  (q5xDone.slice (a:=0) (m:=56) (by decide +kernel)).cover
def z80 : Cubes := (q8xInput.drop 4)
theorem z80Ok : Cover pMiddleZero .small 1 z80 :=
  (q8xDone.slice (a:=4) (m:=1) (by decide +kernel)).cover
def z81 : Cubes := (q9xInput.drop 67)
theorem z81Ok : Cover pMiddleZero .small 7 z81 :=
  (q9xDone.slice (a:=67) (m:=7) (by decide +kernel)).cover
def z82 : Cubes := (q12xInput.drop 188)
theorem z82Ok : Cover pMiddleZero .small 48 z82 :=
  (q12xDone.slice (offset:=188) (m:=48) (by decide +kernel)).apply (z77Ok.routeTo (v:=(q12xLeft.drop 188)) (code:=0x0080007b007a0079007800760070006e006c006a006800660064005f005d005c005a0056005400520050004e004c0042003f003a008f008e00d8002f002900d400ed0025002400d0002100ca00c8001a001000c500c300c2000b000700bf0090) (by decide +kernel) (by decide +kernel)) (z77Ok.routeTo (v:=(q12xRight.drop 188)) (code:=0x0081007f007e007d007c00770071006f006d006b0069006700650063005e0062005b0057005500530051004f004d00430040003e003900b500da0030002a00d500ee00ae00a800d100a700cb001c001b001100e500c400e4000c009300c10005) (by decide +kernel) (by decide +kernel))
def z83 : Cubes := (q14xInput.drop 149)
theorem z83Ok : Cover pMiddleZero .small 52 z83 :=
  (q14xDone.slice (offset:=149) (m:=52) (by decide +kernel)).apply (z77Ok.routeTo (v:=(q14xLeft.drop 149)) (code:=0x0074007200600058004b0049004400b900f6003c00b700f300b300f100ef00af002d002b00ac00ec002600cf00eb00a5002300a40022008a00e900a100e8008800e7009e001d00e600190016001500c600970012000f000d000a000800e100e00003000200010000) (by decide +kernel) (by decide +kernel)) (z77Ok.routeTo (v:=(q14xRight.drop 149)) (code:=0x007500730061005900bb004a0045003d00b800f500f400b600b400f200f000b0002e002c00ad00d200aa008c00a600ce00ea00cd00a3008b00cc00a200a00089009f0020001e009d009c00c7009b0087009800950094000e00c0000900e200be00df00de00dd00bc) (by decide +kernel) (by decide +kernel))
def z84 : Cubes := (q16xInput.drop 74)
theorem z84Ok : Cover pMiddleZero .small 24 z84 :=
  (q16xDone.slice (offset:=74) (m:=24) (by decide +kernel)).apply (z77Ok.routeTo (v:=(q16xLeft.drop 74)) (code:=0x0048004600f7003b0038003700360034003200310028002700a9001f0017001400990013000600bd00dc00db00920091) (by decide +kernel) (by decide +kernel)) (z77Ok.routeTo (v:=(q16xRight.drop 74)) (code:=0x00ba0047004100d900d700b200b10035003300d600d300ab008d00c90018009a0086009600e300040085008400830082) (by decide +kernel) (by decide +kernel))
def z85 : Cubes := z78.append 118 z79
theorem z85Ok : Cover pMiddleZero .small 174 z85 :=
  z78Ok.append z79Ok
def z86 : Cubes := z80.append 1 z81
theorem z86Ok : Cover pMiddleZero .small 8 z86 :=
  z80Ok.append z81Ok
def z87 : Cubes := z82.append 48 z83
theorem z87Ok : Cover pMiddleZero .small 100 z87 :=
  z82Ok.append z83Ok
def z88 : Cubes := z85.append 174 z86
theorem z88Ok : Cover pMiddleZero .small 182 z88 :=
  z85Ok.append z86Ok
def z89 : Cubes := z87.append 100 z84
theorem z89Ok : Cover pMiddleZero .small 124 z89 :=
  z87Ok.append z84Ok
def z90 : Cubes := z88.append 182 z89
theorem z90Ok : Cover pMiddleZero .small 306 z90 :=
  z88Ok.append z89Ok
def z91 : Cubes := (q5xInput.drop 56)
theorem z91Ok : Cover pMiddleZero .small 120 z91 :=
  (q5xDone.slice (a:=56) (m:=120) (by decide +kernel)).cover
def z92 : Cubes := (q6xInput.drop 0)
theorem z92Ok : Cover pMiddleZero .small 76 z92 :=
  (q6xDone.slice (a:=0) (m:=76) (by decide +kernel)).cover
def z93 : Cubes := (q9xInput.drop 74)
theorem z93Ok : Cover pMiddleZero .small 13 z93 :=
  (q9xDone.slice (a:=74) (m:=13) (by decide +kernel)).cover
def z94 : Cubes := (q12xInput.drop 236)
theorem z94Ok : Cover pMiddleZero .small 99 z94 :=
  (q12xDone.slice (offset:=236) (m:=99) (by decide +kernel)).apply (z90Ok.routeTo (v:=(q12xLeft.drop 236)) (code:=0x00aa00a900a800a600a4009f009d009b009200910090008f008e008d008c008b008500830081007f007d007a00780075006c006a00690068006700660065006400630062005f005e005c005a005800560053004f004d004700440043004200410040003f003d003b00390037003500330031002f00da00d9002700260117002500240023002200d501160019001700b501120111012e001000cb010e010d010a012a0128000d00c8010800b301020101000700ff00b2000500f300bd00ea00e900e7011d011c) (by decide +kernel) (by decide +kernel)) (z90Ok.routeTo (v:=(q12xRight.drop 236)) (code:=0x00ad00ac00ab00a700a500a0009e009c0093009a0099009800970096009500940086008400820080007e007b007900760077006b007400730072007100df00de0070006f006000dd005d005b0059005700610050004e0048004c004b004a004900460045003e003c003a0038003600340032003000dc00db002e002d002c002b002a0029002800d6001f001a00180016011401310113001300cc010f00c9010b000f0129000e000c010900c70106000b0009010500c1000600f400f000eb011e00e800e60000) (by decide +kernel) (by decide +kernel))
def z95 : Cubes := (q14xInput.drop 201)
theorem z95Ok : Cover pMiddleZero .small 32 z95 :=
  (q14xDone.slice (offset:=201) (m:=32) (by decide +kernel)).apply (z90Ok.routeTo (v:=(q14xLeft.drop 201)) (code:=0x00a2008900870054005100d800d700d300d100d0001400ce00cd00ca012c012b00c5000a00c400c200fd00fb00c0012400f600be0121012000bc00b800b6011a) (by decide +kernel) (by decide +kernel)) (z90Ok.routeTo (v:=(q14xRight.drop 201)) (code:=0x00a3008a0088005500520021002000d400d2001501300012012f00b4012d010c00c60126012500c300fe00fc00fa00f800f700bf00f200f100ee000100af011b) (by decide +kernel) (by decide +kernel))
def z96 : Cubes := (q16xInput.drop 98)
theorem z96Ok : Cover pMiddleZero .small 22 z96 :=
  (q16xDone.slice (offset:=98) (m:=22) (by decide +kernel)).apply (z90Ok.routeTo (v:=(q16xLeft.drop 98)) (code:=0x00e500e300e101190118006d001d001b0115001101270103000800f90123012200ae00040003000200ec011f) (by decide +kernel) (by decide +kernel)) (z90Ok.routeTo (v:=(q16xRight.drop 98)) (code:=0x00a100e400e200e0007c006e001e001c00cf011001070104010000b100f500b000ef00bb00ba00b900ed00b7) (by decide +kernel) (by decide +kernel))
def z97 : Cubes := z91.append 120 z92
theorem z97Ok : Cover pMiddleZero .small 196 z97 :=
  z91Ok.append z92Ok
def z98 : Cubes := z93.append 13 z94
theorem z98Ok : Cover pMiddleZero .small 112 z98 :=
  z93Ok.append z94Ok
def z99 : Cubes := z95.append 32 z96
theorem z99Ok : Cover pMiddleZero .small 54 z99 :=
  z95Ok.append z96Ok
def z100 : Cubes := z97.append 196 z98
theorem z100Ok : Cover pMiddleZero .small 308 z100 :=
  z97Ok.append z98Ok
def z101 : Cubes := z100.append 308 z99
theorem z101Ok : Cover pMiddleZero .small 362 z101 :=
  z100Ok.append z99Ok
def z102 : Cubes := (q6xInput.drop 76)
theorem z102Ok : Cover pMiddleZero .small 100 z102 :=
  (q6xDone.slice (a:=76) (m:=100) (by decide +kernel)).cover
def z103 : Cubes := (q7xInput.drop 0)
theorem z103Ok : Cover pMiddleZero .small 19 z103 :=
  (q7xDone.slice (a:=0) (m:=19) (by decide +kernel)).cover
def z104 : Cubes := (q8xInput.drop 5)
theorem z104Ok : Cover pMiddleZero .small 2 z104 :=
  (q8xDone.slice (a:=5) (m:=2) (by decide +kernel)).cover
def z105 : Cubes := (q9xInput.drop 87)
theorem z105Ok : Cover pMiddleZero .small 9 z105 :=
  (q9xDone.slice (a:=87) (m:=9) (by decide +kernel)).cover
def z106 : Cubes := (q10xInput.drop 2)
theorem z106Ok : Cover pMiddleZero .small 1 z106 :=
  (q10xDone.slice (a:=2) (m:=1) (by decide +kernel)).cover
def z107 : Cubes := (q12xInput.drop 335)
theorem z107Ok : Cover pMiddleZero .small 68 z107 :=
  (q12xDone.slice (offset:=335) (m:=68) (by decide +kernel)).apply (z101Ok.routeTo (v:=(q12xLeft.drop 335)) (code:=0x00be00bd00bc00ba00b800b600ae00ac00a700a600a3009b0097013001690087007d00780165006f00690060005d005c005700530050004e004800470046004400430041003d003b00390036002f002e002c0028014d0148014700200160001c001b001a00180144001300c70140015e015d000f013b013a00d8000d0009000700c500d400d20134) (by decide +kernel) (by decide +kernel)) (z101Ok.routeTo (v:=(q12xRight.drop 335)) (code:=0x00c300c200c100bb00b900b700af00ad00ab00aa00a900a800980096015300880085008401660070006a006700660065005800540051004f004d004c0108004b004a0049003e003c003a003700fa003100300029014e014a01610021014900230022001f00190145001400df0143015f01420012013c00db0011000e000a00080139015500d30000) (by decide +kernel) (by decide +kernel))
def z108 : Cubes := (q14xInput.drop 233)
theorem z108Ok : Cover pMiddleZero .small 47 z108 :=
  (q14xDone.slice (offset:=233) (m:=47) (by decide +kernel)).apply (z101Ok.routeTo (v:=(q14xLeft.drop 233)) (code:=0x00bf00b200b0008e012c012b0167007f015201510072011c011a01140062005a0111010b0056003f003200f800f600f3002b002a0026002400ec00ea00e700e5001500c8014100d9015c000c000b015a00040003000101580156015400d5) (by decide +kernel) (by decide +kernel)) (z101Ok.routeTo (v:=(q14xRight.drop 233)) (code:=0x00c000b300b1012e008600830168012500770076011e0068006301150113005b00590150014f0040003300f900f700f400f200f100ed002500cc00eb00cb014600e000c900de00c6013d015b00d7000600d6015900020137015701360135) (by decide +kernel) (by decide +kernel))
def z109 : Cubes := (q16xInput.drop 120)
theorem z109Ok : Cover pMiddleZero .small 66 z109 :=
  (q16xDone.slice (offset:=120) (m:=66) (by decide +kernel)).apply (z101Ok.routeTo (v:=(q16xLeft.drop 120)) (code:=0x00b400a400a1009f0132009e009c0099009400920090008f008d008b00890081008001280126007e007b0079007400730121011f0071006d006b01640064011801160061005e0110010e010c005500520106010400450042010000fe003800350034002d00ef01630162014b0027001e001d00e600e30017001600dc0010013e000500d1) (by decide +kernel) (by decide +kernel)) (z101Ok.routeTo (v:=(q16xRight.drop 120)) (code:=0x00b500a500a200a001330131009d009a009500930091012f012d008c008a0082012a012901270124007c007a0075012301220120011d006e006c00d0011b011901170112005f00cf010f010d010a01090107010501030102010100ff00fd00fc00fb00f500f000ce00cd014c00ee00e900e800ca00e400e200e100dd00da013f013800c4) (by decide +kernel) (by decide +kernel))
def z110 : Cubes := z102.append 100 z103
theorem z110Ok : Cover pMiddleZero .small 119 z110 :=
  z102Ok.append z103Ok
def z111 : Cubes := z104.append 2 z105
theorem z111Ok : Cover pMiddleZero .small 11 z111 :=
  z104Ok.append z105Ok
def z112 : Cubes := z106.append 1 z107
theorem z112Ok : Cover pMiddleZero .small 69 z112 :=
  z106Ok.append z107Ok
def z113 : Cubes := z108.append 47 z109
theorem z113Ok : Cover pMiddleZero .small 113 z113 :=
  z108Ok.append z109Ok
def z114 : Cubes := z110.append 119 z111
theorem z114Ok : Cover pMiddleZero .small 130 z114 :=
  z110Ok.append z111Ok
def z115 : Cubes := z112.append 69 z113
theorem z115Ok : Cover pMiddleZero .small 182 z115 :=
  z112Ok.append z113Ok
def z116 : Cubes := z114.append 130 z115
theorem z116Ok : Cover pMiddleZero .small 312 z116 :=
  z114Ok.append z115Ok
def z117 : Cubes := (q7xInput.drop 19)
theorem z117Ok : Cover pMiddleZero .small 67 z117 :=
  (q7xDone.slice (a:=19) (m:=67) (by decide +kernel)).cover
def z118 : Cubes := (q8xInput.drop 7)
theorem z118Ok : Cover pMiddleZero .small 45 z118 :=
  (q8xDone.slice (a:=7) (m:=45) (by decide +kernel)).cover
def z119 : Cubes := (q9xInput.drop 96)
theorem z119Ok : Cover pMiddleZero .small 5 z119 :=
  (q9xDone.slice (a:=96) (m:=5) (by decide +kernel)).cover
def z120 : Cubes := (q10xInput.drop 3)
theorem z120Ok : Cover pMiddleZero .small 1 z120 :=
  (q10xDone.slice (a:=3) (m:=1) (by decide +kernel)).cover
def z121 : Cubes := (q12xInput.drop 403)
theorem z121Ok : Cover pMiddleZero .small 47 z121 :=
  (q12xDone.slice (offset:=403) (m:=47) (by decide +kernel)).apply (z116Ok.routeTo (v:=(q12xLeft.drop 403)) (code:=0x0062005f004500f0003f00ec003e003d00e900e300340033011000ac0030002c002b00290027002500a20109002400a10021001d001c00190016009d000f00990094000800d1008c00cf000400cb00ca007900c90003008200c700840000) (by decide +kernel) (by decide +kernel)) (z116Ok.routeTo (v:=(q12xRight.drop 403)) (code:=0x006e006b004900f1004300ed0042004100ea00e400390038011500b00031002f002e002d0028002600a8010d00a700a600220020001f001e00170015001800da0095007800f8008e00d0008700ce00f700cd00cc0005000100c800850002) (by decide +kernel) (by decide +kernel))
def z122 : Cubes := (q14xInput.drop 280)
theorem z122Ok : Cover pMiddleZero .small 78 z122 :=
  (q14xDone.slice (offset:=280) (m:=78) (by decide +kernel)).apply (z116Ok.routeTo (v:=(q14xLeft.drop 280)) (code:=0x007500730071006c006700650060005d005c00c600c2013700f300520050004b00bd00bc01340132004a004700b9012e012c00f2004601290127012500ee00b601220120011e00eb00b3011b011a011700e700b1003700e60114011200ad003200a9010e00a3010a0107010500140013001000d9009a00ff000e000d007e00fe00fc000c000b000a007c0091009000fa0077008d00d2000700060083) (by decide +kernel) (by decide +kernel)) (z116Ok.routeTo (v:=(q14xRight.drop 280)) (code:=0x007600740072006d006800660061005e00f5005b005300c100f400c00051004c00be0136013501330131013000ba012f012d00b8012b012a0128012600ef012401230121011f00b4011d011c003b011800e8011600af003600ae0113011100ab00aa010f00a4010b0108009c0104010300110080009b010000970096007f00d700fd00fb00d50092007d00d400d3008f000900f9007b0089008800f6) (by decide +kernel) (by decide +kernel))
def z123 : Cubes := (q16xInput.drop 186)
theorem z123Ok : Cover pMiddleZero .small 31 z123 :=
  (q16xDone.slice (offset:=186) (m:=31) (by decide +kernel)).apply (z116Ok.routeTo (v:=(q16xLeft.drop 186)) (code:=0x006f00690063005a0059005700550054004f004d004800440040003c011900e500a5002a002300a000df0106009e00dd001a0101001200980093008a0086) (by decide +kernel) (by decide +kernel)) (z116Ok.routeTo (v:=(q16xRight.drop 186)) (code:=0x0070006a006400c500c40058005600c300bf004e00bb00b700b500b2003a0035010c00e200e1008100e0009f001b00de00dc010200db00d800d6008b007a) (by decide +kernel) (by decide +kernel))
def z124 : Cubes := z117.append 67 z118
theorem z124Ok : Cover pMiddleZero .small 112 z124 :=
  z117Ok.append z118Ok
def z125 : Cubes := z119.append 5 z120
theorem z125Ok : Cover pMiddleZero .small 6 z125 :=
  z119Ok.append z120Ok
def z126 : Cubes := z121.append 47 z122
theorem z126Ok : Cover pMiddleZero .small 125 z126 :=
  z121Ok.append z122Ok
def z127 : Cubes := z124.append 112 z125
theorem z127Ok : Cover pMiddleZero .small 118 z127 :=
  z124Ok.append z125Ok
def z128 : Cubes := z126.append 125 z123
theorem z128Ok : Cover pMiddleZero .small 156 z128 :=
  z126Ok.append z123Ok
def z129 : Cubes := z127.append 118 z128
theorem z129Ok : Cover pMiddleZero .small 274 z129 :=
  z127Ok.append z128Ok
def z130 : Cubes := (q7xInput.drop 86)
theorem z130Ok : Cover pMiddleZero .small 32 z130 :=
  (q7xDone.slice (a:=86) (m:=32) (by decide +kernel)).cover
def z131 : Cubes := (q8xInput.drop 52)
theorem z131Ok : Cover pMiddleZero .small 4 z131 :=
  (q8xDone.slice (a:=52) (m:=4) (by decide +kernel)).cover
def z132 : Cubes := (q9xInput.drop 101)
theorem z132Ok : Cover pMiddleZero .small 2 z132 :=
  (q9xDone.slice (a:=101) (m:=2) (by decide +kernel)).cover
def z133 : Cubes := q11xInput
theorem z133Ok : Cover pMiddleZero .small 1 z133 :=
  q11xDone.cover
def z134 : Cubes := (q12xInput.drop 450)
theorem z134Ok : Cover pMiddleZero .small 48 z134 :=
  (q12xDone.slice (offset:=450) (m:=48) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q12xLeft.drop 450)) (code:=0x0040003f011000ee00ed010f00ec002b00db00da00d900d800d70106001a00190018009f00d100d000cf00ce00cd0104001400130012010200c600c500c30096005f000e000b000a00bb00f500b200b0007200a8008200a7008000a6000100a5) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q12xRight.drop 450)) (code:=0x0042004100f200f100f0011100ef002e00e100e000df00de010700dd001e006c001d00a100d600d500d400d300d2010500170016001500c7009c00cb00c800110010000f000d000c00bc00f600b700b500af00ac00ab00aa00a9008300020076) (by decide +kernel) (by decide +kernel))
def z135 : Cubes := (q14xInput.drop 358)
theorem z135Ok : Cover pMiddleZero .small 67 z135 :=
  (q14xDone.slice (offset:=358) (m:=67) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q14xLeft.drop 358)) (code:=0x003d003b003700330031002f002c00eb00e9010d0028010b002600240108006f0020006d00e200dc006a0068006600a000640062006001030097005d005b0059009401000058009100ff0057005500530051008a00fb005000f9004f008700f7004e0008004c004b004900b80006004800b30005004700460045004300ad00f4007e00000079) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q14xRight.drop 358)) (code:=0x003e003c003800340032003000a3002a00ea010e0029010c002700250109002100e3006e001f001c006b00690067007400650063006100cc0098005e005c005a009501010093009200be008c005600540052008b00fc000900fa0089008800f800ba0086004d0007004a00b9008500b600b4008400b100040003004400ae0081007f007a0075) (by decide +kernel) (by decide +kernel))
def z136 : Cubes := (q16xInput.drop 217)
theorem z136Ok : Cover pMiddleZero .small 22 z136 :=
  (q16xDone.slice (offset:=217) (m:=22) (by decide +kernel)).apply (z129Ok.routeTo (v:=(q16xLeft.drop 217)) (code:=0x00390035002d010a00e700e50022001b009d00c900c4009900c100bf008f008d00fd00bd007d007b00780077) (by decide +kernel) (by decide +kernel)) (z129Ok.routeTo (v:=(q16xRight.drop 217)) (code:=0x003a003600a4002300e800e600e400a2009e00ca009b009a00c200c00090008e00fe007300f3007c00710070) (by decide +kernel) (by decide +kernel))
def z137 : Cubes := z130.append 32 z131
theorem z137Ok : Cover pMiddleZero .small 36 z137 :=
  z130Ok.append z131Ok
def z138 : Cubes := z132.append 2 z133
theorem z138Ok : Cover pMiddleZero .small 3 z138 :=
  z132Ok.append z133Ok
def z139 : Cubes := z134.append 48 z135
theorem z139Ok : Cover pMiddleZero .small 115 z139 :=
  z134Ok.append z135Ok
def z140 : Cubes := z137.append 36 z138
theorem z140Ok : Cover pMiddleZero .small 39 z140 :=
  z137Ok.append z138Ok
def z141 : Cubes := z139.append 115 z136
theorem z141Ok : Cover pMiddleZero .small 137 z141 :=
  z139Ok.append z136Ok
def z142 : Cubes := z140.append 39 z141
theorem z142Ok : Cover pMiddleZero .small 176 z142 :=
  z140Ok.append z141Ok
def z143 : Cubes := (q7xInput.drop 118)
theorem z143Ok : Cover pMiddleZero .small 8 z143 :=
  (q7xDone.slice (a:=118) (m:=8) (by decide +kernel)).cover
def z144 : Cubes := (q8xInput.drop 56)
theorem z144Ok : Cover pMiddleZero .small 8 z144 :=
  (q8xDone.slice (a:=56) (m:=8) (by decide +kernel)).cover
def z145 : Cubes := (q9xInput.drop 103)
theorem z145Ok : Cover pMiddleZero .small 2 z145 :=
  (q9xDone.slice (a:=103) (m:=2) (by decide +kernel)).cover
def z146 : Cubes := (q12xInput.drop 498)
theorem z146Ok : Cover pMiddleZero .small 14 z146 :=
  (q12xDone.slice (offset:=498) (m:=14) (by decide +kernel)).apply (z142Ok.routeTo (v:=(q12xLeft.drop 498)) (code:=0x00320003006a0069006100600001005f002f005e005d005c00250024) (by decide +kernel) (by decide +kernel)) (z142Ok.routeTo (v:=(q12xRight.drop 498)) (code:=0x006f006e006d006c00640063000200620068006700660065005b002e) (by decide +kernel) (by decide +kernel))
def z147 : Cubes := (q13xInput.drop 0)
theorem z147Ok : Cover pMiddleZero .small 16 z147 :=
  (q13xDone.slice (offset:=0) (m:=16) (by decide +kernel)).apply (z142Ok.routeTo (v:=(q13xLeft.drop 0)) (code:=0x0015001300090086003c00810080007f003b00a5007500740033007300720071) (by decide +kernel) (by decide +kernel)) (z142Ok.routeTo (v:=(q13xRight.drop 0)) (code:=0x001c0014000d00870046008500840083007e00a6007800770035007c007b007a) (by decide +kernel) (by decide +kernel))
def z148 : Cubes := (q14xInput.drop 425)
theorem z148Ok : Cover pMiddleZero .small 41 z148 :=
  (q14xDone.slice (offset:=425) (m:=41) (by decide +kernel)).apply (z142Ok.routeTo (v:=(q14xLeft.drop 425)) (code:=0x001e0023001a001800120011000f009800970096008f002600ab00a9008a0088004d000700490047004500430006003f003d0005003600a300a200a00004009f009e00300021002c0020009d0058009b0027) (by decide +kernel) (by decide +kernel)) (z142Ok.routeTo (v:=(q14xRight.drop 425)) (code:=0x001f001d001b0019005600550010000e00af00ae0090008c00ac00aa008b0089004e00a8004a00480082004400a70040003e00a400370079007600a100340070006b00310000002d00280059009c0057009a) (by decide +kernel) (by decide +kernel))
def z149 : Cubes := (q16xInput.drop 239)
theorem z149Ok : Cover pMiddleZero .small 17 z149 :=
  (q16xDone.slice (offset:=239) (m:=17) (by decide +kernel)).apply (z142Ok.routeTo (v:=(q16xLeft.drop 239)) (code:=0x00160022009400540052000b000a009300080091008d004b004100390038002b0029) (by decide +kernel) (by decide +kernel)) (z142Ok.routeTo (v:=(q16xRight.drop 239)) (code:=0x001700990095000c0053005100ad0050004f0092008e004c0042003a007d005a002a) (by decide +kernel) (by decide +kernel))
def z150 : Cubes := z143.append 8 z144
theorem z150Ok : Cover pMiddleZero .small 16 z150 :=
  z143Ok.append z144Ok
def z151 : Cubes := z145.append 2 z146
theorem z151Ok : Cover pMiddleZero .small 16 z151 :=
  z145Ok.append z146Ok
def z152 : Cubes := z147.append 16 z148
theorem z152Ok : Cover pMiddleZero .small 57 z152 :=
  z147Ok.append z148Ok
def z153 : Cubes := z150.append 16 z151
theorem z153Ok : Cover pMiddleZero .small 32 z153 :=
  z150Ok.append z151Ok
def z154 : Cubes := z152.append 57 z149
theorem z154Ok : Cover pMiddleZero .small 74 z154 :=
  z152Ok.append z149Ok
def z155 : Cubes := z153.append 32 z154
theorem z155Ok : Cover pMiddleZero .small 106 z155 :=
  z153Ok.append z154Ok
def z156 : Cubes := (q7xInput.drop 126)
theorem z156Ok : Cover pMiddleZero .small 4 z156 :=
  (q7xDone.slice (a:=126) (m:=4) (by decide +kernel)).cover
def z157 : Cubes := (q8xInput.drop 64)
theorem z157Ok : Cover pMiddleZero .small 7 z157 :=
  (q8xDone.slice (a:=64) (m:=7) (by decide +kernel)).cover
def z158 : Cubes := (q13xInput.drop 16)
theorem z158Ok : Cover pMiddleZero .small 17 z158 :=
  (q13xDone.slice (offset:=16) (m:=17) (by decide +kernel)).apply (z155Ok.routeTo (v:=(q13xLeft.drop 16)) (code:=0x000300560055002f005d004200410040003c003b003a002500240038003700180034) (by decide +kernel) (by decide +kernel)) (z155Ok.routeTo (v:=(q13xRight.drop 16)) (code:=0x0005005800570004005e004700460045003d0026003f005b003e0039001d001c0036) (by decide +kernel) (by decide +kernel))
def z159 : Cubes := (q14xInput.drop 466)
theorem z159Ok : Cover pMiddleZero .small 23 z159 :=
  (q14xDone.slice (offset:=466) (m:=23) (by decide +kernel)).apply (z155Ok.routeTo (v:=(q14xLeft.drop 466)) (code:=0x000e000d000b00020052000000650063004e004d004b002a0028005c00220020001e001900160014001300320030) (by decide +kernel) (by decide +kernel)) (z155Ok.routeTo (v:=(q14xRight.drop 466)) (code:=0x000f0007000c005300680067006600640060005f004c002b0029002700230021001f001a00170015001000330031) (by decide +kernel) (by decide +kernel))
def z160 : Cubes := (q16xInput.drop 256)
theorem z160Ok : Cover pMiddleZero .small 13 z160 :=
  (q16xDone.slice (offset:=256) (m:=13) (by decide +kernel)).apply (z155Ok.routeTo (v:=(q16xLeft.drop 256)) (code:=0x000a0009005400500001002d0008004900480043001b005a0059) (by decide +kernel) (by decide +kernel)) (z155Ok.routeTo (v:=(q16xRight.drop 256)) (code:=0x00060069002e0051004f00620061004a002c0044001100350012) (by decide +kernel) (by decide +kernel))
def z161 : Cubes := z156.append 4 z157
theorem z161Ok : Cover pMiddleZero .small 11 z161 :=
  z156Ok.append z157Ok
def z162 : Cubes := z158.append 17 z159
theorem z162Ok : Cover pMiddleZero .small 40 z162 :=
  z158Ok.append z159Ok
def z163 : Cubes := z161.append 11 z162
theorem z163Ok : Cover pMiddleZero .small 51 z163 :=
  z161Ok.append z162Ok
def z164 : Cubes := z163.append 51 z160
theorem z164Ok : Cover pMiddleZero .small 64 z164 :=
  z163Ok.append z160Ok
def z165 : Cubes := (q8xInput.drop 71)
theorem z165Ok : Cover pMiddleZero .small 71 z165 :=
  (q8xDone.slice (a:=71) (m:=71) (by decide +kernel)).cover
def z166 : Cubes := (q9xInput.drop 105)
theorem z166Ok : Cover pMiddleZero .small 1 z166 :=
  (q9xDone.slice (a:=105) (m:=1) (by decide +kernel)).cover
def z167 : Cubes := (q13xInput.drop 33)
theorem z167Ok : Cover pMiddleZero .small 8 z167 :=
  (q13xDone.slice (offset:=33) (m:=8) (by decide +kernel)).apply (z164Ok.routeTo (v:=(q13xLeft.drop 33)) (code:=0x0032003600130012001100350021001c) (by decide +kernel) (by decide +kernel)) (z164Ok.routeTo (v:=(q13xRight.drop 33)) (code:=0x00030037002500170016000e0022001d) (by decide +kernel) (by decide +kernel))
def z168 : Cubes := (q14xInput.drop 489)
theorem z168Ok : Cover pMiddleZero .small 13 z168 :=
  (q14xDone.slice (offset:=489) (m:=13) (by decide +kernel)).apply (z164Ok.routeTo (v:=(q14xLeft.drop 489)) (code:=0x000900070006000100050018002f000400390014000f000c000b) (by decide +kernel) (by decide +kernel)) (z164Ok.routeTo (v:=(q14xRight.drop 489)) (code:=0x000a00080030003f0019003e003d002e003a00150010000d0033) (by decide +kernel) (by decide +kernel))
def z169 : Cubes := (q16xInput.drop 269)
theorem z169Ok : Cover pMiddleZero .small 11 z169 :=
  (q16xDone.slice (offset:=269) (m:=11) (by decide +kernel)).apply (z164Ok.routeTo (v:=(q16xLeft.drop 269)) (code:=0x0031001a003b0000002b0029003800260023001f0034) (by decide +kernel) (by decide +kernel)) (z164Ok.routeTo (v:=(q16xRight.drop 269)) (code:=0x0002001b003c002d002c002a0028002700240020001e) (by decide +kernel) (by decide +kernel))
def z170 : Cubes := z165.append 71 z166
theorem z170Ok : Cover pMiddleZero .small 72 z170 :=
  z165Ok.append z166Ok
def z171 : Cubes := z167.append 8 z168
theorem z171Ok : Cover pMiddleZero .small 21 z171 :=
  z167Ok.append z168Ok
def z172 : Cubes := z170.append 72 z171
theorem z172Ok : Cover pMiddleZero .small 93 z172 :=
  z170Ok.append z171Ok
def z173 : Cubes := z172.append 93 z169
theorem z173Ok : Cover pMiddleZero .small 104 z173 :=
  z172Ok.append z169Ok
def z174 : Cubes := (q8xInput.drop 142)
theorem z174Ok : Cover pMiddleZero .small 12 z174 :=
  (q8xDone.slice (a:=142) (m:=12) (by decide +kernel)).cover
def z175 : Cubes := (q13xInput.drop 41)
theorem z175Ok : Cover pMiddleZero .small 2 z175 :=
  (q13xDone.slice (offset:=41) (m:=2) (by decide +kernel)).apply (z173Ok.routeTo (v:=(q13xLeft.drop 41)) (code:=0x0061004d) (by decide +kernel) (by decide +kernel)) (z173Ok.routeTo (v:=(q13xRight.drop 41)) (code:=0x0062004e) (by decide +kernel) (by decide +kernel))
def z176 : Cubes := (q14xInput.drop 502)
theorem z176Ok : Cover pMiddleZero .small 10 z176 :=
  (q14xDone.slice (offset:=502) (m:=10) (by decide +kernel)).apply (z173Ok.routeTo (v:=(q14xLeft.drop 502)) (code:=0x0002005a00010058000000640054004b00490050) (by decide +kernel) (by decide +kernel)) (z173Ok.routeTo (v:=(q14xRight.drop 502)) (code:=0x004f006700590066005700650063004c004a005d) (by decide +kernel) (by decide +kernel))
def z177 : Cubes := (q15xInput.drop 0)
theorem z177Ok : Cover pMiddleZero .small 23 z177 :=
  (q15xDone.slice (offset:=0) (m:=23) (by decide +kernel)).apply (z173Ok.routeTo (v:=(q15xLeft.drop 0)) (code:=0x00430041003d003b003700350031002f002b002900250023001f001d0019001700130011000d000b000700050003) (by decide +kernel) (by decide +kernel)) (z173Ok.routeTo (v:=(q15xRight.drop 0)) (code:=0x00440042003e003c0038003600320030002c002a002600240020001e001a001800140012000e000c00080006005b) (by decide +kernel) (by decide +kernel))
def z178 : Cubes := (q16xInput.drop 280)
theorem z178Ok : Cover pMiddleZero .small 17 z178 :=
  (q16xDone.slice (offset:=280) (m:=17) (by decide +kernel)).apply (z173Ok.routeTo (v:=(q16xLeft.drop 280)) (code:=0x0045003f00390033002d00270021001b0015000f0009005c00550060005f005e0048) (by decide +kernel) (by decide +kernel)) (z173Ok.routeTo (v:=(q16xRight.drop 280)) (code:=0x00460040003a0034002e00280022001c00160010000a000400560053005200510047) (by decide +kernel) (by decide +kernel))
def z179 : Cubes := z174.append 12 z175
theorem z179Ok : Cover pMiddleZero .small 14 z179 :=
  z174Ok.append z175Ok
def z180 : Cubes := z176.append 10 z177
theorem z180Ok : Cover pMiddleZero .small 33 z180 :=
  z176Ok.append z177Ok
def z181 : Cubes := z179.append 14 z180
theorem z181Ok : Cover pMiddleZero .small 47 z181 :=
  z179Ok.append z180Ok
def z182 : Cubes := z181.append 47 z178
theorem z182Ok : Cover pMiddleZero .small 64 z182 :=
  z181Ok.append z178Ok
def z183 : Cubes := (q13xInput.drop 43)
theorem z183Ok : Cover pMiddleZero .small 4 z183 :=
  (q13xDone.slice (offset:=43) (m:=4) (by decide +kernel)).apply (z182Ok.routeTo (v:=(q13xLeft.drop 43)) (code:=0x0012000d0031002f) (by decide +kernel) (by decide +kernel)) (z182Ok.routeTo (v:=(q13xRight.drop 43)) (code:=0x003300110032000e) (by decide +kernel) (by decide +kernel))
def z184 : Cubes := (q15xInput.drop 23)
theorem z184Ok : Cover pMiddleZero .small 25 z184 :=
  (q15xDone.slice (offset:=23) (m:=25) (by decide +kernel)).apply (z182Ok.routeTo (v:=(q15xLeft.drop 23)) (code:=0x002e000b002c000a002a00090028000800260007002400060022000500200004001e0003001c0002001a0001001800000010) (by decide +kernel) (by decide +kernel)) (z182Ok.routeTo (v:=(q15xRight.drop 23)) (code:=0x003f002d003e002b003d0029003c0027003b0025003a0023003900210038001f0037001d0036001b0035001900340017000c) (by decide +kernel) (by decide +kernel))
def z185 : Cubes := (q16xInput.drop 297)
theorem z185Ok : Cover pMiddleZero .small 3 z185 :=
  (q16xDone.slice (offset:=297) (m:=3) (by decide +kernel)).apply (z182Ok.routeTo (v:=(q16xLeft.drop 297)) (code:=0x001500130030) (by decide +kernel) (by decide +kernel)) (z182Ok.routeTo (v:=(q16xRight.drop 297)) (code:=0x00160014000f) (by decide +kernel) (by decide +kernel))
def z186 : Cubes := z183.append 4 z184
theorem z186Ok : Cover pMiddleZero .small 29 z186 :=
  z183Ok.append z184Ok
def z187 : Cubes := z186.append 29 z185
theorem z187Ok : Cover pMiddleZero .small 32 z187 :=
  z186Ok.append z185Ok
def z188 : Cubes := (q13xInput.drop 47)
theorem z188Ok : Cover pMiddleZero .small 3 z188 :=
  (q13xDone.slice (offset:=47) (m:=3) (by decide +kernel)).apply (z187Ok.routeTo (v:=(q13xLeft.drop 47)) (code:=0x001e00020000) (by decide +kernel) (by decide +kernel)) (z187Ok.routeTo (v:=(q13xRight.drop 47)) (code:=0x001f0003001d) (by decide +kernel) (by decide +kernel))
def z189 : Cubes := (q16xInput.drop 300)
theorem z189Ok : Cover pMiddleZero .small 13 z189 :=
  (q16xDone.slice (offset:=300) (m:=13) (by decide +kernel)).apply (z187Ok.routeTo (v:=(q16xLeft.drop 300)) (code:=0x001b00190017001500130011000f000d000b0009000700050001) (by decide +kernel) (by decide +kernel)) (z187Ok.routeTo (v:=(q16xRight.drop 300)) (code:=0x001c001a00180016001400120010000e000c000a000800060004) (by decide +kernel) (by decide +kernel))
def z190 : Cubes := z188.append 3 z189
theorem z190Ok : Cover pMiddleZero .small 16 z190 :=
  z188Ok.append z189Ok
def z191 : Cubes := (q13xInput.drop 50)
theorem z191Ok : Cover pMiddleZero .small 8 z191 :=
  (q13xDone.slice (offset:=50) (m:=8) (by decide +kernel)).apply (z190Ok.routeTo (v:=(q13xLeft.drop 50)) (code:=0x000e000c000a00080006000400010000) (by decide +kernel) (by decide +kernel)) (z190Ok.routeTo (v:=(q13xRight.drop 50)) (code:=0x000f000d000b00090007000500020003) (by decide +kernel) (by decide +kernel))
def z192 : Cubes := (q13xInput.drop 58)
theorem z192Ok : Cover pMiddleZero .small 4 z192 :=
  (q13xDone.slice (offset:=58) (m:=4) (by decide +kernel)).apply (z191Ok.routeTo (v:=(q13xLeft.drop 58)) (code:=0x0006000400020000) (by decide +kernel) (by decide +kernel)) (z191Ok.routeTo (v:=(q13xRight.drop 58)) (code:=0x0007000500030001) (by decide +kernel) (by decide +kernel))
def z193 : Cubes := (q13xInput.drop 62)
theorem z193Ok : Cover pMiddleZero .small 2 z193 :=
  (q13xDone.slice (offset:=62) (m:=2) (by decide +kernel)).apply (z192Ok.routeTo (v:=(q13xLeft.drop 62)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z192Ok.routeTo (v:=(q13xRight.drop 62)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z194 : Cubes := (q13xInput.drop 64)
theorem z194Ok : Cover pMiddleZero .small 1 z194 :=
  (q13xDone.slice (offset:=64) (m:=1) (by decide +kernel)).apply (z193Ok.routeTo (v:=(q13xLeft.drop 64)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z193Ok.routeTo (v:=(q13xRight.drop 64)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
theorem complete : Certified pMiddleZero .small (start pMiddleZero .small) :=
  z194Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenZeroSmall
