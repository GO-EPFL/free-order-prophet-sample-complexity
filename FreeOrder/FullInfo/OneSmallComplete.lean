import FreeOrder.FullInfo.OneSmall.B0001
import FreeOrder.FullInfo.OneSmall.B0002
import FreeOrder.FullInfo.OneSmall.B0003
import FreeOrder.FullInfo.OneSmall.B0004
import FreeOrder.FullInfo.OneSmall.B0005
import FreeOrder.FullInfo.OneSmall.B0006
import FreeOrder.FullInfo.OneSmall.B0007
import FreeOrder.FullInfo.OneSmall.B0008
import FreeOrder.FullInfo.OneSmall.B0009
import FreeOrder.FullInfo.OneSmall.B0010
import FreeOrder.FullInfo.OneSmall.B0011
import FreeOrder.FullInfo.OneSmall.B0012
import FreeOrder.FullInfo.OneSmall.B0013
import FreeOrder.FullInfo.OneSmall.B0014
import FreeOrder.FullInfo.OneSmall.B0015
import FreeOrder.FullInfo.OneSmall.B0016
import FreeOrder.FullInfo.OneSmall.Raw000
import FreeOrder.FullInfo.OneSmall.Exact000
import FreeOrder.FullInfo.OneSmall.Exact001
import FreeOrder.FullInfo.OneSmall.Exact002
import FreeOrder.FullInfo.OneSmall.Exact003
import FreeOrder.FullInfo.OneSmall.Exact004
import FreeOrder.FullInfo.OneSmall.Exact005
import FreeOrder.FullInfo.OneSmall.Exact006
import FreeOrder.FullInfo.OneSmall.Exact007
import FreeOrder.FullInfo.OneSmall.Exact008
import FreeOrder.FullInfo.OneSmall.Exact009
import FreeOrder.FullInfo.OneSmall.Exact010
import FreeOrder.FullInfo.OneSmall.Exact011
import FreeOrder.FullInfo.OneSmall.Exact012
import FreeOrder.FullInfo.OneSmall.Exact013
import FreeOrder.FullInfo.OneSmall.Exact014
import FreeOrder.FullInfo.OneSmall.Exact015
import FreeOrder.FullInfo.OneSmall.Exact016
import FreeOrder.FullInfo.OneSmall.Exact017
import FreeOrder.FullInfo.OneSmall.Exact018
import FreeOrder.FullInfo.OneSmall.Exact019
import FreeOrder.FullInfo.OneSmall.Exact020
import FreeOrder.FullInfo.OneSmall.Exact021
import FreeOrder.FullInfo.OneSmall.Exact022
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOneSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def z1 : Cubes := (q1xInput.drop 0)
theorem z1Ok : Cover pMiddleOne .small 4 z1 :=
  (q1xDone.slice (a:=0) (m:=4) (by decide +kernel)).cover
def z2 : Cubes := (q1xInput.drop 4)
theorem z2Ok : Cover pMiddleOne .small 11 z2 :=
  (q1xDone.slice (a:=4) (m:=11) (by decide +kernel)).cover
def z3 : Cubes := (q7xInput.drop 0)
theorem z3Ok : Cover pMiddleOne .small 12 z3 :=
  (q7xDone.slice (a:=0) (m:=12) (by decide +kernel)).cover
def z4 : Cubes := (q15xInput.drop 0)
theorem z4Ok : Cover pMiddleOne .small 1 z4 :=
  (q15xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z5 : Cubes := (q107xInput.drop 0)
theorem z5Ok : Cover pMiddleOne .small 2 z5 :=
  (q107xDone.slice (offset:=0) (m:=2) (by decide +kernel)).apply (z1Ok.routeTo (v:=(q107xLeft.drop 0)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z1Ok.routeTo (v:=(q107xRight.drop 0)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z6 : Cubes := z2.append 11 z3
theorem z6Ok : Cover pMiddleOne .small 23 z6 :=
  z2Ok.append z3Ok
def z7 : Cubes := z4.append 1 z5
theorem z7Ok : Cover pMiddleOne .small 3 z7 :=
  z4Ok.append z5Ok
def z8 : Cubes := z6.append 23 z7
theorem z8Ok : Cover pMiddleOne .small 26 z8 :=
  z6Ok.append z7Ok
def z9 : Cubes := (q1xInput.drop 15)
theorem z9Ok : Cover pMiddleOne .small 18 z9 :=
  (q1xDone.slice (a:=15) (m:=18) (by decide +kernel)).cover
def z10 : Cubes := (q7xInput.drop 12)
theorem z10Ok : Cover pMiddleOne .small 101 z10 :=
  (q7xDone.slice (a:=12) (m:=101) (by decide +kernel)).cover
def z11 : Cubes := (q12xInput.drop 0)
theorem z11Ok : Cover pMiddleOne .small 2 z11 :=
  (q12xDone.slice (a:=0) (m:=2) (by decide +kernel)).cover
def z12 : Cubes := (q15xInput.drop 1)
theorem z12Ok : Cover pMiddleOne .small 2 z12 :=
  (q15xDone.slice (a:=1) (m:=2) (by decide +kernel)).cover
def z13 : Cubes := (q107xInput.drop 2)
theorem z13Ok : Cover pMiddleOne .small 11 z13 :=
  (q107xDone.slice (offset:=2) (m:=11) (by decide +kernel)).apply (z8Ok.routeTo (v:=(q107xLeft.drop 2)) (code:=0x001800080006000400020000001500130011000f000d) (by decide +kernel) (by decide +kernel)) (z8Ok.routeTo (v:=(q107xRight.drop 2)) (code:=0x000a000900070005000300010016001400120010000e) (by decide +kernel) (by decide +kernel))
def z14 : Cubes := (q109xInput.drop 0)
theorem z14Ok : Cover pMiddleOne .small 1 z14 :=
  (q109xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z8Ok.routeTo (v:=(q109xLeft.drop 0)) (code:=0x000b) (by decide +kernel) (by decide +kernel)) (z8Ok.routeTo (v:=(q109xRight.drop 0)) (code:=0x000c) (by decide +kernel) (by decide +kernel))
def z15 : Cubes := (q113xInput.drop 0)
theorem z15Ok : Cover pMiddleOne .small 1 z15 :=
  (q113xDone.slice (offset:=0) (m:=1) (by decide +kernel)).apply (z8Ok.routeTo (v:=(q113xLeft.drop 0)) (code:=0x0019) (by decide +kernel) (by decide +kernel)) (z8Ok.routeTo (v:=(q113xRight.drop 0)) (code:=0x0017) (by decide +kernel) (by decide +kernel))
def z16 : Cubes := z9.append 18 z10
theorem z16Ok : Cover pMiddleOne .small 119 z16 :=
  z9Ok.append z10Ok
def z17 : Cubes := z11.append 2 z12
theorem z17Ok : Cover pMiddleOne .small 4 z17 :=
  z11Ok.append z12Ok
def z18 : Cubes := z13.append 11 z14
theorem z18Ok : Cover pMiddleOne .small 12 z18 :=
  z13Ok.append z14Ok
def z19 : Cubes := z16.append 119 z17
theorem z19Ok : Cover pMiddleOne .small 123 z19 :=
  z16Ok.append z17Ok
def z20 : Cubes := z18.append 12 z15
theorem z20Ok : Cover pMiddleOne .small 13 z20 :=
  z18Ok.append z15Ok
def z21 : Cubes := z19.append 123 z20
theorem z21Ok : Cover pMiddleOne .small 136 z21 :=
  z19Ok.append z20Ok
def z22 : Cubes := (q1xInput.drop 33)
theorem z22Ok : Cover pMiddleOne .small 69 z22 :=
  (q1xDone.slice (a:=33) (m:=69) (by decide +kernel)).cover
def z23 : Cubes := (q7xInput.drop 113)
theorem z23Ok : Cover pMiddleOne .small 63 z23 :=
  (q7xDone.slice (a:=113) (m:=63) (by decide +kernel)).cover
def z24 : Cubes := (q8xInput.drop 0)
theorem z24Ok : Cover pMiddleOne .small 168 z24 :=
  (q8xDone.slice (a:=0) (m:=168) (by decide +kernel)).cover
def z25 : Cubes := (q12xInput.drop 2)
theorem z25Ok : Cover pMiddleOne .small 8 z25 :=
  (q12xDone.slice (a:=2) (m:=8) (by decide +kernel)).cover
def z26 : Cubes := (q107xInput.drop 13)
theorem z26Ok : Cover pMiddleOne .small 40 z26 :=
  (q107xDone.slice (offset:=13) (m:=40) (by decide +kernel)).apply (z21Ok.routeTo (v:=(q107xLeft.drop 13)) (code:=0x0010000d000b0009000700810003000000740072006c006b006800640060005f005d005800540050004e004c004a00480046003e003c0038003600320030002c0028002400220020001c001a00180016) (by decide +kernel) (by decide +kernel)) (z21Ok.routeTo (v:=(q107xRight.drop 13)) (code:=0x0011000e000c000a000800820004000100750073006d007e007100650061006e005e005900550051004f004d004b00490047003f003d0039003700330031002d002b002500230021001d001b00190017) (by decide +kernel) (by decide +kernel))
def z27 : Cubes := (q109xInput.drop 1)
theorem z27Ok : Cover pMiddleOne .small 23 z27 :=
  (q109xDone.slice (offset:=1) (m:=23) (by decide +kernel)).apply (z21Ok.routeTo (v:=(q109xLeft.drop 1)) (code:=0x000500800076006f006900660062005b005a0056007c00530052004400420040003a0034002e00290026001e0014) (by decide +kernel) (by decide +kernel)) (z21Ok.routeTo (v:=(q109xRight.drop 1)) (code:=0x00060002007f0070006a00670063005c007d00570077007b0086004500430041003b0035002f002a0027001f0015) (by decide +kernel) (by decide +kernel))
def z28 : Cubes := (q111xInput.drop 0)
theorem z28Ok : Cover pMiddleOne .small 4 z28 :=
  (q111xDone.slice (offset:=0) (m:=4) (by decide +kernel)).apply (z21Ok.routeTo (v:=(q111xLeft.drop 0)) (code:=0x0087000f00830012) (by decide +kernel) (by decide +kernel)) (z21Ok.routeTo (v:=(q111xRight.drop 0)) (code:=0x0078008500840013) (by decide +kernel) (by decide +kernel))
def z29 : Cubes := (q113xInput.drop 1)
theorem z29Ok : Cover pMiddleOne .small 1 z29 :=
  (q113xDone.slice (offset:=1) (m:=1) (by decide +kernel)).apply (z21Ok.routeTo (v:=(q113xLeft.drop 1)) (code:=0x0079) (by decide +kernel) (by decide +kernel)) (z21Ok.routeTo (v:=(q113xRight.drop 1)) (code:=0x007a) (by decide +kernel) (by decide +kernel))
def z30 : Cubes := z22.append 69 z23
theorem z30Ok : Cover pMiddleOne .small 132 z30 :=
  z22Ok.append z23Ok
def z31 : Cubes := z24.append 168 z25
theorem z31Ok : Cover pMiddleOne .small 176 z31 :=
  z24Ok.append z25Ok
def z32 : Cubes := z26.append 40 z27
theorem z32Ok : Cover pMiddleOne .small 63 z32 :=
  z26Ok.append z27Ok
def z33 : Cubes := z28.append 4 z29
theorem z33Ok : Cover pMiddleOne .small 5 z33 :=
  z28Ok.append z29Ok
def z34 : Cubes := z30.append 132 z31
theorem z34Ok : Cover pMiddleOne .small 308 z34 :=
  z30Ok.append z31Ok
def z35 : Cubes := z32.append 63 z33
theorem z35Ok : Cover pMiddleOne .small 68 z35 :=
  z32Ok.append z33Ok
def z36 : Cubes := z34.append 308 z35
theorem z36Ok : Cover pMiddleOne .small 376 z36 :=
  z34Ok.append z35Ok
def z37 : Cubes := (q1xInput.drop 102)
theorem z37Ok : Cover pMiddleOne .small 74 z37 :=
  (q1xDone.slice (a:=102) (m:=74) (by decide +kernel)).cover
def z38 : Cubes := (q2xInput.drop 0)
theorem z38Ok : Cover pMiddleOne .small 31 z38 :=
  (q2xDone.slice (a:=0) (m:=31) (by decide +kernel)).cover
def z39 : Cubes := (q8xInput.drop 168)
theorem z39Ok : Cover pMiddleOne .small 8 z39 :=
  (q8xDone.slice (a:=168) (m:=8) (by decide +kernel)).cover
def z40 : Cubes := q9xInput
theorem z40Ok : Cover pMiddleOne .small 176 z40 :=
  q9xDone.cover
def z41 : Cubes := (q10xInput.drop 0)
theorem z41Ok : Cover pMiddleOne .small 15 z41 :=
  (q10xDone.slice (a:=0) (m:=15) (by decide +kernel)).cover
def z42 : Cubes := (q12xInput.drop 10)
theorem z42Ok : Cover pMiddleOne .small 17 z42 :=
  (q12xDone.slice (a:=10) (m:=17) (by decide +kernel)).cover
def z43 : Cubes := (q15xInput.drop 3)
theorem z43Ok : Cover pMiddleOne .small 3 z43 :=
  (q15xDone.slice (a:=3) (m:=3) (by decide +kernel)).cover
def z44 : Cubes := (q107xInput.drop 53)
theorem z44Ok : Cover pMiddleOne .small 103 z44 :=
  (q107xDone.slice (offset:=53) (m:=103) (by decide +kernel)).apply (z36Ok.routeTo (v:=(q107xLeft.drop 53)) (code:=0x0043003f003d003a0031002f0028002700230020001f001d001b0019001700150013012a01280125000c000b000a000800060004012301210153015201170115016e010f010d0109014a00f000ee0148012f014700eb014600ea00da00d8016500d700d3014100cf00c800c400c200c000b800ac00ab00a900a600a400a200a100a0009e009c009a00980096009400920090008e008c00880086015e00830081007f007c007900770075006f006e0068006600640062012c005f015d01350058005400520050004f015c004b0047) (by decide +kernel) (by decide +kernel)) (z36Ok.routeTo (v:=(q107xRight.drop 53)) (code:=0x00440040003e01570032003000350154002400220021001e001c001a001800160014012b0129000e000d00120011000900070005012401220120011f011801160113014c010e010a00f6000000ef0166010000ff00fe014b00fd00f200d9014900f100d4014200d0013f00c500c300c100b900bf00b300aa00b000a500a300ae00ad009f009d009b00990097009500930091008f008d00890087008b008a008200800085007a00780076007001390069006700650063006101380060013600590055005300510134004e01730048) (by decide +kernel) (by decide +kernel))
def z45 : Cubes := (q109xInput.drop 24)
theorem z45Ok : Cover pMiddleOne .small 59 z45 :=
  (q109xDone.slice (offset:=24) (m:=59) (by decide +kernel)).apply (z36Ok.routeTo (v:=(q109xLeft.drop 24)) (code:=0x003b003800370033002d002b00290025000f01260151011b0119000200010112016c0110010b010701050103010100fb00f900f400ec00e800e600e3014400e000de014300db00cb00c900bc00ba00b500b400b100af013b00a70084007d013a00730071006c006a0137005c005a0056004c00490045) (by decide +kernel) (by decide +kernel)) (z36Ok.routeTo (v:=(q109xRight.drop 24)) (code:=0x003c017201550034002e002c002a002600100127011d011c011a00030114014e0111014d010c010801060104010200fc00fa00f500ed00e900e700e400e200e100df00dd00dc00cc00ca00bd00bb00b6013c00b2015f012e00a8012d007e007b00740072006d006b005e005d005b0057004d004a0046) (by decide +kernel) (by decide +kernel))
def z46 : Cubes := (q111xInput.drop 4)
theorem z46Ok : Cover pMiddleOne .small 25 z46 :=
  (q111xDone.slice (offset:=4) (m:=25) (by decide +kernel)).apply (z36Ok.routeTo (v:=(q111xLeft.drop 4)) (code:=0x0042017501590158003901710170011e0150016d00f800f700f30168016700e500d600d500d200d100cd00c700c600be00b7) (by decide +kernel) (by decide +kernel)) (z36Ok.routeTo (v:=(q111xRight.drop 4)) (code:=0x015b0176015a0177015600360133016f0132014f016b016a0169013101300145016401630162014000ce0161013e013d0160) (by decide +kernel) (by decide +kernel))
def z47 : Cubes := (q113xInput.drop 2)
theorem z47Ok : Cover pMiddleOne .small 1 z47 :=
  (q113xDone.slice (offset:=2) (m:=1) (by decide +kernel)).apply (z36Ok.routeTo (v:=(q113xLeft.drop 2)) (code:=0x0174) (by decide +kernel) (by decide +kernel)) (z36Ok.routeTo (v:=(q113xRight.drop 2)) (code:=0x0041) (by decide +kernel) (by decide +kernel))
def z48 : Cubes := z37.append 74 z38
theorem z48Ok : Cover pMiddleOne .small 105 z48 :=
  z37Ok.append z38Ok
def z49 : Cubes := z39.append 8 z40
theorem z49Ok : Cover pMiddleOne .small 184 z49 :=
  z39Ok.append z40Ok
def z50 : Cubes := z41.append 15 z42
theorem z50Ok : Cover pMiddleOne .small 32 z50 :=
  z41Ok.append z42Ok
def z51 : Cubes := z43.append 3 z44
theorem z51Ok : Cover pMiddleOne .small 106 z51 :=
  z43Ok.append z44Ok
def z52 : Cubes := z45.append 59 z46
theorem z52Ok : Cover pMiddleOne .small 84 z52 :=
  z45Ok.append z46Ok
def z53 : Cubes := z48.append 105 z49
theorem z53Ok : Cover pMiddleOne .small 289 z53 :=
  z48Ok.append z49Ok
def z54 : Cubes := z50.append 32 z51
theorem z54Ok : Cover pMiddleOne .small 138 z54 :=
  z50Ok.append z51Ok
def z55 : Cubes := z52.append 84 z47
theorem z55Ok : Cover pMiddleOne .small 85 z55 :=
  z52Ok.append z47Ok
def z56 : Cubes := z53.append 289 z54
theorem z56Ok : Cover pMiddleOne .small 427 z56 :=
  z53Ok.append z54Ok
def z57 : Cubes := z56.append 427 z55
theorem z57Ok : Cover pMiddleOne .small 512 z57 :=
  z56Ok.append z55Ok
def z58 : Cubes := (q2xInput.drop 31)
theorem z58Ok : Cover pMiddleOne .small 145 z58 :=
  (q2xDone.slice (a:=31) (m:=145) (by decide +kernel)).cover
def z59 : Cubes := (q3xInput.drop 0)
theorem z59Ok : Cover pMiddleOne .small 3 z59 :=
  (q3xDone.slice (a:=0) (m:=3) (by decide +kernel)).cover
def z60 : Cubes := (q10xInput.drop 15)
theorem z60Ok : Cover pMiddleOne .small 121 z60 :=
  (q10xDone.slice (a:=15) (m:=121) (by decide +kernel)).cover
def z61 : Cubes := (q12xInput.drop 27)
theorem z61Ok : Cover pMiddleOne .small 29 z61 :=
  (q12xDone.slice (a:=27) (m:=29) (by decide +kernel)).cover
def z62 : Cubes := (q15xInput.drop 6)
theorem z62Ok : Cover pMiddleOne .small 2 z62 :=
  (q15xDone.slice (a:=6) (m:=2) (by decide +kernel)).cover
def z63 : Cubes := (q107xInput.drop 156)
theorem z63Ok : Cover pMiddleOne .small 114 z63 :=
  (q107xDone.slice (offset:=156) (m:=114) (by decide +kernel)).apply (z57Ok.routeTo (v:=(q107xLeft.drop 156)) (code:=0x0066006501aa0062005f005c01e30058005501e101df0050004e004b004900430041003f003d003b00390035003300310030002e002b002700250023001f001d012d012b012701260125012300150199001201dc00100009011d011b01d900070004013d01d6011801d101cd01f30112010f01f101f0013a01c901c801c701c501c301ed00fd00fc00fa01c100ec00e401bf01be00db00d700d601b900c900c800c600c400c200bd00bb00b900b700b300b20161013500aa00a800a600a3009d009a0096008c01b401b20081007f01af007a007800750130014a01480072006e006c006b) (by decide +kernel) (by decide +kernel)) (z57Ok.routeTo (v:=(q107xRight.drop 156)) (code:=0x00670068006400630060005d01e40059005a01f901e00057004f004c004a004400420040003e003c003a0036003400320038002f00370028002600240020001e012f012c01280016012e0124001c001400130198001a000a011e011c01da00080005019001f5011901d201ce01f40001018501d501d4011301ca01cc01f201c601c401ee00fe010e00fb01c200ed00e501c001e600dc00d800e601bc00ca00de00da00d900c300be00bc00ba00b800b40166016500ad00ab00a900a700a4009e00a20097008d01b501b30082008701b0008000790076007401ae01490073006f006d01ab) (by decide +kernel) (by decide +kernel))
def z64 : Cubes := (q109xInput.drop 83)
theorem z64Ok : Cover pMiddleOne .small 73 z64 :=
  (q109xDone.slice (offset:=83) (m:=73) (by decide +kernel)).apply (z57Ok.routeTo (v:=(q109xLeft.drop 83)) (code:=0x0143014201a901fc01a801e501e201a601a50051004d00470046004501a0002c019d012901dd000e018f0121011f00030002018a01140184010c010a01cb018001050103010200f800f600f301e800ee017300e900e700df017100d3016f00cf00cd016d016a016800c5016400bf00b000ae00a1015b009b00980095009101560083007d014f007c00770070014501440069) (by decide +kernel) (by decide +kernel)) (z57Ok.routeTo (v:=(q109xRight.drop 83)) (code:=0x01fe01fd006101ff005e005b005600540053005201a4004801de01a201a1002d001b012a0011000f01f80122012001d801d701f60115013c010d010b010901080139017d017c00f900f700f401e9017400eb00ea00e800e000d500d400d100d000ce00cb016b0169016700c100c000b100af015e009f009c0099015a0092008b0084007e0133014d014b014601ad01ac006a) (by decide +kernel) (by decide +kernel))
def z65 : Cubes := (q111xInput.drop 29)
theorem z65Ok : Cover pMiddleOne .small 68 z65 :=
  (q111xDone.slice (offset:=29) (m:=68) (by decide +kernel)).apply (z57Ok.routeTo (v:=(q111xLeft.drop 29)) (code:=0x01fa01a30029002200210019001800170196000d000c0192000b018d01f701db011a0006018801870117011601110000018301810107010601040101010000ff017801ec01eb01ea00f0017600ef01e700e200e100dd01ba00d200cc00c700b600b500ac00a5015d00a0009400930090008f008e008a00880154015200860085014e01b1007b0071) (by decide +kernel) (by decide +kernel)) (z57Ok.routeTo (v:=(q111xRight.drop 29)) (code:=0x01a70140002a019f019e019c019b019a01970195019401930191018e013f013e018c018b018901d301d001cf01860110013b0182017f017e01ef017b017a0179013800f500f2017700f10137017500e3017201bd01bb01360170016e016c016301620160015f01b8015c01b7015901b60158015701550089013401530151015001320131014c0147) (by decide +kernel) (by decide +kernel))
def z66 : Cubes := (q113xInput.drop 3)
theorem z66Ok : Cover pMiddleOne .small 1 z66 :=
  (q113xDone.slice (offset:=3) (m:=1) (by decide +kernel)).apply (z57Ok.routeTo (v:=(q113xLeft.drop 3)) (code:=0x01fb) (by decide +kernel) (by decide +kernel)) (z57Ok.routeTo (v:=(q113xRight.drop 3)) (code:=0x0141) (by decide +kernel) (by decide +kernel))
def z67 : Cubes := z58.append 145 z59
theorem z67Ok : Cover pMiddleOne .small 148 z67 :=
  z58Ok.append z59Ok
def z68 : Cubes := z60.append 121 z61
theorem z68Ok : Cover pMiddleOne .small 150 z68 :=
  z60Ok.append z61Ok
def z69 : Cubes := z62.append 2 z63
theorem z69Ok : Cover pMiddleOne .small 116 z69 :=
  z62Ok.append z63Ok
def z70 : Cubes := z64.append 73 z65
theorem z70Ok : Cover pMiddleOne .small 141 z70 :=
  z64Ok.append z65Ok
def z71 : Cubes := z67.append 148 z68
theorem z71Ok : Cover pMiddleOne .small 298 z71 :=
  z67Ok.append z68Ok
def z72 : Cubes := z69.append 116 z70
theorem z72Ok : Cover pMiddleOne .small 257 z72 :=
  z69Ok.append z70Ok
def z73 : Cubes := z71.append 298 z72
theorem z73Ok : Cover pMiddleOne .small 555 z73 :=
  z71Ok.append z72Ok
def z74 : Cubes := z73.append 555 z66
theorem z74Ok : Cover pMiddleOne .small 556 z74 :=
  z73Ok.append z66Ok
def z75 : Cubes := (q3xInput.drop 3)
theorem z75Ok : Cover pMiddleOne .small 169 z75 :=
  (q3xDone.slice (a:=3) (m:=169) (by decide +kernel)).cover
def z76 : Cubes := (q10xInput.drop 136)
theorem z76Ok : Cover pMiddleOne .small 40 z76 :=
  (q10xDone.slice (a:=136) (m:=40) (by decide +kernel)).cover
def z77 : Cubes := (q11xInput.drop 0)
theorem z77Ok : Cover pMiddleOne .small 16 z77 :=
  (q11xDone.slice (a:=0) (m:=16) (by decide +kernel)).cover
def z78 : Cubes := (q12xInput.drop 56)
theorem z78Ok : Cover pMiddleOne .small 15 z78 :=
  (q12xDone.slice (a:=56) (m:=15) (by decide +kernel)).cover
def z79 : Cubes := (q15xInput.drop 8)
theorem z79Ok : Cover pMiddleOne .small 6 z79 :=
  (q15xDone.slice (a:=8) (m:=6) (by decide +kernel)).cover
def z80 : Cubes := (q107xInput.drop 270)
theorem z80Ok : Cover pMiddleOne .small 82 z80 :=
  (q107xDone.slice (offset:=270) (m:=82) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q107xLeft.drop 270)) (code:=0x0092008f008e019d008001e001de01930191007a007801d9006c006b010b0061005f01860059005600520050004c0049003f003d003b003900360033002f002b002a0176017501d40019001800120215000700ff000401ca00fb00fa00f401c201c1011b01bc015602030119011800df01b901b601b301b200d700d301b000cc01ae011300c300c100b600b200b000aa011000a801a5010f00a1009e009a019f00960094) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q107xRight.drop 270)) (code:=0x0093009100900129008101e101df01940192007b007901da006d0074010c00620060005e006a006900530051004d004a0040003e003c003a0037003400300043017f0177002101d6001a002900260216000d000a000901cc0003010000f501c3020900eb01bd0208020700e8015100e001bb01b701b4014d00d800d401b100cd01af00c700c400c200b700b300b100ab013700ad01a600a600a200a9009b01a0019e0095) (by decide +kernel) (by decide +kernel))
def z81 : Cubes := (q109xInput.drop 156)
theorem z81Ok : Cover pMiddleOne .small 125 z81 :=
  (q109xDone.slice (offset:=156) (m:=125) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q109xLeft.drop 156)) (code:=0x019b008a01e40086022b008501e201980197008201950076018f00730071006f018d018b0189006800670065006301830057004e018100470041003800310027017d010801040023017b01790178001f02220220021e0017001500130010021d01d101d00171021a000e016d000b016b016901670008021300050163021201c901c7020f01c6020e015f015d020c020b00f90001000000f2020400f000ec00e9020100e600e400e300e100dd01fd014f00dc00db00da00d900d500d1014701fa00ce014101f800cb00c801f6013e00c601aa013c01f400b900b801a701f000b401ee01ed01eb00ae00ac01ea01e800a40134009d0132013001e7) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q109xRight.drop 156)) (code:=0x008c008b0088008701e3019900840083022a0196007f00770190018e00720070006e018c018a018801870066006401d70058004f004b00480042010a00320028010901270105002401d501030102002001740221021f017200160014001101d20101021c021b016f016e0219000c01cd016a0168016602140006016401cb00fe01620210011e01610160015e020d015c015b000200f800f301c000f1015700ea015400e70153015200e200de015001b5014e01fc014c014b00d600d2014801fb014601420140013f00c901f701ac0112013d00be01f500ba01f2013b013a01ef0111013901ec00af013801a4013600a500a00133010d0131012f) (by decide +kernel) (by decide +kernel))
def z82 : Cubes := (q111xInput.drop 97)
theorem z82Ok : Cover pMiddleOne .small 69 z82 :=
  (q111xDone.slice (offset:=97) (m:=69) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q111xLeft.drop 97)) (code:=0x008d0089007e007d007c00750185018401d8022801820054018002270226017e022502240223002501060022001d001c001b000f01cf01ce016c021802170165021101c800fd00fc00f700f6020a0206020500ef00ed01be020200e501ba01fe01b8014900cf0145014401f900ca00c500bf00bd00bc00bb01f100a701e900a3009f009c009900980097) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q111xRight.drop 97)) (code:=0x019c019a01dd01dc022901db005d005c0128005b005a00550046004500440035002e002d002c0107017c017a001e017301d301700126012501240123012201210120011f01c501c4015a0159011d0158011c01bf00ee011a01550200011701ff0116014a00d001150114014301ad01ab00c001a901a801f300b501a3010e013501a201a1012e012d012c) (by decide +kernel) (by decide +kernel))
def z83 : Cubes := (q113xInput.drop 4)
theorem z83Ok : Cover pMiddleOne .small 2 z83 :=
  (q113xDone.slice (offset:=4) (m:=2) (by decide +kernel)).apply (z74Ok.routeTo (v:=(q113xLeft.drop 4)) (code:=0x01e601e5) (by decide +kernel) (by decide +kernel)) (z74Ok.routeTo (v:=(q113xRight.drop 4)) (code:=0x012b012a) (by decide +kernel) (by decide +kernel))
def z84 : Cubes := z75.append 169 z76
theorem z84Ok : Cover pMiddleOne .small 209 z84 :=
  z75Ok.append z76Ok
def z85 : Cubes := z77.append 16 z78
theorem z85Ok : Cover pMiddleOne .small 31 z85 :=
  z77Ok.append z78Ok
def z86 : Cubes := z79.append 6 z80
theorem z86Ok : Cover pMiddleOne .small 88 z86 :=
  z79Ok.append z80Ok
def z87 : Cubes := z81.append 125 z82
theorem z87Ok : Cover pMiddleOne .small 194 z87 :=
  z81Ok.append z82Ok
def z88 : Cubes := z84.append 209 z85
theorem z88Ok : Cover pMiddleOne .small 240 z88 :=
  z84Ok.append z85Ok
def z89 : Cubes := z86.append 88 z87
theorem z89Ok : Cover pMiddleOne .small 282 z89 :=
  z86Ok.append z87Ok
def z90 : Cubes := z88.append 240 z89
theorem z90Ok : Cover pMiddleOne .small 522 z90 :=
  z88Ok.append z89Ok
def z91 : Cubes := z90.append 522 z83
theorem z91Ok : Cover pMiddleOne .small 524 z91 :=
  z90Ok.append z83Ok
def z92 : Cubes := (q3xInput.drop 172)
theorem z92Ok : Cover pMiddleOne .small 4 z92 :=
  (q3xDone.slice (a:=172) (m:=4) (by decide +kernel)).cover
def z93 : Cubes := (q4xInput.drop 0)
theorem z93Ok : Cover pMiddleOne .small 141 z93 :=
  (q4xDone.slice (a:=0) (m:=141) (by decide +kernel)).cover
def z94 : Cubes := (q11xInput.drop 16)
theorem z94Ok : Cover pMiddleOne .small 42 z94 :=
  (q11xDone.slice (a:=16) (m:=42) (by decide +kernel)).cover
def z95 : Cubes := (q12xInput.drop 71)
theorem z95Ok : Cover pMiddleOne .small 21 z95 :=
  (q12xDone.slice (a:=71) (m:=21) (by decide +kernel)).cover
def z96 : Cubes := (q13xInput.drop 0)
theorem z96Ok : Cover pMiddleOne .small 5 z96 :=
  (q13xDone.slice (a:=0) (m:=5) (by decide +kernel)).cover
def z97 : Cubes := (q14xInput.drop 0)
theorem z97Ok : Cover pMiddleOne .small 14 z97 :=
  (q14xDone.slice (a:=0) (m:=14) (by decide +kernel)).cover
def z98 : Cubes := (q15xInput.drop 14)
theorem z98Ok : Cover pMiddleOne .small 3 z98 :=
  (q15xDone.slice (a:=14) (m:=3) (by decide +kernel)).cover
def z99 : Cubes := (q107xInput.drop 352)
theorem z99Ok : Cover pMiddleOne .small 124 z99 :=
  (q107xDone.slice (offset:=352) (m:=124) (by decide +kernel)).apply (z91Ok.routeTo (v:=(q107xLeft.drop 352)) (code:=0x00a700a400a2009e009c0099020a008f008e008b008a01bc01bb0087008500830081007f007d00780076020500710063006201b6005f005e005d005c01b301b2013b005b0059005800560054004c004a01380047020200440040003e003c012f012e012d012c012a01a60129002e01f901f801f7002c00290028002701a301f501f3019c019a0021001d019301ee018d018c0120018b018a0189001200110010000f018601e8017f01e6017d000901e40006000400db01dd01120174017300d9016d016b016900d200ce01080163016201d300c80106015e015800c500c300c100bb01540153015201510150010000b400b201c600ae00aa) (by decide +kernel) (by decide +kernel)) (z91Ok.routeTo (v:=(q107xRight.drop 352)) (code:=0x00a800a500a3009f009d009a020b009600950092009101c001bf00900086008400820080007e00790077020600720070006f006e006b006a0069006801b80204006700660065006400570055004d004b00490048020301340041003f003d003b003a01320039013001a90037003601fd01fc01fb003400310030002f01a401f6019d0124019b0022001e019401ef0195019201f001910190018f001300190018001701870185018001e7017e000a01e50007000500dc01e201e1017801770003016e016c016a00d300cf016701660165016400cc0160015f015900c600c400c200bc01570156015500be00bd010200b500b300b100b000ad) (by decide +kernel) (by decide +kernel))
def z100 : Cubes := (q109xInput.drop 281)
theorem z100Ok : Cover pMiddleOne .small 68 z100 :=
  (q109xDone.slice (offset:=281) (m:=68) (by decide +kernel)).apply (z91Ok.routeTo (v:=(q109xLeft.drop 281)) (code:=0x014701460145020900f00093008c007b0143006c00600052005001ff0043004201ab003201a701fa002a019f019e00250020001f001a01ed01eb0015011d00ea011c000d01e3011701df01750115011300e7017201db016f01da010e010c00d701d800cd01d501d4010401ce00bf01cd010100fd01cb01ca014c00b800b7014901c801c700ab00f6) (by decide +kernel) (by decide +kernel)) (z91Ok.routeTo (v:=(q109xRight.drop 281)) (code:=0x00a600a100a0009b02080094008d007c007a006d006100530051020001fe01330038003300df012b002b00de00dd012201210196001b00ec01ec01ea011e00eb01e9011a0179011801e0011601de011400e801dc01700110010f01d9010d00d8010901d701d60107010501cf00c0010300ba00fe00fc014d00fb00b901c9014a014800f900ac00a9) (by decide +kernel) (by decide +kernel))
def z101 : Cubes := (q111xInput.drop 166)
theorem z101Ok : Cover pMiddleOne .small 66 z101 :=
  (q111xDone.slice (offset:=166) (m:=66) (by decide +kernel)).apply (z91Ok.routeTo (v:=(q111xLeft.drop 166)) (code:=0x01c3009701c101bd008801ba0207013f0074007301b901b701b4005a01b000e001af01ae013601ad0046004501aa00350127002d01a101f4012500260123019900240023001c0016001401830181000e017c000c000b0008000200010000011100d500d400d100d000ca00c901d201d101d000c700ff01cc014e00b6014b00af01c500f7) (by decide +kernel) (by decide +kernel)) (z91Ok.routeTo (v:=(q111xRight.drop 166)) (code:=0x01c4009801c201be00890142014101400075013e013d013c01b5013a01b10139004f004e01370201013501ac013101a8012801a501a201a0012601f201f100ed01980197018e011f018801840182011b00e9017b017a0119017600da017100e600d6010b0168010a00cb0161015d015c015b015a00e5014f00e400fa00e300f800e200e1) (by decide +kernel) (by decide +kernel))
def z102 : Cubes := (q113xInput.drop 6)
theorem z102Ok : Cover pMiddleOne .small 4 z102 :=
  (q113xDone.slice (offset:=6) (m:=4) (by decide +kernel)).apply (z91Ok.routeTo (v:=(q113xLeft.drop 6)) (code:=0x00f400ef014400ee) (by decide +kernel) (by decide +kernel)) (z91Ok.routeTo (v:=(q113xRight.drop 6)) (code:=0x00f500f300f200f1) (by decide +kernel) (by decide +kernel))
def z103 : Cubes := z92.append 4 z93
theorem z103Ok : Cover pMiddleOne .small 145 z103 :=
  z92Ok.append z93Ok
def z104 : Cubes := z94.append 42 z95
theorem z104Ok : Cover pMiddleOne .small 63 z104 :=
  z94Ok.append z95Ok
def z105 : Cubes := z96.append 5 z97
theorem z105Ok : Cover pMiddleOne .small 19 z105 :=
  z96Ok.append z97Ok
def z106 : Cubes := z98.append 3 z99
theorem z106Ok : Cover pMiddleOne .small 127 z106 :=
  z98Ok.append z99Ok
def z107 : Cubes := z100.append 68 z101
theorem z107Ok : Cover pMiddleOne .small 134 z107 :=
  z100Ok.append z101Ok
def z108 : Cubes := z103.append 145 z104
theorem z108Ok : Cover pMiddleOne .small 208 z108 :=
  z103Ok.append z104Ok
def z109 : Cubes := z105.append 19 z106
theorem z109Ok : Cover pMiddleOne .small 146 z109 :=
  z105Ok.append z106Ok
def z110 : Cubes := z107.append 134 z102
theorem z110Ok : Cover pMiddleOne .small 138 z110 :=
  z107Ok.append z102Ok
def z111 : Cubes := z108.append 208 z109
theorem z111Ok : Cover pMiddleOne .small 354 z111 :=
  z108Ok.append z109Ok
def z112 : Cubes := z111.append 354 z110
theorem z112Ok : Cover pMiddleOne .small 492 z112 :=
  z111Ok.append z110Ok
def z113 : Cubes := (q4xInput.drop 141)
theorem z113Ok : Cover pMiddleOne .small 35 z113 :=
  (q4xDone.slice (a:=141) (m:=35) (by decide +kernel)).cover
def z114 : Cubes := (q5xInput.drop 0)
theorem z114Ok : Cover pMiddleOne .small 86 z114 :=
  (q5xDone.slice (a:=0) (m:=86) (by decide +kernel)).cover
def z115 : Cubes := (q11xInput.drop 58)
theorem z115Ok : Cover pMiddleOne .small 21 z115 :=
  (q11xDone.slice (a:=58) (m:=21) (by decide +kernel)).cover
def z116 : Cubes := (q12xInput.drop 92)
theorem z116Ok : Cover pMiddleOne .small 11 z116 :=
  (q12xDone.slice (a:=92) (m:=11) (by decide +kernel)).cover
def z117 : Cubes := (q13xInput.drop 5)
theorem z117Ok : Cover pMiddleOne .small 10 z117 :=
  (q13xDone.slice (a:=5) (m:=10) (by decide +kernel)).cover
def z118 : Cubes := (q14xInput.drop 14)
theorem z118Ok : Cover pMiddleOne .small 22 z118 :=
  (q14xDone.slice (a:=14) (m:=22) (by decide +kernel)).cover
def z119 : Cubes := (q15xInput.drop 17)
theorem z119Ok : Cover pMiddleOne .small 2 z119 :=
  (q15xDone.slice (a:=17) (m:=2) (by decide +kernel)).cover
def z120 : Cubes := (q16xInput.drop 0)
theorem z120Ok : Cover pMiddleOne .small 1 z120 :=
  (q16xDone.slice (a:=0) (m:=1) (by decide +kernel)).cover
def z121 : Cubes := (q107xInput.drop 476)
theorem z121Ok : Cover pMiddleOne .small 36 z121 :=
  (q107xDone.slice (offset:=476) (m:=36) (by decide +kernel)).apply (z112Ok.routeTo (v:=(q107xLeft.drop 476)) (code:=0x0114000d010f01c101bf01bd000a00d700d60180017f017c0003017a017801b700c3017201b200b2017101af017000aa00a800a500be00a00169009e0167009a00bc01a600920091) (by decide +kernel) (by decide +kernel)) (z112Ok.routeTo (v:=(q107xRight.drop 476)) (code:=0x018b000f018501c2018401be000b00d900d80183018201810006017b0179017600fd01750174000001b101b001ae00af00a900a600f200a4016a009f0168009b016601a701630094) (by decide +kernel) (by decide +kernel))
def z122 : Cubes := (q108xInput.drop 0)
theorem z122Ok : Cover pMiddleOne .small 60 z122 :=
  (q108xDone.slice (offset:=0) (m:=60) (by decide +kernel)).apply (z112Ok.routeTo (v:=(q108xLeft.drop 0)) (code:=0x008f008700850081007a00780072006f006b00670065005f01e701a10052019f01e401e3004a019d01e101de003e003c019b01db01d9002e002d00ba019901d6019801d2019600250024002301350134001f00de00dd0193019201ce0191001a001701cc018f01c901c801c60014018c00100189018801c3) (by decide +kernel) (by decide +kernel)) (z112Ok.routeTo (v:=(q108xRight.drop 0)) (code:=0x0090008800860082007b007900730071007000680066006001a201e6005901a001e500580057019e01e201df003f003d019c01dd01dc003900380028019a01d701d401d301970026013e00320030002f002000e200e1019501d101d00194001d001c01cd019001ca018e01c70015018d0011011c011b01c5) (by decide +kernel) (by decide +kernel))
def z123 : Cubes := (q109xInput.drop 349)
theorem z123Ok : Cover pMiddleOne .small 68 z123 :=
  (q109xDone.slice (offset:=349) (m:=68) (by decide +kernel)).apply (z112Ok.routeTo (v:=(q109xLeft.drop 349)) (code:=0x008d008b00890083007f007c00e50076007400e4006d00e3005a004b0045014c003a003601d8002b0029013700b9002100b800dc0131012d012b012901cf00b70125001800b60012018a000c018601bc0008000701050005000401b8017300fa00b000ad00f700ab016e00bf016d00ef00ed01ad01ac01ab009d009c00ea0097009501a800e700e6) (by decide +kernel) (by decide +kernel)) (z112Ok.routeTo (v:=(q109xRight.drop 349)) (code:=0x008e008c008a00840080007d01eb0077007501ea006e015b005b0154004601e0003b00370031002c002a01d500220133001e00d20132012e012c012a01280019012601240013011d00cd011100cb010a01090108017d01ba010200c700fc00fb00b100ae00c200f4016f00c000f100f000ee00bd016c016b01aa01a9009900e90096016400e80093) (by decide +kernel) (by decide +kernel))
def z124 : Cubes := (q111xInput.drop 232)
theorem z124Ok : Cover pMiddleOne .small 82 z124 :=
  (q111xDone.slice (offset:=232) (m:=82) (by decide +kernel)).apply (z112Ok.routeTo (v:=(q111xLeft.drop 232)) (code:=0x007e0160015f01a3006901e800630061015d005d005c00550053015a004f004e004d004c01550048004701510044004300420041004001490148014601440142014000340033013c013a0138002700e000df012f001b012201210120011f001600db00da011a0118011601c4000e01120110010d01c0000901bb017e0106010301b9010000ff0002000101b501b401b300b400b300f600ac00a700a300d500a100980162) (by decide +kernel) (by decide +kernel)) (z112Ok.routeTo (v:=(q111xRight.drop 232)) (code:=0x016101a5006c01a4006a01e900640062015e005e015c005600540051005001590158015701560049015301520150014f014e014d014b014a0035014701450143014101da013f013d013b0139013600d400d301300127012301cb00cf00ce011e00d100d000cc0119011701150113018700ca010e010c010b010700c900c8010400b50101017701b600fe00c600c500c400f900f800c100f500f300ec00a200eb016500bb) (by decide +kernel) (by decide +kernel))
def z125 : Cubes := z113.append 35 z114
theorem z125Ok : Cover pMiddleOne .small 121 z125 :=
  z113Ok.append z114Ok
def z126 : Cubes := z115.append 21 z116
theorem z126Ok : Cover pMiddleOne .small 32 z126 :=
  z115Ok.append z116Ok
def z127 : Cubes := z117.append 10 z118
theorem z127Ok : Cover pMiddleOne .small 32 z127 :=
  z117Ok.append z118Ok
def z128 : Cubes := z119.append 2 z120
theorem z128Ok : Cover pMiddleOne .small 3 z128 :=
  z119Ok.append z120Ok
def z129 : Cubes := z121.append 36 z122
theorem z129Ok : Cover pMiddleOne .small 96 z129 :=
  z121Ok.append z122Ok
def z130 : Cubes := z123.append 68 z124
theorem z130Ok : Cover pMiddleOne .small 150 z130 :=
  z123Ok.append z124Ok
def z131 : Cubes := z125.append 121 z126
theorem z131Ok : Cover pMiddleOne .small 153 z131 :=
  z125Ok.append z126Ok
def z132 : Cubes := z127.append 32 z128
theorem z132Ok : Cover pMiddleOne .small 35 z132 :=
  z127Ok.append z128Ok
def z133 : Cubes := z129.append 96 z130
theorem z133Ok : Cover pMiddleOne .small 246 z133 :=
  z129Ok.append z130Ok
def z134 : Cubes := z131.append 153 z132
theorem z134Ok : Cover pMiddleOne .small 188 z134 :=
  z131Ok.append z132Ok
def z135 : Cubes := z134.append 188 z133
theorem z135Ok : Cover pMiddleOne .small 434 z135 :=
  z134Ok.append z133Ok
def z136 : Cubes := (q5xInput.drop 86)
theorem z136Ok : Cover pMiddleOne .small 58 z136 :=
  (q5xDone.slice (a:=86) (m:=58) (by decide +kernel)).cover
def z137 : Cubes := (q11xInput.drop 79)
theorem z137Ok : Cover pMiddleOne .small 7 z137 :=
  (q11xDone.slice (a:=79) (m:=7) (by decide +kernel)).cover
def z138 : Cubes := (q12xInput.drop 103)
theorem z138Ok : Cover pMiddleOne .small 8 z138 :=
  (q12xDone.slice (a:=103) (m:=8) (by decide +kernel)).cover
def z139 : Cubes := (q13xInput.drop 15)
theorem z139Ok : Cover pMiddleOne .small 3 z139 :=
  (q13xDone.slice (a:=15) (m:=3) (by decide +kernel)).cover
def z140 : Cubes := (q14xInput.drop 36)
theorem z140Ok : Cover pMiddleOne .small 10 z140 :=
  (q14xDone.slice (a:=36) (m:=10) (by decide +kernel)).cover
def z141 : Cubes := (q16xInput.drop 1)
theorem z141Ok : Cover pMiddleOne .small 1 z141 :=
  (q16xDone.slice (a:=1) (m:=1) (by decide +kernel)).cover
def z142 : Cubes := (q108xInput.drop 60)
theorem z142Ok : Cover pMiddleOne .small 60 z142 :=
  (q108xDone.slice (offset:=60) (m:=60) (by decide +kernel)).apply (z135Ok.routeTo (v:=(q108xLeft.drop 60)) (code:=0x007500600119005d00540117011201110039014e014b00fe018e00f900f801490148002b00e500220021013d00e4013c001e001d00150139017900db00da00d90176001400130012000e01710008016b0004000200ad00ac00ab00a700c700a6009101290124012200820081011e008e007e00bb007c007a) (by decide +kernel) (by decide +kernel)) (z135Ok.routeTo (v:=(q108xRight.drop 60)) (code:=0x0076006700640063005b0058004d004c003a014f014c003301960101018f014d0100002f00ed00ec00270140013f013e001f0023001a013b017f00e100e000df017b001900180017000f0175000b016c0005000300b200b100b000aa00c800a90087012b01250123008400a50161012000a4007d0160007b) (by decide +kernel) (by decide +kernel))
def z143 : Cubes := (q109xInput.drop 417)
theorem z143Ok : Cover pMiddleOne .small 95 z143 :=
  (q109xDone.slice (offset:=417) (m:=95) (by decide +kernel)).apply (z135Ok.routeTo (v:=(q109xLeft.drop 417)) (code:=0x015e00a1006f006d006b0069011a00650061005e005701b1015a01b0004e011401ae01ad00ba01ab0110010f01a700b901a501a401a2010b01a0010a003b019d019c019a01070198010600380103019301920190003200fc018c00fb018b002e0147018800ef0141018700260024009700ea00e701820020008d017e017c00dc0177008c00b500d5017300d2016d000600ae008b00cf00ce01680001008a0000016700ca0166008900c6009200c5008500c401260121011f00be00bc00a3) (by decide +kernel) (by decide +kernel)) (z135Ok.routeTo (v:=(q109xRight.drop 417)) (code:=0x0071015d0070006e006c006a006800660062005f0118015b00560158004f004b01af011301ac004501aa01a901a8015301a6010d01a3010c01a1019f003c019e0151019b0108019901500197019501940102019100ff00fd018d014a00fa00f3002a014500f0014200ee00eb002500980186018300e600e3001c00e2017d00dd01780011000d00d601740132016e000700af016a00940131016900cc012f012e012d00cb00c9012c01650093012a01630162009000c00080011c00bd0079) (by decide +kernel) (by decide +kernel))
def z144 : Cubes := (q110xInput.drop 0)
theorem z144Ok : Cover pMiddleOne .small 4 z144 :=
  (q110xDone.slice (offset:=0) (m:=4) (by decide +kernel)).apply (z135Ok.routeTo (v:=(q110xLeft.drop 0)) (code:=0x00770073011b00a2) (by decide +kernel) (by decide +kernel)) (z135Ok.routeTo (v:=(q110xRight.drop 0)) (code:=0x007800740072015f) (by decide +kernel) (by decide +kernel))
def z145 : Cubes := (q111xInput.drop 314)
theorem z145Ok : Cover pMiddleOne .small 58 z145 :=
  (q111xDone.slice (offset:=314) (m:=58) (by decide +kernel)).apply (z135Ok.routeTo (v:=(q111xLeft.drop 314)) (code:=0x005c005900550052005100500115004a00480046010e004300410040003e003d003700360034003000f600f4002c018a018900f200f100b80143018500e80181018000b700b600de00160137001000d800d700b400b301720134000a00d300d1017000d000cd00a80127008600c2008300bf007f) (by decide +kernel) (by decide +kernel)) (z135Ok.routeTo (v:=(q111xRight.drop 314)) (code:=0x015c005a015900530116015701560155004900470154004400420152003f0109010501040035003100f700f5002d0029002800a0009f0146014400e90184001b009e009d009c017a013a01380136000c009b009a0099013500d40133000900960095016f013000880128016400c300c1008f011d) (by decide +kernel) (by decide +kernel))
def z146 : Cubes := z136.append 58 z137
theorem z146Ok : Cover pMiddleOne .small 65 z146 :=
  z136Ok.append z137Ok
def z147 : Cubes := z138.append 8 z139
theorem z147Ok : Cover pMiddleOne .small 11 z147 :=
  z138Ok.append z139Ok
def z148 : Cubes := z140.append 10 z141
theorem z148Ok : Cover pMiddleOne .small 11 z148 :=
  z140Ok.append z141Ok
def z149 : Cubes := z142.append 60 z143
theorem z149Ok : Cover pMiddleOne .small 155 z149 :=
  z142Ok.append z143Ok
def z150 : Cubes := z144.append 4 z145
theorem z150Ok : Cover pMiddleOne .small 62 z150 :=
  z144Ok.append z145Ok
def z151 : Cubes := z146.append 65 z147
theorem z151Ok : Cover pMiddleOne .small 76 z151 :=
  z146Ok.append z147Ok
def z152 : Cubes := z148.append 11 z149
theorem z152Ok : Cover pMiddleOne .small 166 z152 :=
  z148Ok.append z149Ok
def z153 : Cubes := z151.append 76 z152
theorem z153Ok : Cover pMiddleOne .small 242 z153 :=
  z151Ok.append z152Ok
def z154 : Cubes := z153.append 242 z150
theorem z154Ok : Cover pMiddleOne .small 304 z154 :=
  z153Ok.append z150Ok
def z155 : Cubes := (q5xInput.drop 144)
theorem z155Ok : Cover pMiddleOne .small 27 z155 :=
  (q5xDone.slice (a:=144) (m:=27) (by decide +kernel)).cover
def z156 : Cubes := (q11xInput.drop 86)
theorem z156Ok : Cover pMiddleOne .small 1 z156 :=
  (q11xDone.slice (a:=86) (m:=1) (by decide +kernel)).cover
def z157 : Cubes := (q12xInput.drop 111)
theorem z157Ok : Cover pMiddleOne .small 5 z157 :=
  (q12xDone.slice (a:=111) (m:=5) (by decide +kernel)).cover
def z158 : Cubes := (q13xInput.drop 18)
theorem z158Ok : Cover pMiddleOne .small 4 z158 :=
  (q13xDone.slice (a:=18) (m:=4) (by decide +kernel)).cover
def z159 : Cubes := (q14xInput.drop 46)
theorem z159Ok : Cover pMiddleOne .small 1 z159 :=
  (q14xDone.slice (a:=46) (m:=1) (by decide +kernel)).cover
def z160 : Cubes := (q108xInput.drop 120)
theorem z160Ok : Cover pMiddleOne .small 69 z160 :=
  (q108xDone.slice (offset:=120) (m:=69) (by decide +kernel)).apply (z154Ok.routeTo (v:=(q108xLeft.drop 120)) (code:=0x0038002e00eb00e8012f0020012c012b00e4012a00e3001a00de00dd00dc00db012500da0018008a00d200d100d000cf00ce00cd00cc008800c600c500c400c300c20119001100b900b800b700b6007a000e00b200b1010a0109006e000a00ac00fe00ab00aa0005006900a3004200a0009f009e0051009d0098006000f900f8005f0096005800570093) (by decide +kernel) (by decide +kernel)) (z154Ok.routeTo (v:=(q108xRight.drop 120)) (code:=0x0039002f00ec00ea00e90024012e00e700e600e5008e001c00e2012800e100e000df001b0019001700d900d800d700d600d500d40122008900cb00ca00c900c800c7011c001200c000be00bd00bc00bb000f00b400b3010c010b0078000c00ae0103010200080007006c00a800a700fd00a500a4004000a2006100fb00fa009a0099009700950094003a) (by decide +kernel) (by decide +kernel))
def z161 : Cubes := (q110xInput.drop 4)
theorem z161Ok : Cover pMiddleOne .small 51 z161 :=
  (q110xDone.slice (offset:=4) (m:=51) (by decide +kernel)).apply (z154Ok.routeTo (v:=(q110xLeft.drop 4)) (code:=0x00370035004a0092004900ee002d002900250091008d001d012601230120011e0083008200c10117011400ba0111007d007b00b5010f00550044007600b000af010700540104010100ff006a0053006800520065003f0050004e009b003e003c004d004c0059) (by decide +kernel) (by decide +kernel)) (z154Ok.routeTo (v:=(q110xRight.drop 4)) (code:=0x004b003600f5003400f400ef00ed002a00260021001f001e012701240121011f011b011a00810118011500460112007e007c00790110010d00450077006f000b0108010500ad006d0100006b00040003006600fc00640000004f009c0062005d003b005a0056) (by decide +kernel) (by decide +kernel))
def z162 : Cubes := (q111xInput.drop 372)
theorem z162Ok : Cover pMiddleOne .small 32 z162 :=
  (q111xDone.slice (offset:=372) (m:=32) (by decide +kernel)).apply (z154Ok.routeTo (v:=(q111xLeft.drop 372)) (code:=0x00f3003200f10030002b00270022008f00480047008b0016001400130086008401160113007f010e007400720070010600a9006700a600a10063003d005c00f6) (by decide +kernel) (by decide +kernel)) (z154Ok.routeTo (v:=(q111xRight.drop 372)) (code:=0x003300f2003100f0002c002800230090012d0129008c00d30015011d00870085001000bf0080000d007500730071000900060002004300410001005e00f7005b) (by decide +kernel) (by decide +kernel))
def z163 : Cubes := z155.append 27 z156
theorem z163Ok : Cover pMiddleOne .small 28 z163 :=
  z155Ok.append z156Ok
def z164 : Cubes := z157.append 5 z158
theorem z164Ok : Cover pMiddleOne .small 9 z164 :=
  z157Ok.append z158Ok
def z165 : Cubes := z159.append 1 z160
theorem z165Ok : Cover pMiddleOne .small 70 z165 :=
  z159Ok.append z160Ok
def z166 : Cubes := z161.append 51 z162
theorem z166Ok : Cover pMiddleOne .small 83 z166 :=
  z161Ok.append z162Ok
def z167 : Cubes := z163.append 28 z164
theorem z167Ok : Cover pMiddleOne .small 37 z167 :=
  z163Ok.append z164Ok
def z168 : Cubes := z165.append 70 z166
theorem z168Ok : Cover pMiddleOne .small 153 z168 :=
  z165Ok.append z166Ok
def z169 : Cubes := z167.append 37 z168
theorem z169Ok : Cover pMiddleOne .small 190 z169 :=
  z167Ok.append z168Ok
def z170 : Cubes := (q5xInput.drop 171)
theorem z170Ok : Cover pMiddleOne .small 5 z170 :=
  (q5xDone.slice (a:=171) (m:=5) (by decide +kernel)).cover
def z171 : Cubes := (q6xInput.drop 0)
theorem z171Ok : Cover pMiddleOne .small 6 z171 :=
  (q6xDone.slice (a:=0) (m:=6) (by decide +kernel)).cover
def z172 : Cubes := (q12xInput.drop 116)
theorem z172Ok : Cover pMiddleOne .small 2 z172 :=
  (q12xDone.slice (a:=116) (m:=2) (by decide +kernel)).cover
def z173 : Cubes := (q13xInput.drop 22)
theorem z173Ok : Cover pMiddleOne .small 36 z173 :=
  (q13xDone.slice (a:=22) (m:=36) (by decide +kernel)).cover
def z174 : Cubes := q18xInput
theorem z174Ok : Cover pMiddleOne .small 1 z174 :=
  q18xDone.cover
def z175 : Cubes := q19xInput
theorem z175Ok : Cover pMiddleOne .small 1 z175 :=
  q19xDone.cover
def z176 : Cubes := q20xInput
theorem z176Ok : Cover pMiddleOne .small 1 z176 :=
  q20xDone.cover
def z177 : Cubes := q21xInput
theorem z177Ok : Cover pMiddleOne .small 1 z177 :=
  q21xDone.cover
def z178 : Cubes := q24xInput
theorem z178Ok : Cover pMiddleOne .small 1 z178 :=
  q24xDone.cover
def z179 : Cubes := q25xInput
theorem z179Ok : Cover pMiddleOne .small 1 z179 :=
  q25xDone.cover
def z180 : Cubes := q26xInput
theorem z180Ok : Cover pMiddleOne .small 1 z180 :=
  q26xDone.cover
def z181 : Cubes := q27xInput
theorem z181Ok : Cover pMiddleOne .small 1 z181 :=
  q27xDone.cover
def z182 : Cubes := q30xInput
theorem z182Ok : Cover pMiddleOne .small 1 z182 :=
  q30xDone.cover
def z183 : Cubes := q31xInput
theorem z183Ok : Cover pMiddleOne .small 1 z183 :=
  q31xDone.cover
def z184 : Cubes := q32xInput
theorem z184Ok : Cover pMiddleOne .small 1 z184 :=
  q32xDone.cover
def z185 : Cubes := q33xInput
theorem z185Ok : Cover pMiddleOne .small 1 z185 :=
  q33xDone.cover
def z186 : Cubes := q36xInput
theorem z186Ok : Cover pMiddleOne .small 1 z186 :=
  q36xDone.cover
def z187 : Cubes := q37xInput
theorem z187Ok : Cover pMiddleOne .small 1 z187 :=
  q37xDone.cover
def z188 : Cubes := q38xInput
theorem z188Ok : Cover pMiddleOne .small 1 z188 :=
  q38xDone.cover
def z189 : Cubes := q39xInput
theorem z189Ok : Cover pMiddleOne .small 1 z189 :=
  q39xDone.cover
def z190 : Cubes := q42xInput
theorem z190Ok : Cover pMiddleOne .small 1 z190 :=
  q42xDone.cover
def z191 : Cubes := q43xInput
theorem z191Ok : Cover pMiddleOne .small 1 z191 :=
  q43xDone.cover
def z192 : Cubes := q44xInput
theorem z192Ok : Cover pMiddleOne .small 1 z192 :=
  q44xDone.cover
def z193 : Cubes := q45xInput
theorem z193Ok : Cover pMiddleOne .small 1 z193 :=
  q45xDone.cover
def z194 : Cubes := q48xInput
theorem z194Ok : Cover pMiddleOne .small 1 z194 :=
  q48xDone.cover
def z195 : Cubes := q49xInput
theorem z195Ok : Cover pMiddleOne .small 1 z195 :=
  q49xDone.cover
def z196 : Cubes := q50xInput
theorem z196Ok : Cover pMiddleOne .small 1 z196 :=
  q50xDone.cover
def z197 : Cubes := q51xInput
theorem z197Ok : Cover pMiddleOne .small 1 z197 :=
  q51xDone.cover
def z198 : Cubes := q54xInput
theorem z198Ok : Cover pMiddleOne .small 1 z198 :=
  q54xDone.cover
def z199 : Cubes := q55xInput
theorem z199Ok : Cover pMiddleOne .small 1 z199 :=
  q55xDone.cover
def z200 : Cubes := q56xInput
theorem z200Ok : Cover pMiddleOne .small 1 z200 :=
  q56xDone.cover
def z201 : Cubes := q57xInput
theorem z201Ok : Cover pMiddleOne .small 1 z201 :=
  q57xDone.cover
def z202 : Cubes := q60xInput
theorem z202Ok : Cover pMiddleOne .small 1 z202 :=
  q60xDone.cover
def z203 : Cubes := q61xInput
theorem z203Ok : Cover pMiddleOne .small 1 z203 :=
  q61xDone.cover
def z204 : Cubes := q62xInput
theorem z204Ok : Cover pMiddleOne .small 1 z204 :=
  q62xDone.cover
def z205 : Cubes := q63xInput
theorem z205Ok : Cover pMiddleOne .small 1 z205 :=
  q63xDone.cover
def z206 : Cubes := q66xInput
theorem z206Ok : Cover pMiddleOne .small 1 z206 :=
  q66xDone.cover
def z207 : Cubes := q67xInput
theorem z207Ok : Cover pMiddleOne .small 1 z207 :=
  q67xDone.cover
def z208 : Cubes := q68xInput
theorem z208Ok : Cover pMiddleOne .small 1 z208 :=
  q68xDone.cover
def z209 : Cubes := q69xInput
theorem z209Ok : Cover pMiddleOne .small 1 z209 :=
  q69xDone.cover
def z210 : Cubes := q72xInput
theorem z210Ok : Cover pMiddleOne .small 1 z210 :=
  q72xDone.cover
def z211 : Cubes := q73xInput
theorem z211Ok : Cover pMiddleOne .small 1 z211 :=
  q73xDone.cover
def z212 : Cubes := q74xInput
theorem z212Ok : Cover pMiddleOne .small 1 z212 :=
  q74xDone.cover
def z213 : Cubes := q75xInput
theorem z213Ok : Cover pMiddleOne .small 1 z213 :=
  q75xDone.cover
def z214 : Cubes := q78xInput
theorem z214Ok : Cover pMiddleOne .small 1 z214 :=
  q78xDone.cover
def z215 : Cubes := q79xInput
theorem z215Ok : Cover pMiddleOne .small 1 z215 :=
  q79xDone.cover
def z216 : Cubes := q80xInput
theorem z216Ok : Cover pMiddleOne .small 1 z216 :=
  q80xDone.cover
def z217 : Cubes := q81xInput
theorem z217Ok : Cover pMiddleOne .small 1 z217 :=
  q81xDone.cover
def z218 : Cubes := q84xInput
theorem z218Ok : Cover pMiddleOne .small 1 z218 :=
  q84xDone.cover
def z219 : Cubes := q85xInput
theorem z219Ok : Cover pMiddleOne .small 1 z219 :=
  q85xDone.cover
def z220 : Cubes := q86xInput
theorem z220Ok : Cover pMiddleOne .small 1 z220 :=
  q86xDone.cover
def z221 : Cubes := q87xInput
theorem z221Ok : Cover pMiddleOne .small 1 z221 :=
  q87xDone.cover
def z222 : Cubes := q90xInput
theorem z222Ok : Cover pMiddleOne .small 1 z222 :=
  q90xDone.cover
def z223 : Cubes := q91xInput
theorem z223Ok : Cover pMiddleOne .small 1 z223 :=
  q91xDone.cover
def z224 : Cubes := q92xInput
theorem z224Ok : Cover pMiddleOne .small 1 z224 :=
  q92xDone.cover
def z225 : Cubes := q93xInput
theorem z225Ok : Cover pMiddleOne .small 1 z225 :=
  q93xDone.cover
def z226 : Cubes := q96xInput
theorem z226Ok : Cover pMiddleOne .small 1 z226 :=
  q96xDone.cover
def z227 : Cubes := q97xInput
theorem z227Ok : Cover pMiddleOne .small 1 z227 :=
  q97xDone.cover
def z228 : Cubes := q98xInput
theorem z228Ok : Cover pMiddleOne .small 1 z228 :=
  q98xDone.cover
def z229 : Cubes := q99xInput
theorem z229Ok : Cover pMiddleOne .small 1 z229 :=
  q99xDone.cover
def z230 : Cubes := q102xInput
theorem z230Ok : Cover pMiddleOne .small 1 z230 :=
  q102xDone.cover
def z231 : Cubes := q103xInput
theorem z231Ok : Cover pMiddleOne .small 1 z231 :=
  q103xDone.cover
def z232 : Cubes := q104xInput
theorem z232Ok : Cover pMiddleOne .small 1 z232 :=
  q104xDone.cover
def z233 : Cubes := q105xInput
theorem z233Ok : Cover pMiddleOne .small 1 z233 :=
  q105xDone.cover
def z234 : Cubes := (q108xInput.drop 189)
theorem z234Ok : Cover pMiddleOne .small 19 z234 :=
  (q108xDone.slice (offset:=189) (m:=19) (by decide +kernel)).apply (z169Ok.routeTo (v:=(q108xLeft.drop 189)) (code:=0x000d000a000800b4009200900003008e00b100b00000008700a7007f0079007800a20073001c) (by decide +kernel) (by decide +kernel)) (z169Ok.routeTo (v:=(q108xRight.drop 189)) (code:=0x000f000c000b00b5000700910004008f000200b2000100ac00ab0086007b007a00a300350070) (by decide +kernel) (by decide +kernel))
def z235 : Cubes := (q110xInput.drop 55)
theorem z235Ok : Cover pMiddleOne .small 36 z235 :=
  (q110xDone.slice (offset:=55) (m:=36) (by decide +kernel)).apply (z169Ok.routeTo (v:=(q110xLeft.drop 55)) (code:=0x0019006a002400bc00ba0010000e00200066001f00af008d008b0089008400820080004000a8003e007e007c0039007700760075003400320025001b002d002b009f006c00280026) (by decide +kernel) (by decide +kernel)) (z169Ok.routeTo (v:=(q110xRight.drop 55)) (code:=0x001a0016009d00bd00bb00110068009500b60058004f00ae004900ad004300aa0081004100a9003f003d00a6003a0037003600a4001d00330030006f002e002c0029009e006b0027) (by decide +kernel) (by decide +kernel))
def z236 : Cubes := (q111xInput.drop 404)
theorem z236Ok : Cover pMiddleOne .small 40 z236 :=
  (q111xDone.slice (offset:=404) (m:=40) (by decide +kernel)).apply (z169Ok.routeTo (v:=(q111xLeft.drop 404)) (code:=0x0017009c0023009a00130098001200b900b800b700670009006400630061000500b3005d005b00590056005400520050004d004b004a008a0047004500440083007d003b00a5007400a1007100a0006d) (by decide +kernel) (by decide +kernel)) (z169Ok.routeTo (v:=(q111xRight.drop 404)) (code:=0x00180015009b0014009900690097002200960021009400650006009300620060005f005e005c005a0057005500530051004e004c008c00480088004600850042003c001e00380031002f0072002a006e) (by decide +kernel) (by decide +kernel))
def z237 : Cubes := z170.append 5 z171
theorem z237Ok : Cover pMiddleOne .small 11 z237 :=
  z170Ok.append z171Ok
def z238 : Cubes := z172.append 2 z173
theorem z238Ok : Cover pMiddleOne .small 38 z238 :=
  z172Ok.append z173Ok
def z239 : Cubes := z174.append 1 z175
theorem z239Ok : Cover pMiddleOne .small 2 z239 :=
  z174Ok.append z175Ok
def z240 : Cubes := z176.append 1 z177
theorem z240Ok : Cover pMiddleOne .small 2 z240 :=
  z176Ok.append z177Ok
def z241 : Cubes := z178.append 1 z179
theorem z241Ok : Cover pMiddleOne .small 2 z241 :=
  z178Ok.append z179Ok
def z242 : Cubes := z180.append 1 z181
theorem z242Ok : Cover pMiddleOne .small 2 z242 :=
  z180Ok.append z181Ok
def z243 : Cubes := z182.append 1 z183
theorem z243Ok : Cover pMiddleOne .small 2 z243 :=
  z182Ok.append z183Ok
def z244 : Cubes := z184.append 1 z185
theorem z244Ok : Cover pMiddleOne .small 2 z244 :=
  z184Ok.append z185Ok
def z245 : Cubes := z186.append 1 z187
theorem z245Ok : Cover pMiddleOne .small 2 z245 :=
  z186Ok.append z187Ok
def z246 : Cubes := z188.append 1 z189
theorem z246Ok : Cover pMiddleOne .small 2 z246 :=
  z188Ok.append z189Ok
def z247 : Cubes := z190.append 1 z191
theorem z247Ok : Cover pMiddleOne .small 2 z247 :=
  z190Ok.append z191Ok
def z248 : Cubes := z192.append 1 z193
theorem z248Ok : Cover pMiddleOne .small 2 z248 :=
  z192Ok.append z193Ok
def z249 : Cubes := z194.append 1 z195
theorem z249Ok : Cover pMiddleOne .small 2 z249 :=
  z194Ok.append z195Ok
def z250 : Cubes := z196.append 1 z197
theorem z250Ok : Cover pMiddleOne .small 2 z250 :=
  z196Ok.append z197Ok
def z251 : Cubes := z198.append 1 z199
theorem z251Ok : Cover pMiddleOne .small 2 z251 :=
  z198Ok.append z199Ok
def z252 : Cubes := z200.append 1 z201
theorem z252Ok : Cover pMiddleOne .small 2 z252 :=
  z200Ok.append z201Ok
def z253 : Cubes := z202.append 1 z203
theorem z253Ok : Cover pMiddleOne .small 2 z253 :=
  z202Ok.append z203Ok
def z254 : Cubes := z204.append 1 z205
theorem z254Ok : Cover pMiddleOne .small 2 z254 :=
  z204Ok.append z205Ok
def z255 : Cubes := z206.append 1 z207
theorem z255Ok : Cover pMiddleOne .small 2 z255 :=
  z206Ok.append z207Ok
def z256 : Cubes := z208.append 1 z209
theorem z256Ok : Cover pMiddleOne .small 2 z256 :=
  z208Ok.append z209Ok
def z257 : Cubes := z210.append 1 z211
theorem z257Ok : Cover pMiddleOne .small 2 z257 :=
  z210Ok.append z211Ok
def z258 : Cubes := z212.append 1 z213
theorem z258Ok : Cover pMiddleOne .small 2 z258 :=
  z212Ok.append z213Ok
def z259 : Cubes := z214.append 1 z215
theorem z259Ok : Cover pMiddleOne .small 2 z259 :=
  z214Ok.append z215Ok
def z260 : Cubes := z216.append 1 z217
theorem z260Ok : Cover pMiddleOne .small 2 z260 :=
  z216Ok.append z217Ok
def z261 : Cubes := z218.append 1 z219
theorem z261Ok : Cover pMiddleOne .small 2 z261 :=
  z218Ok.append z219Ok
def z262 : Cubes := z220.append 1 z221
theorem z262Ok : Cover pMiddleOne .small 2 z262 :=
  z220Ok.append z221Ok
def z263 : Cubes := z222.append 1 z223
theorem z263Ok : Cover pMiddleOne .small 2 z263 :=
  z222Ok.append z223Ok
def z264 : Cubes := z224.append 1 z225
theorem z264Ok : Cover pMiddleOne .small 2 z264 :=
  z224Ok.append z225Ok
def z265 : Cubes := z226.append 1 z227
theorem z265Ok : Cover pMiddleOne .small 2 z265 :=
  z226Ok.append z227Ok
def z266 : Cubes := z228.append 1 z229
theorem z266Ok : Cover pMiddleOne .small 2 z266 :=
  z228Ok.append z229Ok
def z267 : Cubes := z230.append 1 z231
theorem z267Ok : Cover pMiddleOne .small 2 z267 :=
  z230Ok.append z231Ok
def z268 : Cubes := z232.append 1 z233
theorem z268Ok : Cover pMiddleOne .small 2 z268 :=
  z232Ok.append z233Ok
def z269 : Cubes := z234.append 19 z235
theorem z269Ok : Cover pMiddleOne .small 55 z269 :=
  z234Ok.append z235Ok
def z270 : Cubes := z237.append 11 z238
theorem z270Ok : Cover pMiddleOne .small 49 z270 :=
  z237Ok.append z238Ok
def z271 : Cubes := z239.append 2 z240
theorem z271Ok : Cover pMiddleOne .small 4 z271 :=
  z239Ok.append z240Ok
def z272 : Cubes := z241.append 2 z242
theorem z272Ok : Cover pMiddleOne .small 4 z272 :=
  z241Ok.append z242Ok
def z273 : Cubes := z243.append 2 z244
theorem z273Ok : Cover pMiddleOne .small 4 z273 :=
  z243Ok.append z244Ok
def z274 : Cubes := z245.append 2 z246
theorem z274Ok : Cover pMiddleOne .small 4 z274 :=
  z245Ok.append z246Ok
def z275 : Cubes := z247.append 2 z248
theorem z275Ok : Cover pMiddleOne .small 4 z275 :=
  z247Ok.append z248Ok
def z276 : Cubes := z249.append 2 z250
theorem z276Ok : Cover pMiddleOne .small 4 z276 :=
  z249Ok.append z250Ok
def z277 : Cubes := z251.append 2 z252
theorem z277Ok : Cover pMiddleOne .small 4 z277 :=
  z251Ok.append z252Ok
def z278 : Cubes := z253.append 2 z254
theorem z278Ok : Cover pMiddleOne .small 4 z278 :=
  z253Ok.append z254Ok
def z279 : Cubes := z255.append 2 z256
theorem z279Ok : Cover pMiddleOne .small 4 z279 :=
  z255Ok.append z256Ok
def z280 : Cubes := z257.append 2 z258
theorem z280Ok : Cover pMiddleOne .small 4 z280 :=
  z257Ok.append z258Ok
def z281 : Cubes := z259.append 2 z260
theorem z281Ok : Cover pMiddleOne .small 4 z281 :=
  z259Ok.append z260Ok
def z282 : Cubes := z261.append 2 z262
theorem z282Ok : Cover pMiddleOne .small 4 z282 :=
  z261Ok.append z262Ok
def z283 : Cubes := z263.append 2 z264
theorem z283Ok : Cover pMiddleOne .small 4 z283 :=
  z263Ok.append z264Ok
def z284 : Cubes := z265.append 2 z266
theorem z284Ok : Cover pMiddleOne .small 4 z284 :=
  z265Ok.append z266Ok
def z285 : Cubes := z267.append 2 z268
theorem z285Ok : Cover pMiddleOne .small 4 z285 :=
  z267Ok.append z268Ok
def z286 : Cubes := z269.append 55 z236
theorem z286Ok : Cover pMiddleOne .small 95 z286 :=
  z269Ok.append z236Ok
def z287 : Cubes := z270.append 49 z271
theorem z287Ok : Cover pMiddleOne .small 53 z287 :=
  z270Ok.append z271Ok
def z288 : Cubes := z272.append 4 z273
theorem z288Ok : Cover pMiddleOne .small 8 z288 :=
  z272Ok.append z273Ok
def z289 : Cubes := z274.append 4 z275
theorem z289Ok : Cover pMiddleOne .small 8 z289 :=
  z274Ok.append z275Ok
def z290 : Cubes := z276.append 4 z277
theorem z290Ok : Cover pMiddleOne .small 8 z290 :=
  z276Ok.append z277Ok
def z291 : Cubes := z278.append 4 z279
theorem z291Ok : Cover pMiddleOne .small 8 z291 :=
  z278Ok.append z279Ok
def z292 : Cubes := z280.append 4 z281
theorem z292Ok : Cover pMiddleOne .small 8 z292 :=
  z280Ok.append z281Ok
def z293 : Cubes := z282.append 4 z283
theorem z293Ok : Cover pMiddleOne .small 8 z293 :=
  z282Ok.append z283Ok
def z294 : Cubes := z284.append 4 z285
theorem z294Ok : Cover pMiddleOne .small 8 z294 :=
  z284Ok.append z285Ok
def z295 : Cubes := z287.append 53 z288
theorem z295Ok : Cover pMiddleOne .small 61 z295 :=
  z287Ok.append z288Ok
def z296 : Cubes := z289.append 8 z290
theorem z296Ok : Cover pMiddleOne .small 16 z296 :=
  z289Ok.append z290Ok
def z297 : Cubes := z291.append 8 z292
theorem z297Ok : Cover pMiddleOne .small 16 z297 :=
  z291Ok.append z292Ok
def z298 : Cubes := z293.append 8 z294
theorem z298Ok : Cover pMiddleOne .small 16 z298 :=
  z293Ok.append z294Ok
def z299 : Cubes := z295.append 61 z296
theorem z299Ok : Cover pMiddleOne .small 77 z299 :=
  z295Ok.append z296Ok
def z300 : Cubes := z297.append 16 z298
theorem z300Ok : Cover pMiddleOne .small 32 z300 :=
  z297Ok.append z298Ok
def z301 : Cubes := z299.append 77 z300
theorem z301Ok : Cover pMiddleOne .small 109 z301 :=
  z299Ok.append z300Ok
def z302 : Cubes := z301.append 109 z286
theorem z302Ok : Cover pMiddleOne .small 204 z302 :=
  z301Ok.append z286Ok
def z303 : Cubes := (q6xInput.drop 6)
theorem z303Ok : Cover pMiddleOne .small 4 z303 :=
  (q6xDone.slice (a:=6) (m:=4) (by decide +kernel)).cover
def z304 : Cubes := (q12xInput.drop 118)
theorem z304Ok : Cover pMiddleOne .small 14 z304 :=
  (q12xDone.slice (a:=118) (m:=14) (by decide +kernel)).cover
def z305 : Cubes := (q13xInput.drop 58)
theorem z305Ok : Cover pMiddleOne .small 13 z305 :=
  (q13xDone.slice (a:=58) (m:=13) (by decide +kernel)).cover
def z306 : Cubes := (q16xInput.drop 2)
theorem z306Ok : Cover pMiddleOne .small 6 z306 :=
  (q16xDone.slice (a:=2) (m:=6) (by decide +kernel)).cover
def z307 : Cubes := q22xInput
theorem z307Ok : Cover pMiddleOne .small 1 z307 :=
  q22xDone.cover
def z308 : Cubes := q28xInput
theorem z308Ok : Cover pMiddleOne .small 1 z308 :=
  q28xDone.cover
def z309 : Cubes := q34xInput
theorem z309Ok : Cover pMiddleOne .small 1 z309 :=
  q34xDone.cover
def z310 : Cubes := q40xInput
theorem z310Ok : Cover pMiddleOne .small 1 z310 :=
  q40xDone.cover
def z311 : Cubes := q46xInput
theorem z311Ok : Cover pMiddleOne .small 1 z311 :=
  q46xDone.cover
def z312 : Cubes := q52xInput
theorem z312Ok : Cover pMiddleOne .small 1 z312 :=
  q52xDone.cover
def z313 : Cubes := q58xInput
theorem z313Ok : Cover pMiddleOne .small 1 z313 :=
  q58xDone.cover
def z314 : Cubes := q64xInput
theorem z314Ok : Cover pMiddleOne .small 1 z314 :=
  q64xDone.cover
def z315 : Cubes := q70xInput
theorem z315Ok : Cover pMiddleOne .small 1 z315 :=
  q70xDone.cover
def z316 : Cubes := q76xInput
theorem z316Ok : Cover pMiddleOne .small 1 z316 :=
  q76xDone.cover
def z317 : Cubes := q82xInput
theorem z317Ok : Cover pMiddleOne .small 1 z317 :=
  q82xDone.cover
def z318 : Cubes := q88xInput
theorem z318Ok : Cover pMiddleOne .small 1 z318 :=
  q88xDone.cover
def z319 : Cubes := q94xInput
theorem z319Ok : Cover pMiddleOne .small 1 z319 :=
  q94xDone.cover
def z320 : Cubes := q100xInput
theorem z320Ok : Cover pMiddleOne .small 1 z320 :=
  q100xDone.cover
def z321 : Cubes := q106xInput
theorem z321Ok : Cover pMiddleOne .small 1 z321 :=
  q106xDone.cover
def z322 : Cubes := (q108xInput.drop 208)
theorem z322Ok : Cover pMiddleOne .small 4 z322 :=
  (q108xDone.slice (offset:=208) (m:=4) (by decide +kernel)).apply (z302Ok.routeTo (v:=(q108xLeft.drop 208)) (code:=0x0001009a0091000b) (by decide +kernel) (by decide +kernel)) (z302Ok.routeTo (v:=(q108xRight.drop 208)) (code:=0x0002000000ae0086) (by decide +kernel) (by decide +kernel))
def z323 : Cubes := (q110xInput.drop 91)
theorem z323Ok : Cover pMiddleOne .small 60 z323 :=
  (q110xDone.slice (offset:=91) (m:=60) (by decide +kernel)).apply (z302Ok.routeTo (v:=(q110xLeft.drop 91)) (code:=0x006b00670063005f005b00570053004f004b00470043003f003b00370033002f002b00270023001f001c00180014000800c900c700c5000d00c3000300c1007e007d00be007c007b00ba00b800b600b4007500b30098009700960074009500940072008f008e0071008c006f008700a6006d00a400820080) (by decide +kernel) (by decide +kernel)) (z302Ok.routeTo (v:=(q110xRight.drop 91)) (code:=0x006c006800640060005c005800540050004c004800440040003c003800340030002c002800240020001d00190015000900ca00c800c6009e00c4007f00c2009b00c000bf00bd00bc00bb00b900b700b50076009900b200b100b000af00ad00ac0073009000ab00aa00700089006e00a7000c00a500830081) (by decide +kernel) (by decide +kernel))
def z324 : Cubes := (q111xInput.drop 444)
theorem z324Ok : Cover pMiddleOne .small 38 z324 :=
  (q111xDone.slice (offset:=444) (m:=38) (by decide +kernel)).apply (z302Ok.routeTo (v:=(q111xLeft.drop 444)) (code:=0x006900650061005d005900550051004d004900450041003d003900350031002d002900250021001e001a00160012001100a3000f00a2000e00050004009c00790077009200a9008a00a80084) (by decide +kernel) (by decide +kernel)) (z302Ok.routeTo (v:=(q111xRight.drop 444)) (code:=0x006a00660062005e005a00560052004e004a00460042003e003a00360032002e002a00260022000a001b001700130007001000cb000600a100a0009f009d007a00780093008d008b00880085) (by decide +kernel) (by decide +kernel))
def z325 : Cubes := z303.append 4 z304
theorem z325Ok : Cover pMiddleOne .small 18 z325 :=
  z303Ok.append z304Ok
def z326 : Cubes := z305.append 13 z306
theorem z326Ok : Cover pMiddleOne .small 19 z326 :=
  z305Ok.append z306Ok
def z327 : Cubes := z307.append 1 z308
theorem z327Ok : Cover pMiddleOne .small 2 z327 :=
  z307Ok.append z308Ok
def z328 : Cubes := z309.append 1 z310
theorem z328Ok : Cover pMiddleOne .small 2 z328 :=
  z309Ok.append z310Ok
def z329 : Cubes := z311.append 1 z312
theorem z329Ok : Cover pMiddleOne .small 2 z329 :=
  z311Ok.append z312Ok
def z330 : Cubes := z313.append 1 z314
theorem z330Ok : Cover pMiddleOne .small 2 z330 :=
  z313Ok.append z314Ok
def z331 : Cubes := z315.append 1 z316
theorem z331Ok : Cover pMiddleOne .small 2 z331 :=
  z315Ok.append z316Ok
def z332 : Cubes := z317.append 1 z318
theorem z332Ok : Cover pMiddleOne .small 2 z332 :=
  z317Ok.append z318Ok
def z333 : Cubes := z319.append 1 z320
theorem z333Ok : Cover pMiddleOne .small 2 z333 :=
  z319Ok.append z320Ok
def z334 : Cubes := z321.append 1 z322
theorem z334Ok : Cover pMiddleOne .small 5 z334 :=
  z321Ok.append z322Ok
def z335 : Cubes := z323.append 60 z324
theorem z335Ok : Cover pMiddleOne .small 98 z335 :=
  z323Ok.append z324Ok
def z336 : Cubes := z325.append 18 z326
theorem z336Ok : Cover pMiddleOne .small 37 z336 :=
  z325Ok.append z326Ok
def z337 : Cubes := z327.append 2 z328
theorem z337Ok : Cover pMiddleOne .small 4 z337 :=
  z327Ok.append z328Ok
def z338 : Cubes := z329.append 2 z330
theorem z338Ok : Cover pMiddleOne .small 4 z338 :=
  z329Ok.append z330Ok
def z339 : Cubes := z331.append 2 z332
theorem z339Ok : Cover pMiddleOne .small 4 z339 :=
  z331Ok.append z332Ok
def z340 : Cubes := z333.append 2 z334
theorem z340Ok : Cover pMiddleOne .small 7 z340 :=
  z333Ok.append z334Ok
def z341 : Cubes := z336.append 37 z337
theorem z341Ok : Cover pMiddleOne .small 41 z341 :=
  z336Ok.append z337Ok
def z342 : Cubes := z338.append 4 z339
theorem z342Ok : Cover pMiddleOne .small 8 z342 :=
  z338Ok.append z339Ok
def z343 : Cubes := z340.append 7 z335
theorem z343Ok : Cover pMiddleOne .small 105 z343 :=
  z340Ok.append z335Ok
def z344 : Cubes := z341.append 41 z342
theorem z344Ok : Cover pMiddleOne .small 49 z344 :=
  z341Ok.append z342Ok
def z345 : Cubes := z344.append 49 z343
theorem z345Ok : Cover pMiddleOne .small 154 z345 :=
  z344Ok.append z343Ok
def z346 : Cubes := (q6xInput.drop 10)
theorem z346Ok : Cover pMiddleOne .small 2 z346 :=
  (q6xDone.slice (a:=10) (m:=2) (by decide +kernel)).cover
def z347 : Cubes := (q12xInput.drop 132)
theorem z347Ok : Cover pMiddleOne .small 1 z347 :=
  (q12xDone.slice (a:=132) (m:=1) (by decide +kernel)).cover
def z348 : Cubes := (q108xInput.drop 212)
theorem z348Ok : Cover pMiddleOne .small 5 z348 :=
  (q108xDone.slice (offset:=212) (m:=5) (by decide +kernel)).apply (z345Ok.routeTo (v:=(q108xLeft.drop 212)) (code:=0x007c0078003e00750038) (by decide +kernel) (by decide +kernel)) (z345Ok.routeTo (v:=(q108xRight.drop 212)) (code:=0x007d0046004000770039) (by decide +kernel) (by decide +kernel))
def z349 : Cubes := (q110xInput.drop 151)
theorem z349Ok : Cover pMiddleOne .small 36 z349 :=
  (q110xDone.slice (offset:=151) (m:=36) (by decide +kernel)).apply (z345Ok.routeTo (v:=(q110xLeft.drop 151)) (code:=0x001100100024000f000e000d000c0023000b0022000a000900080021000700200006001f000500040080007e007b00010054000000510037004e0036004c004b004900430034003a) (by decide +kernel) (by decide +kernel)) (z345Ok.routeTo (v:=(q110xRight.drop 151)) (code:=0x0099009800970096009500940093009200910090008f008e008d008c008b008a00890088008700860081007f005700560055005300520050004f007a004d0079004a0035003b0074) (by decide +kernel) (by decide +kernel))
def z350 : Cubes := (q111xInput.drop 482)
theorem z350Ok : Cover pMiddleOne .small 30 z350 :=
  (q111xDone.slice (offset:=482) (m:=30) (by decide +kernel)).apply (z345Ok.routeTo (v:=(q111xLeft.drop 482)) (code:=0x006d006c006b006a0069006800670066006500640063006200610060005f0018005e0016005d0014005c00120003000200580047004400410076003c) (by decide +kernel) (by decide +kernel)) (z345Ok.routeTo (v:=(q111xRight.drop 482)) (code:=0x002d002c002b002a00290028002700260025001e001d001c001b001a00190085001700840015008300130082005b005a0059004800450042003f003d) (by decide +kernel) (by decide +kernel))
def z351 : Cubes := (q112xInput.drop 0)
theorem z351Ok : Cover pMiddleOne .small 6 z351 :=
  (q112xDone.slice (offset:=0) (m:=6) (by decide +kernel)).apply (z345Ok.routeTo (v:=(q112xLeft.drop 0)) (code:=0x0073007200710070006f006e) (by decide +kernel) (by decide +kernel)) (z345Ok.routeTo (v:=(q112xRight.drop 0)) (code:=0x0033003200310030002f002e) (by decide +kernel) (by decide +kernel))
def z352 : Cubes := z346.append 2 z347
theorem z352Ok : Cover pMiddleOne .small 3 z352 :=
  z346Ok.append z347Ok
def z353 : Cubes := z348.append 5 z349
theorem z353Ok : Cover pMiddleOne .small 41 z353 :=
  z348Ok.append z349Ok
def z354 : Cubes := z350.append 30 z351
theorem z354Ok : Cover pMiddleOne .small 36 z354 :=
  z350Ok.append z351Ok
def z355 : Cubes := z352.append 3 z353
theorem z355Ok : Cover pMiddleOne .small 44 z355 :=
  z352Ok.append z353Ok
def z356 : Cubes := z355.append 44 z354
theorem z356Ok : Cover pMiddleOne .small 80 z356 :=
  z355Ok.append z354Ok
def z357 : Cubes := (q13xInput.drop 71)
theorem z357Ok : Cover pMiddleOne .small 9 z357 :=
  (q13xDone.slice (a:=71) (m:=9) (by decide +kernel)).cover
def z358 : Cubes := q17xInput
theorem z358Ok : Cover pMiddleOne .small 1 z358 :=
  q17xDone.cover
def z359 : Cubes := q23xInput
theorem z359Ok : Cover pMiddleOne .small 1 z359 :=
  q23xDone.cover
def z360 : Cubes := q29xInput
theorem z360Ok : Cover pMiddleOne .small 1 z360 :=
  q29xDone.cover
def z361 : Cubes := q35xInput
theorem z361Ok : Cover pMiddleOne .small 1 z361 :=
  q35xDone.cover
def z362 : Cubes := q41xInput
theorem z362Ok : Cover pMiddleOne .small 1 z362 :=
  q41xDone.cover
def z363 : Cubes := q47xInput
theorem z363Ok : Cover pMiddleOne .small 1 z363 :=
  q47xDone.cover
def z364 : Cubes := q53xInput
theorem z364Ok : Cover pMiddleOne .small 1 z364 :=
  q53xDone.cover
def z365 : Cubes := q59xInput
theorem z365Ok : Cover pMiddleOne .small 1 z365 :=
  q59xDone.cover
def z366 : Cubes := q65xInput
theorem z366Ok : Cover pMiddleOne .small 1 z366 :=
  q65xDone.cover
def z367 : Cubes := q71xInput
theorem z367Ok : Cover pMiddleOne .small 1 z367 :=
  q71xDone.cover
def z368 : Cubes := q77xInput
theorem z368Ok : Cover pMiddleOne .small 1 z368 :=
  q77xDone.cover
def z369 : Cubes := q83xInput
theorem z369Ok : Cover pMiddleOne .small 1 z369 :=
  q83xDone.cover
def z370 : Cubes := q89xInput
theorem z370Ok : Cover pMiddleOne .small 1 z370 :=
  q89xDone.cover
def z371 : Cubes := q95xInput
theorem z371Ok : Cover pMiddleOne .small 1 z371 :=
  q95xDone.cover
def z372 : Cubes := q101xInput
theorem z372Ok : Cover pMiddleOne .small 1 z372 :=
  q101xDone.cover
def z373 : Cubes := (q108xInput.drop 217)
theorem z373Ok : Cover pMiddleOne .small 6 z373 :=
  (q108xDone.slice (offset:=217) (m:=6) (by decide +kernel)).apply (z356Ok.routeTo (v:=(q108xLeft.drop 217)) (code:=0x00320031000f000e002e002c) (by decide +kernel) (by decide +kernel)) (z356Ok.routeTo (v:=(q108xRight.drop 217)) (code:=0x0033000700110010002f002d) (by decide +kernel) (by decide +kernel))
def z374 : Cubes := (q110xInput.drop 187)
theorem z374Ok : Cover pMiddleOne .small 25 z374 :=
  (q110xDone.slice (offset:=187) (m:=25) (by decide +kernel)).apply (z356Ok.routeTo (v:=(q110xLeft.drop 187)) (code:=0x002b002a0029002800270026002500240023002200210020001f001e001d001c001b001a00190018003a003800360034000a) (by decide +kernel) (by decide +kernel)) (z356Ok.routeTo (v:=(q110xRight.drop 187)) (code:=0x004f004e004d004c004b004a0049004800470046004500440043004200410040003f003e003d003c003b0039003700350006) (by decide +kernel) (by decide +kernel))
def z375 : Cubes := (q112xInput.drop 6)
theorem z375Ok : Cover pMiddleOne .small 9 z375 :=
  (q112xDone.slice (offset:=6) (m:=9) (by decide +kernel)).apply (z356Ok.routeTo (v:=(q112xLeft.drop 6)) (code:=0x0001000000140012000c0030000400080003) (by decide +kernel) (by decide +kernel)) (z356Ok.routeTo (v:=(q112xRight.drop 6)) (code:=0x0017001600150013000d000b000500090002) (by decide +kernel) (by decide +kernel))
def z376 : Cubes := z357.append 9 z358
theorem z376Ok : Cover pMiddleOne .small 10 z376 :=
  z357Ok.append z358Ok
def z377 : Cubes := z359.append 1 z360
theorem z377Ok : Cover pMiddleOne .small 2 z377 :=
  z359Ok.append z360Ok
def z378 : Cubes := z361.append 1 z362
theorem z378Ok : Cover pMiddleOne .small 2 z378 :=
  z361Ok.append z362Ok
def z379 : Cubes := z363.append 1 z364
theorem z379Ok : Cover pMiddleOne .small 2 z379 :=
  z363Ok.append z364Ok
def z380 : Cubes := z365.append 1 z366
theorem z380Ok : Cover pMiddleOne .small 2 z380 :=
  z365Ok.append z366Ok
def z381 : Cubes := z367.append 1 z368
theorem z381Ok : Cover pMiddleOne .small 2 z381 :=
  z367Ok.append z368Ok
def z382 : Cubes := z369.append 1 z370
theorem z382Ok : Cover pMiddleOne .small 2 z382 :=
  z369Ok.append z370Ok
def z383 : Cubes := z371.append 1 z372
theorem z383Ok : Cover pMiddleOne .small 2 z383 :=
  z371Ok.append z372Ok
def z384 : Cubes := z373.append 6 z374
theorem z384Ok : Cover pMiddleOne .small 31 z384 :=
  z373Ok.append z374Ok
def z385 : Cubes := z376.append 10 z377
theorem z385Ok : Cover pMiddleOne .small 12 z385 :=
  z376Ok.append z377Ok
def z386 : Cubes := z378.append 2 z379
theorem z386Ok : Cover pMiddleOne .small 4 z386 :=
  z378Ok.append z379Ok
def z387 : Cubes := z380.append 2 z381
theorem z387Ok : Cover pMiddleOne .small 4 z387 :=
  z380Ok.append z381Ok
def z388 : Cubes := z382.append 2 z383
theorem z388Ok : Cover pMiddleOne .small 4 z388 :=
  z382Ok.append z383Ok
def z389 : Cubes := z384.append 31 z375
theorem z389Ok : Cover pMiddleOne .small 40 z389 :=
  z384Ok.append z375Ok
def z390 : Cubes := z385.append 12 z386
theorem z390Ok : Cover pMiddleOne .small 16 z390 :=
  z385Ok.append z386Ok
def z391 : Cubes := z387.append 4 z388
theorem z391Ok : Cover pMiddleOne .small 8 z391 :=
  z387Ok.append z388Ok
def z392 : Cubes := z390.append 16 z391
theorem z392Ok : Cover pMiddleOne .small 24 z392 :=
  z390Ok.append z391Ok
def z393 : Cubes := z392.append 24 z389
theorem z393Ok : Cover pMiddleOne .small 64 z393 :=
  z392Ok.append z389Ok
def z394 : Cubes := (q108xInput.drop 223)
theorem z394Ok : Cover pMiddleOne .small 5 z394 :=
  (q108xDone.slice (offset:=223) (m:=5) (by decide +kernel)).apply (z393Ok.routeTo (v:=(q108xLeft.drop 223)) (code:=0x003e001c003c003a0037) (by decide +kernel) (by decide +kernel)) (z393Ok.routeTo (v:=(q108xRight.drop 223)) (code:=0x003f001d003d003b0038) (by decide +kernel) (by decide +kernel))
def z395 : Cubes := (q110xInput.drop 212)
theorem z395Ok : Cover pMiddleOne .small 1 z395 :=
  (q110xDone.slice (offset:=212) (m:=1) (by decide +kernel)).apply (z393Ok.routeTo (v:=(q110xLeft.drop 212)) (code:=0x0018) (by decide +kernel) (by decide +kernel)) (z393Ok.routeTo (v:=(q110xRight.drop 212)) (code:=0x0039) (by decide +kernel) (by decide +kernel))
def z396 : Cubes := (q112xInput.drop 15)
theorem z396Ok : Cover pMiddleOne .small 26 z396 :=
  (q112xDone.slice (offset:=15) (m:=26) (by decide +kernel)).apply (z393Ok.routeTo (v:=(q112xLeft.drop 15)) (code:=0x00170016001500140013001200110010000f000e000d000c000b000a0009000800070006000500040003000200010000001a0019) (by decide +kernel) (by decide +kernel)) (z393Ok.routeTo (v:=(q112xRight.drop 15)) (code:=0x0036003500340033003200310030002f002e002d002c002b002a0029002800270026002500240023002200210020001f001b001e) (by decide +kernel) (by decide +kernel))
def z397 : Cubes := z394.append 5 z395
theorem z397Ok : Cover pMiddleOne .small 6 z397 :=
  z394Ok.append z395Ok
def z398 : Cubes := z397.append 6 z396
theorem z398Ok : Cover pMiddleOne .small 32 z398 :=
  z397Ok.append z396Ok
def z399 : Cubes := (q108xInput.drop 228)
theorem z399Ok : Cover pMiddleOne .small 16 z399 :=
  (q108xDone.slice (offset:=228) (m:=16) (by decide +kernel)).apply (z398Ok.routeTo (v:=(q108xLeft.drop 228)) (code:=0x001e001c001a00180016001400120010000e000c000a00080003000700060000) (by decide +kernel) (by decide +kernel)) (z398Ok.routeTo (v:=(q108xRight.drop 228)) (code:=0x001f001d001b00190017001500130011000f000d000b00090004000200010005) (by decide +kernel) (by decide +kernel))
def z400 : Cubes := (q108xInput.drop 244)
theorem z400Ok : Cover pMiddleOne .small 8 z400 :=
  (q108xDone.slice (offset:=244) (m:=8) (by decide +kernel)).apply (z399Ok.routeTo (v:=(q108xLeft.drop 244)) (code:=0x000e000c000a00080006000400020000) (by decide +kernel) (by decide +kernel)) (z399Ok.routeTo (v:=(q108xRight.drop 244)) (code:=0x000f000d000b00090007000500030001) (by decide +kernel) (by decide +kernel))
def z401 : Cubes := (q108xInput.drop 252)
theorem z401Ok : Cover pMiddleOne .small 4 z401 :=
  (q108xDone.slice (offset:=252) (m:=4) (by decide +kernel)).apply (z400Ok.routeTo (v:=(q108xLeft.drop 252)) (code:=0x0006000400020000) (by decide +kernel) (by decide +kernel)) (z400Ok.routeTo (v:=(q108xRight.drop 252)) (code:=0x0007000500030001) (by decide +kernel) (by decide +kernel))
def z402 : Cubes := (q108xInput.drop 256)
theorem z402Ok : Cover pMiddleOne .small 2 z402 :=
  (q108xDone.slice (offset:=256) (m:=2) (by decide +kernel)).apply (z401Ok.routeTo (v:=(q108xLeft.drop 256)) (code:=0x00020000) (by decide +kernel) (by decide +kernel)) (z401Ok.routeTo (v:=(q108xRight.drop 256)) (code:=0x00030001) (by decide +kernel) (by decide +kernel))
def z403 : Cubes := (q108xInput.drop 258)
theorem z403Ok : Cover pMiddleOne .small 1 z403 :=
  (q108xDone.slice (offset:=258) (m:=1) (by decide +kernel)).apply (z402Ok.routeTo (v:=(q108xLeft.drop 258)) (code:=0x0000) (by decide +kernel) (by decide +kernel)) (z402Ok.routeTo (v:=(q108xRight.drop 258)) (code:=0x0001) (by decide +kernel) (by decide +kernel))
theorem complete : Certified pMiddleOne .small (start pMiddleOne .small) :=
  z403Ok.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenOneSmall
