import FreeOrder.FullInfo.BatchRoute
import FreeOrder.FullInfo.Small13.B75N00018
import FreeOrder.FullInfo.Small13.B76N00017
import FreeOrder.FullInfo.Small13.B76N00014
import FreeOrder.FullInfo.Small13.B76N00114
import FreeOrder.FullInfo.Small13.B76N00266
import FreeOrder.FullInfo.Small13.B76N00560
import FreeOrder.FullInfo.Small13.B76N00519
import FreeOrder.FullInfo.Small13.B77N00032
import FreeOrder.FullInfo.Small13.B77N00024
import FreeOrder.FullInfo.Small13.B77N00013
import FreeOrder.FullInfo.Small13.B77N00016
import FreeOrder.FullInfo.Small13.B77N00049
import FreeOrder.FullInfo.Small13.B77N00304
import FreeOrder.FullInfo.Small13.B77N00453
import FreeOrder.FullInfo.Small13.B77N00641
import FreeOrder.FullInfo.Small13.B77N00757
import FreeOrder.FullInfo.Small13.B77N00779
import FreeOrder.FullInfo.Small13.B77N00126
import FreeOrder.FullInfo.Small13.B78N00012
import FreeOrder.FullInfo.Small13.B78N00521
import FreeOrder.FullInfo.Small13.B78N00059
import FreeOrder.FullInfo.Small13.B78N00031
import FreeOrder.FullInfo.Small13.B78N00796
import FreeOrder.FullInfo.Small13.B78N00052
import FreeOrder.FullInfo.Small13.B78N00124
import FreeOrder.FullInfo.Small13.B78N00651
import FreeOrder.FullInfo.Small13.B78N00621
import FreeOrder.FullInfo.Small13.B78N00047
import FreeOrder.FullInfo.Small13.B78N00211
import FreeOrder.FullInfo.Small13.B79N00046
import FreeOrder.FullInfo.Small13.B79N00123
import FreeOrder.FullInfo.Small13.B79N00011
import FreeOrder.FullInfo.Small13.B79N00030
import FreeOrder.FullInfo.Small13.B79N00460
import FreeOrder.FullInfo.Small13.B79N00991
import FreeOrder.FullInfo.Small13.B79N00841
import FreeOrder.FullInfo.Small13.B79N00352
import FreeOrder.FullInfo.Small13.B79N00488
import FreeOrder.FullInfo.Small13.B80N00010
import FreeOrder.FullInfo.Small13.B80N00161
import FreeOrder.FullInfo.Small13.B80N00063
import FreeOrder.FullInfo.Small13.B80N01010
import FreeOrder.FullInfo.Small13.B80N00136
import FreeOrder.FullInfo.Small13.B80N00599
import FreeOrder.FullInfo.Small13.B80N00618
import FreeOrder.FullInfo.Small13.B80N00121
import FreeOrder.FullInfo.Small13.B81N01022
import FreeOrder.FullInfo.Small13.B81N00120
import FreeOrder.FullInfo.Small13.B81N00343
import FreeOrder.FullInfo.Small13.B81N00009
import FreeOrder.FullInfo.Small13.B81N00062
import FreeOrder.FullInfo.Small13.B81N00973
import FreeOrder.FullInfo.Small13.B82N01067
import FreeOrder.FullInfo.Small13.B82N00008
import FreeOrder.FullInfo.Small13.B82N00429
import FreeOrder.FullInfo.Small13.B82N00342
import FreeOrder.FullInfo.Small13.B82N00177
import FreeOrder.FullInfo.Small13.B82N01082
import FreeOrder.FullInfo.Small13.B82N00341
import FreeOrder.FullInfo.Small13.B83N00340
import FreeOrder.FullInfo.Small13.B83N00007
import FreeOrder.FullInfo.Small13.B83N00472
import FreeOrder.FullInfo.Small13.B83N01077
import FreeOrder.FullInfo.Small13.B83N01084
import FreeOrder.FullInfo.Small13.B83N01091
import FreeOrder.FullInfo.Small13.B83N01096
import FreeOrder.FullInfo.Small13.B83N01102
import FreeOrder.FullInfo.Small13.B83N01103
import FreeOrder.FullInfo.Small13.B83N01105
import FreeOrder.FullInfo.Small13.B83N01106
import FreeOrder.FullInfo.Small13.B84N00006
import FreeOrder.FullInfo.Small13.B84N00833
import FreeOrder.FullInfo.Small13.B84N01111
import FreeOrder.FullInfo.Small13.B84N01112
import FreeOrder.FullInfo.Small13.B85N00832
import FreeOrder.FullInfo.Small13.B85N00005
import FreeOrder.FullInfo.Small13.B85N01113
import FreeOrder.FullInfo.Small13.B86N00004
import FreeOrder.FullInfo.Small13.B86N01114
import FreeOrder.FullInfo.Small13.B87N00003
import FreeOrder.FullInfo.Small13.B87N01115
import FreeOrder.FullInfo.Small13.B88N00002
import FreeOrder.FullInfo.Small13.B89N00001
import FreeOrder.FullInfo.Small13.B89N01116
import FreeOrder.FullInfo.Small13.B90N00000
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q2xIn : Cubes := q1xInput.route 4 0x0003000100020000
theorem q2xValid : Solved p13 .small 75 4 q2xIn :=
  q1xDone.route (code:=0x0003000100020000) (by decide +kernel)
theorem q4xValid : Solved p13 .small 76 2 q3xInput :=
  q3xDone ((q2xValid.slice (a:=0) (m:=2) (by decide +kernel)).replace (v:=q3xLeft) (by decide +kernel)) ((q2xValid.slice (a:=2) (m:=2) (by decide +kernel)).replace (v:=q3xRight) (by decide +kernel))
def q10xIn : Cubes := q3xInput.append 2 q5xInput
theorem q10xValid : Solved p13 .small 76 42 q10xIn :=
  q4xValid.append q5xDone
def q11xIn : Cubes := q6xInput.append 40 q7xInput
theorem q11xValid : Solved p13 .small 76 80 q11xIn :=
  q6xDone.append q7xDone
def q12xIn : Cubes := q8xInput.append 6 q9xInput
theorem q12xValid : Solved p13 .small 76 8 q12xIn :=
  q8xDone.append q9xDone
def q13xIn : Cubes := q10xIn.append 42 q11xIn
theorem q13xValid : Solved p13 .small 76 122 q13xIn :=
  q10xValid.append q11xValid
def q14xIn : Cubes := q13xIn.append 122 q12xIn
theorem q14xValid : Solved p13 .small 76 130 q14xIn :=
  q13xValid.append q12xValid
def q15xIn : Cubes := q14xIn.route 130 0x006f006d006b0055002d002b001f001d0001006e006c006a0054002c002a001e001c0000006500630061005f005b00590057004f004d004b00490047004500430041003f003d003b002f00250023001b00190017001500070003006400620060005e005a00580056004e004c004a00480046004400420040003e003c003a002e00240022001a0018001600140006000200790077007500730081008000390037003500330031002900050078007600740072007100700038003600340032003000280004007f007d007b00690067005d005300510027002100130011000f000d000b0009007e007c007a00680066005c005200500026002000120010000e000c000a0008
theorem q15xValid : Solved p13 .small 76 130 q15xIn :=
  q14xValid.route (code:=0x006f006d006b0055002d002b001f001d0001006e006c006a0054002c002a001e001c0000006500630061005f005b00590057004f004d004b00490047004500430041003f003d003b002f00250023001b00190017001500070003006400620060005e005a00580056004e004c004a00480046004400420040003e003c003a002e00240022001a0018001600140006000200790077007500730081008000390037003500330031002900050078007600740072007100700038003600340032003000280004007f007d007b00690067005d005300510027002100130011000f000d000b0009007e007c007a00680066005c005200500026002000120010000e000c000a0008) (by decide +kernel)
theorem q17xValid : Solved p13 .small 77 16 q16xInput :=
  q16xDone ((q15xValid.slice (a:=0) (m:=16) (by decide +kernel)).replace (v:=q16xLeft) (by decide +kernel)) ((q15xValid.slice (a:=16) (m:=16) (by decide +kernel)).replace (v:=q16xRight) (by decide +kernel))
theorem q19xValid : Solved p13 .small 77 13 q18xInput :=
  q18xDone ((q15xValid.slice (a:=32) (m:=13) (by decide +kernel)).replace (v:=q18xLeft) (by decide +kernel)) ((q15xValid.slice (a:=45) (m:=13) (by decide +kernel)).replace (v:=q18xRight) (by decide +kernel))
theorem q21xValid : Solved p13 .small 77 27 q20xInput :=
  q20xDone ((q15xValid.slice (a:=58) (m:=27) (by decide +kernel)).replace (v:=q20xLeft) (by decide +kernel)) ((q15xValid.slice (a:=85) (m:=27) (by decide +kernel)).replace (v:=q20xRight) (by decide +kernel))
theorem q23xValid : Solved p13 .small 77 9 q22xInput :=
  q22xDone ((q15xValid.slice (a:=112) (m:=9) (by decide +kernel)).replace (v:=q22xLeft) (by decide +kernel)) ((q15xValid.slice (a:=121) (m:=9) (by decide +kernel)).replace (v:=q22xRight) (by decide +kernel))
def q31xIn : Cubes := q16xInput.append 16 q18xInput
theorem q31xValid : Solved p13 .small 77 29 q31xIn :=
  q17xValid.append q19xValid
def q32xIn : Cubes := q20xInput.append 27 q22xInput
theorem q32xValid : Solved p13 .small 77 36 q32xIn :=
  q21xValid.append q23xValid
def q33xIn : Cubes := q24xInput.append 40 q25xInput
theorem q33xValid : Solved p13 .small 77 80 q33xIn :=
  q24xDone.append q25xDone
def q34xIn : Cubes := q26xInput.append 40 q27xInput
theorem q34xValid : Solved p13 .small 77 80 q34xIn :=
  q26xDone.append q27xDone
def q35xIn : Cubes := q28xInput.append 28 q29xInput
theorem q35xValid : Solved p13 .small 77 33 q35xIn :=
  q28xDone.append q29xDone
def q36xIn : Cubes := q31xIn.append 29 q32xIn
theorem q36xValid : Solved p13 .small 77 65 q36xIn :=
  q31xValid.append q32xValid
def q37xIn : Cubes := q33xIn.append 80 q34xIn
theorem q37xValid : Solved p13 .small 77 160 q37xIn :=
  q33xValid.append q34xValid
def q38xIn : Cubes := q35xIn.append 33 q30xInput
theorem q38xValid : Solved p13 .small 77 35 q38xIn :=
  q35xValid.append q30xDone
def q39xIn : Cubes := q36xIn.append 65 q37xIn
theorem q39xValid : Solved p13 .small 77 225 q39xIn :=
  q36xValid.append q37xValid
def q40xIn : Cubes := q39xIn.append 225 q38xIn
theorem q40xValid : Solved p13 .small 77 260 q40xIn :=
  q39xValid.append q38xValid
def q41xIn : Cubes := q40xIn.route 260 0x00ee00ec00d700d500d300d100bc00ba00b800b600b4008a000c00090026002400220020000500ed00eb00d600d400d200d000bb00b900b700b500b30089000b0008004e00230021001f000400fc00fa00f800f700f500f300f100f000fb00f9010100f600f400f2010000ef00ff00ea00e800e700e500e100df00dd00db00cb00c900c300c1000f00be00a600a4006900670060005e005c005a0058005600540050004d0016004b004a0013003c001100060046003a00420003000100fe00e900fd00e600e400e000de00dc00da00ca00c800c200c000bf00bd00a500a300680066005f005d005b0059005700550053004f004c0015001400490012003b000700470045003900410002000000b200b000af00ad00a900a800a0009e009c009a00650064004400b1000e00ae00ac000d00a7009f009d009b0099000a0063004300e300d900cf00cd00c700c500ab001c001a00a200e200d800ce00cc00c600c400aa001b0019001800a100980096009400920090008e008c00880086008400400081007f007d003f007b00790077007500730071006f00370035006d006b0033006200610030002e002c002a0052005100250048001e003800170097009500930091008f008d008b00870085008300820080007e007c003e007a00780076007400720070006e00360034006c006a00320031003d002f002d002b002900280027010301020010001d
theorem q41xValid : Solved p13 .small 77 260 q41xIn :=
  q40xValid.route (code:=0x00ee00ec00d700d500d300d100bc00ba00b800b600b4008a000c00090026002400220020000500ed00eb00d600d400d200d000bb00b900b700b500b30089000b0008004e00230021001f000400fc00fa00f800f700f500f300f100f000fb00f9010100f600f400f2010000ef00ff00ea00e800e700e500e100df00dd00db00cb00c900c300c1000f00be00a600a4006900670060005e005c005a0058005600540050004d0016004b004a0013003c001100060046003a00420003000100fe00e900fd00e600e400e000de00dc00da00ca00c800c200c000bf00bd00a500a300680066005f005d005b0059005700550053004f004c0015001400490012003b000700470045003900410002000000b200b000af00ad00a900a800a0009e009c009a00650064004400b1000e00ae00ac000d00a7009f009d009b0099000a0063004300e300d900cf00cd00c700c500ab001c001a00a200e200d800ce00cc00c600c400aa001b0019001800a100980096009400920090008e008c00880086008400400081007f007d003f007b00790077007500730071006f00370035006d006b0033006200610030002e002c002a0052005100250048001e003800170097009500930091008f008d008b00870085008300820080007e007c003e007a00780076007400720070006e00360034006c006a00320031003d002f002d002b002900280027010301020010001d) (by decide +kernel)
theorem q43xValid : Solved p13 .small 78 40 q42xInput :=
  q42xDone ((q41xValid.slice (a:=0) (m:=40) (by decide +kernel)).replace (v:=q42xLeft) (by decide +kernel)) ((q41xValid.slice (a:=40) (m:=40) (by decide +kernel)).replace (v:=q42xRight) (by decide +kernel))
theorem q45xValid : Solved p13 .small 78 10 q44xInput :=
  q44xDone ((q41xValid.slice (a:=80) (m:=10) (by decide +kernel)).replace (v:=q44xLeft) (by decide +kernel)) ((q41xValid.slice (a:=90) (m:=10) (by decide +kernel)).replace (v:=q44xRight) (by decide +kernel))
theorem q47xValid : Solved p13 .small 78 13 q46xInput :=
  q46xDone ((q41xValid.slice (a:=100) (m:=13) (by decide +kernel)).replace (v:=q46xLeft) (by decide +kernel)) ((q41xValid.slice (a:=113) (m:=13) (by decide +kernel)).replace (v:=q46xRight) (by decide +kernel))
theorem q49xValid : Solved p13 .small 78 40 q48xInput :=
  q48xDone ((q41xValid.slice (a:=126) (m:=40) (by decide +kernel)).replace (v:=q48xLeft) (by decide +kernel)) ((q41xValid.slice (a:=166) (m:=40) (by decide +kernel)).replace (v:=q48xRight) (by decide +kernel))
theorem q51xValid : Solved p13 .small 78 8 q50xInput :=
  q50xDone ((q41xValid.slice (a:=206) (m:=8) (by decide +kernel)).replace (v:=q50xLeft) (by decide +kernel)) ((q41xValid.slice (a:=214) (m:=8) (by decide +kernel)).replace (v:=q50xRight) (by decide +kernel))
theorem q53xValid : Solved p13 .small 78 19 q52xInput :=
  q52xDone ((q41xValid.slice (a:=222) (m:=19) (by decide +kernel)).replace (v:=q52xLeft) (by decide +kernel)) ((q41xValid.slice (a:=241) (m:=19) (by decide +kernel)).replace (v:=q52xRight) (by decide +kernel))
def q59xIn : Cubes := q42xInput.append 40 q44xInput
theorem q59xValid : Solved p13 .small 78 50 q59xIn :=
  q43xValid.append q45xValid
def q60xIn : Cubes := q46xInput.append 13 q48xInput
theorem q60xValid : Solved p13 .small 78 53 q60xIn :=
  q47xValid.append q49xValid
def q61xIn : Cubes := q50xInput.append 8 q52xInput
theorem q61xValid : Solved p13 .small 78 27 q61xIn :=
  q51xValid.append q53xValid
def q62xIn : Cubes := q54xInput.append 40 q55xInput
theorem q62xValid : Solved p13 .small 78 78 q62xIn :=
  q54xDone.append q55xDone
def q63xIn : Cubes := q56xInput.append 10 q57xInput
theorem q63xValid : Solved p13 .small 78 14 q63xIn :=
  q56xDone.append q57xDone
def q64xIn : Cubes := q59xIn.append 50 q60xIn
theorem q64xValid : Solved p13 .small 78 103 q64xIn :=
  q59xValid.append q60xValid
def q65xIn : Cubes := q61xIn.append 27 q62xIn
theorem q65xValid : Solved p13 .small 78 105 q65xIn :=
  q61xValid.append q62xValid
def q66xIn : Cubes := q63xIn.append 14 q58xInput
theorem q66xValid : Solved p13 .small 78 18 q66xIn :=
  q63xValid.append q58xDone
def q67xIn : Cubes := q64xIn.append 103 q65xIn
theorem q67xValid : Solved p13 .small 78 208 q67xIn :=
  q64xValid.append q65xValid
def q68xIn : Cubes := q67xIn.append 208 q66xIn
theorem q68xValid : Solved p13 .small 78 226 q68xIn :=
  q67xValid.append q66xValid
def q69xIn : Cubes := q68xIn.route 226 0x00cd00cb00c900c700c600c400bd00bb006d006b006500630061005f005d005b005900d1003a002a002800260024001700100034000c000900070005004000cc00ca00c800d900c500d800d5006e006c006a006400620060005e005c005a005800d0003900290027002500970016000f0033000b000800060004003f00bc00ba008100b8003100b600b400d200b100af00ad007f007d00ac002f002d00aa007b007a0078003e003c0038003600230021008f008d008b00890032000100d400b9008000b700d300b500b300b200b000ae0030007e007c00ab002e002c00a900a800790077003d003b0037003500220020008e008c008a0088006f00000069006700dd00dc00a0009d00e0001f001d001b0019001500130011000e000a00db00020068006600a300e1002b009c009b001e001c001a0018001400120075000d00740003008200cf00c300c100d700bf00a700a500a2009f009e00df0099009600940076009100550087008600510085008400de00830073004a00480046007200430071004100ce00c200c000d600be00a600a400a100570056009a009800950093009200900054005300520050004f004e004d004c004b00490047004500440042007000da
theorem q69xValid : Solved p13 .small 78 226 q69xIn :=
  q68xValid.route (code:=0x00cd00cb00c900c700c600c400bd00bb006d006b006500630061005f005d005b005900d1003a002a002800260024001700100034000c000900070005004000cc00ca00c800d900c500d800d5006e006c006a006400620060005e005c005a005800d0003900290027002500970016000f0033000b000800060004003f00bc00ba008100b8003100b600b400d200b100af00ad007f007d00ac002f002d00aa007b007a0078003e003c0038003600230021008f008d008b00890032000100d400b9008000b700d300b500b300b200b000ae0030007e007c00ab002e002c00a900a800790077003d003b0037003500220020008e008c008a0088006f00000069006700dd00dc00a0009d00e0001f001d001b0019001500130011000e000a00db00020068006600a300e1002b009c009b001e001c001a0018001400120075000d00740003008200cf00c300c100d700bf00a700a500a2009f009e00df0099009600940076009100550087008600510085008400de00830073004a00480046007200430071004100ce00c200c000d600be00a600a400a100570056009a009800950093009200900054005300520050004f004e004d004c004b00490047004500440042007000da) (by decide +kernel)
theorem q71xValid : Solved p13 .small 79 32 q70xInput :=
  q70xDone ((q69xValid.slice (a:=0) (m:=32) (by decide +kernel)).replace (v:=q70xLeft) (by decide +kernel)) ((q69xValid.slice (a:=32) (m:=32) (by decide +kernel)).replace (v:=q70xRight) (by decide +kernel))
theorem q73xValid : Solved p13 .small 79 18 q72xInput :=
  q72xDone ((q69xValid.slice (a:=64) (m:=18) (by decide +kernel)).replace (v:=q72xLeft) (by decide +kernel)) ((q69xValid.slice (a:=82) (m:=18) (by decide +kernel)).replace (v:=q72xRight) (by decide +kernel))
theorem q75xValid : Solved p13 .small 79 32 q74xInput :=
  q74xDone ((q69xValid.slice (a:=100) (m:=32) (by decide +kernel)).replace (v:=q74xLeft) (by decide +kernel)) ((q69xValid.slice (a:=132) (m:=32) (by decide +kernel)).replace (v:=q74xRight) (by decide +kernel))
theorem q77xValid : Solved p13 .small 79 31 q76xInput :=
  q76xDone ((q69xValid.slice (a:=164) (m:=31) (by decide +kernel)).replace (v:=q76xLeft) (by decide +kernel)) ((q69xValid.slice (a:=195) (m:=31) (by decide +kernel)).replace (v:=q76xRight) (by decide +kernel))
def q83xIn : Cubes := q70xInput.append 32 q72xInput
theorem q83xValid : Solved p13 .small 79 50 q83xIn :=
  q71xValid.append q73xValid
def q84xIn : Cubes := q74xInput.append 32 q76xInput
theorem q84xValid : Solved p13 .small 79 63 q84xIn :=
  q75xValid.append q77xValid
def q85xIn : Cubes := q78xInput.append 40 q79xInput
theorem q85xValid : Solved p13 .small 79 54 q85xIn :=
  q78xDone.append q79xDone
def q86xIn : Cubes := q80xInput.append 7 q81xInput
theorem q86xValid : Solved p13 .small 79 9 q86xIn :=
  q80xDone.append q81xDone
def q87xIn : Cubes := q83xIn.append 50 q84xIn
theorem q87xValid : Solved p13 .small 79 113 q87xIn :=
  q83xValid.append q84xValid
def q88xIn : Cubes := q85xIn.append 54 q86xIn
theorem q88xValid : Solved p13 .small 79 63 q88xIn :=
  q85xValid.append q86xValid
def q89xIn : Cubes := q87xIn.append 113 q88xIn
theorem q89xValid : Solved p13 .small 79 176 q89xIn :=
  q87xValid.append q88xValid
def q90xIn : Cubes := q89xIn.append 176 q82xInput
theorem q90xValid : Solved p13 .small 79 178 q90xIn :=
  q89xValid.append q82xDone
def q91xIn : Cubes := q90xIn.route 178 0x0031003d0017003b00390026000e000a00060030003c0016003a00380025000d0009000500a600a400a500a300a200a0009e009c009a0098009400920090008e008d008b00ac001f0080007f006e006c00aa001e001d001c002d005d002c005b001400710012002a00280024002300570022000c005400210004000200a1009f009d009b0099009700930091008f00ad008c008a008900ab0070006f006d006b007e00a900a8001b005e005c002b0015005a00130011002900270058000f00560055000b005300200003000100960088008600840082007d007c007b0079004f0078004b004600440041003f0077001a00b100740010000800950087008500830081006a0051007a00a70066004c004a004500430040003e005f0019007500180059000700690068004e004d00490063006200610076007300b00037003600350033005200500067006500640048004700420060002f002e007200af00ae003400000032
theorem q91xValid : Solved p13 .small 79 178 q91xIn :=
  q90xValid.route (code:=0x0031003d0017003b00390026000e000a00060030003c0016003a00380025000d0009000500a600a400a500a300a200a0009e009c009a0098009400920090008e008d008b00ac001f0080007f006e006c00aa001e001d001c002d005d002c005b001400710012002a00280024002300570022000c005400210004000200a1009f009d009b0099009700930091008f00ad008c008a008900ab0070006f006d006b007e00a900a8001b005e005c002b0015005a00130011002900270058000f00560055000b005300200003000100960088008600840082007d007c007b0079004f0078004b004600440041003f0077001a00b100740010000800950087008500830081006a0051007a00a70066004c004a004500430040003e005f0019007500180059000700690068004e004d00490063006200610076007300b00037003600350033005200500067006500640048004700420060002f002e007200af00ae003400000032) (by decide +kernel)
theorem q93xValid : Solved p13 .small 80 16 q92xInput :=
  q92xDone ((q91xValid.slice (a:=0) (m:=16) (by decide +kernel)).replace (v:=q92xLeft) (by decide +kernel)) ((q91xValid.slice (a:=16) (m:=16) (by decide +kernel)).replace (v:=q92xRight) (by decide +kernel))
theorem q95xValid : Solved p13 .small 80 22 q94xInput :=
  q94xDone ((q91xValid.slice (a:=32) (m:=22) (by decide +kernel)).replace (v:=q94xLeft) (by decide +kernel)) ((q91xValid.slice (a:=54) (m:=22) (by decide +kernel)).replace (v:=q94xRight) (by decide +kernel))
theorem q97xValid : Solved p13 .small 80 40 q96xInput :=
  q96xDone ((q91xValid.slice (a:=76) (m:=40) (by decide +kernel)).replace (v:=q96xLeft) (by decide +kernel)) ((q91xValid.slice (a:=116) (m:=40) (by decide +kernel)).replace (v:=q96xRight) (by decide +kernel))
theorem q99xValid : Solved p13 .small 80 2 q98xInput :=
  q98xDone ((q91xValid.slice (a:=156) (m:=2) (by decide +kernel)).replace (v:=q98xLeft) (by decide +kernel)) ((q91xValid.slice (a:=158) (m:=2) (by decide +kernel)).replace (v:=q98xRight) (by decide +kernel))
theorem q101xValid : Solved p13 .small 80 9 q100xInput :=
  q100xDone ((q91xValid.slice (a:=160) (m:=9) (by decide +kernel)).replace (v:=q100xLeft) (by decide +kernel)) ((q91xValid.slice (a:=169) (m:=9) (by decide +kernel)).replace (v:=q100xRight) (by decide +kernel))
def q105xIn : Cubes := q92xInput.append 16 q94xInput
theorem q105xValid : Solved p13 .small 80 38 q105xIn :=
  q93xValid.append q95xValid
def q106xIn : Cubes := q96xInput.append 40 q98xInput
theorem q106xValid : Solved p13 .small 80 42 q106xIn :=
  q97xValid.append q99xValid
def q107xIn : Cubes := q100xInput.append 9 q102xInput
theorem q107xValid : Solved p13 .small 80 31 q107xIn :=
  q101xValid.append q102xDone
def q108xIn : Cubes := q103xInput.append 5 q104xInput
theorem q108xValid : Solved p13 .small 80 7 q108xIn :=
  q103xDone.append q104xDone
def q109xIn : Cubes := q105xIn.append 38 q106xIn
theorem q109xValid : Solved p13 .small 80 80 q109xIn :=
  q105xValid.append q106xValid
def q110xIn : Cubes := q107xIn.append 31 q108xIn
theorem q110xValid : Solved p13 .small 80 38 q110xIn :=
  q107xValid.append q108xValid
def q111xIn : Cubes := q109xIn.append 80 q110xIn
theorem q111xValid : Solved p13 .small 80 118 q111xIn :=
  q109xValid.append q110xValid
def q112xIn : Cubes := q111xIn.route 118 0x00630060005e003000270062005f0025002f002600240023002200210015001400130012001100100001005d0073005c005b006f000700590006005300500000000f000d000b000900750003000e000c000a000800040002006e006c006a006800670065004e004c006100490047004500430041003f003d003b003900200072001e005a0058001b00190017005700560035000500330054002e002c005200510028006d006b0069004f00660064004d004b004a00480046004400420040003e003c003a0038001f0071001d0070001c001a00180016003700360055003400320031002d002b002a00290074
theorem q112xValid : Solved p13 .small 80 118 q112xIn :=
  q111xValid.route (code:=0x00630060005e003000270062005f0025002f002600240023002200210015001400130012001100100001005d0073005c005b006f000700590006005300500000000f000d000b000900750003000e000c000a000800040002006e006c006a006800670065004e004c006100490047004500430041003f003d003b003900200072001e005a0058001b00190017005700560035000500330054002e002c005200510028006d006b0069004f00660064004d004b004a00480046004400420040003e003c003a0038001f0071001d0070001c001a00180016003700360055003400320031002d002b002a00290074) (by decide +kernel)
theorem q115xValid : Solved p13 .small 81 37 q114xInput :=
  q114xDone ((q112xValid.slice (a:=0) (m:=37) (by decide +kernel)).replace (v:=q114xLeft) (by decide +kernel)) ((q112xValid.slice (a:=37) (m:=37) (by decide +kernel)).replace (v:=q114xRight) (by decide +kernel))
theorem q117xValid : Solved p13 .small 81 6 q116xInput :=
  q116xDone ((q112xValid.slice (a:=74) (m:=6) (by decide +kernel)).replace (v:=q116xLeft) (by decide +kernel)) ((q112xValid.slice (a:=80) (m:=6) (by decide +kernel)).replace (v:=q116xRight) (by decide +kernel))
theorem q119xValid : Solved p13 .small 81 11 q118xInput :=
  q118xDone ((q112xValid.slice (a:=86) (m:=11) (by decide +kernel)).replace (v:=q118xLeft) (by decide +kernel)) ((q112xValid.slice (a:=97) (m:=11) (by decide +kernel)).replace (v:=q118xRight) (by decide +kernel))
theorem q121xValid : Solved p13 .small 81 5 q120xInput :=
  q120xDone ((q112xValid.slice (a:=108) (m:=5) (by decide +kernel)).replace (v:=q120xLeft) (by decide +kernel)) ((q112xValid.slice (a:=113) (m:=5) (by decide +kernel)).replace (v:=q120xRight) (by decide +kernel))
def q123xIn : Cubes := q113xInput.append 2 q114xInput
theorem q123xValid : Solved p13 .small 81 39 q123xIn :=
  q113xDone.append q115xValid
def q124xIn : Cubes := q116xInput.append 6 q118xInput
theorem q124xValid : Solved p13 .small 81 17 q124xIn :=
  q117xValid.append q119xValid
def q125xIn : Cubes := q120xInput.append 5 q122xInput
theorem q125xValid : Solved p13 .small 81 22 q125xIn :=
  q121xValid.append q122xDone
def q126xIn : Cubes := q123xIn.append 39 q124xIn
theorem q126xValid : Solved p13 .small 81 56 q126xIn :=
  q123xValid.append q124xValid
def q127xIn : Cubes := q126xIn.append 56 q125xIn
theorem q127xValid : Solved p13 .small 81 78 q127xIn :=
  q126xValid.append q125xValid
def q128xIn : Cubes := q127xIn.route 78 0x00060004000500030047004400420000003c003b003a00140012002c002b002a0029000c000a00280046004300410040003f003e003d001300110010000f000e000d000b00090027004d004b004900450001002400220020001e001c001a001800160008004c004a00480026002500230021001f001d001b001900170015000700370035003300310039002e00380036003400320030002f0002002d
theorem q128xValid : Solved p13 .small 81 78 q128xIn :=
  q127xValid.route (code:=0x00060004000500030047004400420000003c003b003a00140012002c002b002a0029000c000a00280046004300410040003f003e003d001300110010000f000e000d000b00090027004d004b004900450001002400220020001e001c001a001800160008004c004a00480026002500230021001f001d001b001900170015000700370035003300310039002e00380036003400320030002f0002002d) (by decide +kernel)
theorem q131xValid : Solved p13 .small 82 7 q130xInput :=
  q130xDone ((q128xValid.slice (a:=0) (m:=7) (by decide +kernel)).replace (v:=q130xLeft) (by decide +kernel)) ((q128xValid.slice (a:=7) (m:=7) (by decide +kernel)).replace (v:=q130xRight) (by decide +kernel))
theorem q133xValid : Solved p13 .small 82 14 q132xInput :=
  q132xDone ((q128xValid.slice (a:=14) (m:=14) (by decide +kernel)).replace (v:=q132xLeft) (by decide +kernel)) ((q128xValid.slice (a:=28) (m:=14) (by decide +kernel)).replace (v:=q132xRight) (by decide +kernel))
theorem q135xValid : Solved p13 .small 82 16 q134xInput :=
  q134xDone ((q128xValid.slice (a:=42) (m:=16) (by decide +kernel)).replace (v:=q134xLeft) (by decide +kernel)) ((q128xValid.slice (a:=58) (m:=16) (by decide +kernel)).replace (v:=q134xRight) (by decide +kernel))
theorem q137xValid : Solved p13 .small 82 2 q136xInput :=
  q136xDone ((q128xValid.slice (a:=74) (m:=2) (by decide +kernel)).replace (v:=q136xLeft) (by decide +kernel)) ((q128xValid.slice (a:=76) (m:=2) (by decide +kernel)).replace (v:=q136xRight) (by decide +kernel))
def q140xIn : Cubes := q129xInput.append 1 q130xInput
theorem q140xValid : Solved p13 .small 82 8 q140xIn :=
  q129xDone.append q131xValid
def q141xIn : Cubes := q132xInput.append 14 q134xInput
theorem q141xValid : Solved p13 .small 82 30 q141xIn :=
  q133xValid.append q135xValid
def q142xIn : Cubes := q136xInput.append 2 q138xInput
theorem q142xValid : Solved p13 .small 82 9 q142xIn :=
  q137xValid.append q138xDone
def q143xIn : Cubes := q140xIn.append 8 q141xIn
theorem q143xValid : Solved p13 .small 82 38 q143xIn :=
  q140xValid.append q141xValid
def q144xIn : Cubes := q142xIn.append 9 q139xInput
theorem q144xValid : Solved p13 .small 82 10 q144xIn :=
  q142xValid.append q139xDone
def q145xIn : Cubes := q143xIn.append 38 q144xIn
theorem q145xValid : Solved p13 .small 82 48 q145xIn :=
  q143xValid.append q144xValid
def q146xIn : Cubes := q145xIn.route 48 0x002e002c002a0028001400120010000e000c0007000a001e001c001a00050018002d002b0029001500130011000f000d000b00060009001d001b00190004001700080027000200030026000100000024002200200016002500230021001f002f
theorem q146xValid : Solved p13 .small 82 48 q146xIn :=
  q145xValid.route (code:=0x002e002c002a0028001400120010000e000c0007000a001e001c001a00050018002d002b0029001500130011000f000d000b00060009001d001b00190004001700080027000200030026000100000024002200200016002500230021001f002f) (by decide +kernel)
theorem q148xValid : Solved p13 .small 83 5 q147xInput :=
  q147xDone ((q146xValid.slice (a:=0) (m:=5) (by decide +kernel)).replace (v:=q147xLeft) (by decide +kernel)) ((q146xValid.slice (a:=5) (m:=5) (by decide +kernel)).replace (v:=q147xRight) (by decide +kernel))
theorem q150xValid : Solved p13 .small 83 3 q149xInput :=
  q149xDone ((q146xValid.slice (a:=10) (m:=3) (by decide +kernel)).replace (v:=q149xLeft) (by decide +kernel)) ((q146xValid.slice (a:=13) (m:=3) (by decide +kernel)).replace (v:=q149xRight) (by decide +kernel))
theorem q152xValid : Solved p13 .small 83 16 q151xInput :=
  q151xDone ((q146xValid.slice (a:=16) (m:=16) (by decide +kernel)).replace (v:=q151xLeft) (by decide +kernel)) ((q146xValid.slice (a:=32) (m:=16) (by decide +kernel)).replace (v:=q151xRight) (by decide +kernel))
def q161xIn : Cubes := q147xInput.append 5 q149xInput
theorem q161xValid : Solved p13 .small 83 8 q161xIn :=
  q148xValid.append q150xValid
def q162xIn : Cubes := q151xInput.append 16 q153xInput
theorem q162xValid : Solved p13 .small 83 17 q162xIn :=
  q152xValid.append q153xDone
def q163xIn : Cubes := q154xInput.append 1 q155xInput
theorem q163xValid : Solved p13 .small 83 2 q163xIn :=
  q154xDone.append q155xDone
def q164xIn : Cubes := q156xInput.append 1 q157xInput
theorem q164xValid : Solved p13 .small 83 2 q164xIn :=
  q156xDone.append q157xDone
def q165xIn : Cubes := q158xInput.append 1 q159xInput
theorem q165xValid : Solved p13 .small 83 2 q165xIn :=
  q158xDone.append q159xDone
def q166xIn : Cubes := q161xIn.append 8 q162xIn
theorem q166xValid : Solved p13 .small 83 25 q166xIn :=
  q161xValid.append q162xValid
def q167xIn : Cubes := q163xIn.append 2 q164xIn
theorem q167xValid : Solved p13 .small 83 4 q167xIn :=
  q163xValid.append q164xValid
def q168xIn : Cubes := q165xIn.append 2 q160xInput
theorem q168xValid : Solved p13 .small 83 3 q168xIn :=
  q165xValid.append q160xDone
def q169xIn : Cubes := q166xIn.append 25 q167xIn
theorem q169xValid : Solved p13 .small 83 29 q169xIn :=
  q166xValid.append q167xValid
def q170xIn : Cubes := q169xIn.append 29 q168xIn
theorem q170xValid : Solved p13 .small 83 32 q170xIn :=
  q169xValid.append q168xValid
def q171xIn : Cubes := q170xIn.route 32 0x001f001d00170016001500140013001200110010000f000d001e001c001b001a001900180004000300020001000e000c000b000900070006000a000800000005
theorem q171xValid : Solved p13 .small 83 32 q171xIn :=
  q170xValid.route (code:=0x001f001d00170016001500140013001200110010000f000d001e001c001b001a001900180004000300020001000e000c000b000900070006000a000800000005) (by decide +kernel)
theorem q173xValid : Solved p13 .small 84 4 q172xInput :=
  q172xDone ((q171xValid.slice (a:=0) (m:=4) (by decide +kernel)).replace (v:=q172xLeft) (by decide +kernel)) ((q171xValid.slice (a:=4) (m:=4) (by decide +kernel)).replace (v:=q172xRight) (by decide +kernel))
theorem q175xValid : Solved p13 .small 84 12 q174xInput :=
  q174xDone ((q171xValid.slice (a:=8) (m:=12) (by decide +kernel)).replace (v:=q174xLeft) (by decide +kernel)) ((q171xValid.slice (a:=20) (m:=12) (by decide +kernel)).replace (v:=q174xRight) (by decide +kernel))
def q178xIn : Cubes := q172xInput.append 4 q174xInput
theorem q178xValid : Solved p13 .small 84 16 q178xIn :=
  q173xValid.append q175xValid
def q179xIn : Cubes := q176xInput.append 1 q177xInput
theorem q179xValid : Solved p13 .small 84 2 q179xIn :=
  q176xDone.append q177xDone
def q180xIn : Cubes := q178xIn.append 16 q179xIn
theorem q180xValid : Solved p13 .small 84 18 q180xIn :=
  q178xValid.append q179xValid
def q181xIn : Cubes := q180xIn.route 18 0x00030001000200000011000f000d000b0009000700050010000e000c000a000800060004
theorem q181xValid : Solved p13 .small 84 18 q181xIn :=
  q180xValid.route (code:=0x00030001000200000011000f000d000b0009000700050010000e000c000a000800060004) (by decide +kernel)
theorem q183xValid : Solved p13 .small 85 7 q182xInput :=
  q182xDone ((q181xValid.slice (a:=0) (m:=7) (by decide +kernel)).replace (v:=q182xLeft) (by decide +kernel)) ((q181xValid.slice (a:=7) (m:=7) (by decide +kernel)).replace (v:=q182xRight) (by decide +kernel))
theorem q185xValid : Solved p13 .small 85 2 q184xInput :=
  q184xDone ((q181xValid.slice (a:=14) (m:=2) (by decide +kernel)).replace (v:=q184xLeft) (by decide +kernel)) ((q181xValid.slice (a:=16) (m:=2) (by decide +kernel)).replace (v:=q184xRight) (by decide +kernel))
def q187xIn : Cubes := q182xInput.append 7 q184xInput
theorem q187xValid : Solved p13 .small 85 9 q187xIn :=
  q183xValid.append q185xValid
def q188xIn : Cubes := q187xIn.append 9 q186xInput
theorem q188xValid : Solved p13 .small 85 10 q188xIn :=
  q187xValid.append q186xDone
def q189xIn : Cubes := q188xIn.route 10 0x0009000500030001000800060004000200000007
theorem q189xValid : Solved p13 .small 85 10 q189xIn :=
  q188xValid.route (code:=0x0009000500030001000800060004000200000007) (by decide +kernel)
theorem q191xValid : Solved p13 .small 86 5 q190xInput :=
  q190xDone ((q189xValid.slice (a:=0) (m:=5) (by decide +kernel)).replace (v:=q190xLeft) (by decide +kernel)) ((q189xValid.slice (a:=5) (m:=5) (by decide +kernel)).replace (v:=q190xRight) (by decide +kernel))
def q193xIn : Cubes := q190xInput.append 5 q192xInput
theorem q193xValid : Solved p13 .small 86 6 q193xIn :=
  q191xValid.append q192xDone
def q194xIn : Cubes := q193xIn.route 6 0x000500030001000400020000
theorem q194xValid : Solved p13 .small 86 6 q194xIn :=
  q193xValid.route (code:=0x000500030001000400020000) (by decide +kernel)
theorem q196xValid : Solved p13 .small 87 3 q195xInput :=
  q195xDone ((q194xValid.slice (a:=0) (m:=3) (by decide +kernel)).replace (v:=q195xLeft) (by decide +kernel)) ((q194xValid.slice (a:=3) (m:=3) (by decide +kernel)).replace (v:=q195xRight) (by decide +kernel))
def q198xIn : Cubes := q195xInput.append 3 q197xInput
theorem q198xValid : Solved p13 .small 87 4 q198xIn :=
  q196xValid.append q197xDone
def q199xIn : Cubes := q198xIn.route 4 0x0003000100020000
theorem q199xValid : Solved p13 .small 87 4 q199xIn :=
  q198xValid.route (code:=0x0003000100020000) (by decide +kernel)
theorem q201xValid : Solved p13 .small 88 2 q200xInput :=
  q200xDone ((q199xValid.slice (a:=0) (m:=2) (by decide +kernel)).replace (v:=q200xLeft) (by decide +kernel)) ((q199xValid.slice (a:=2) (m:=2) (by decide +kernel)).replace (v:=q200xRight) (by decide +kernel))
theorem q203xValid : Solved p13 .small 89 1 q202xInput :=
  q202xDone ((q201xValid.slice (a:=0) (m:=1) (by decide +kernel)).replace (v:=q202xLeft) (by decide +kernel)) ((q201xValid.slice (a:=1) (m:=1) (by decide +kernel)).replace (v:=q202xRight) (by decide +kernel))
def q205xIn : Cubes := q202xInput.append 1 q204xInput
theorem q205xValid : Solved p13 .small 89 2 q205xIn :=
  q203xValid.append q204xDone
theorem q207xValid : Solved p13 .small 90 1 q206xInput :=
  q206xDone ((q205xValid.slice (a:=0) (m:=1) (by decide +kernel)).replace (v:=q206xLeft) (by decide +kernel)) ((q205xValid.slice (a:=1) (m:=1) (by decide +kernel)).replace (v:=q206xRight) (by decide +kernel))
theorem complete : search make p13 .small (start p13 .small) 90 = none :=
  q207xValid.root (i:=0) (by decide +kernel) (by decide +kernel)
end FreeOrder.FullInfo.Packed.GenSmall13
