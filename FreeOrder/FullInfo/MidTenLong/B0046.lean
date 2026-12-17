import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.AuxGrid.Page04
import FreeOrder.FullInfo.AuxGrid.Page06
import FreeOrder.FullInfo.AuxGrid.Page07
import FreeOrder.FullInfo.AuxGrid.Page10
import FreeOrder.FullInfo.AuxGrid.Page14
import FreeOrder.FullInfo.AuxGrid.Page15
import FreeOrder.FullInfo.AuxGrid.Page19
import FreeOrder.FullInfo.AuxGrid.Page20
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.MidTenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidTenLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q46xRead1 : Source := (((Grid.page21504.discount.append 512 Grid.page23040.discount).append 1024 (Grid.page0.discount.append 512 Grid.page3072.discount)).append 2048 ((Grid.page6144.discount.append 512 Grid.page9216.discount).append 1024 Grid.page12288.discount))
private theorem q46xRead1Ok : q46xRead1.Valid 3584 Sample.v := (((Grid.verified21504.1.append Grid.verified23040.1).append (Grid.verified0.1.append Grid.verified3072.1)).append ((Grid.verified6144.1.append Grid.verified9216.1).append Grid.verified12288.1))
private def q46xRead2 : Source := (q46xRead1.block 10 0x40004000c000a00080006000600040002000000)
private theorem q46xRead2Ok : q46xRead2.Valid 10 Sample.v := (q46xRead1Ok.block (m:=10) (code:=0x40004000c000a00080006000600040002000000) (by decide +kernel))
private def q46xRead3 : Source := (((Grid.page23040.discount.append 512 Grid.page24576.discount).append 1024 (Grid.page1536.discount.append 512 Grid.page4608.discount)).append 2048 ((Grid.page7680.discount.append 512 Grid.page10752.discount).append 1024 (Grid.page13824.discount.append 512 Grid.page3072.discount)))
private theorem q46xRead3Ok : q46xRead3.Valid 4096 Sample.v := (((Grid.verified23040.1.append Grid.verified24576.1).append (Grid.verified1536.1.append Grid.verified4608.1)).append ((Grid.verified7680.1.append Grid.verified10752.1).append (Grid.verified13824.1.append Grid.verified3072.1)))
private def q46xRead4 : Source := (q46xRead3.block 10 0xe000e000c000a00080006000600040002000000)
private theorem q46xRead4Ok : q46xRead4.Valid 10 Sample.v := (q46xRead3Ok.block (m:=10) (code:=0xe000e000c000a00080006000600040002000000) (by decide +kernel))
private def q46xRead5 : Source := (Grid.page0.discount.pull 10 0x974698200000026934)
private theorem q46xRead5Ok : q46xRead5.Valid 10 Sample.v :=
  (Grid.verified0.1.pullFull 10 0x974698200000026934)
private def q46xRead6 : Source := (Grid.page0.discount.pull 10 0x20197c6d8401008066b35)
private theorem q46xRead6Ok : q46xRead6.Valid 10 Sample.v :=
  (Grid.verified0.1.pullFull 10 0x20197c6d8401008066b35)
private def q46xRead7 : Source := ((Grid.page3072.discount.append 512 Grid.page0.discount).append 1024 (Grid.page1536.discount.append 512 Grid.page2560.discount))
private theorem q46xRead7Ok : q46xRead7.Valid 2048 Sample.v := ((Grid.verified3072.1.append Grid.verified0.1).append (Grid.verified1536.1.append Grid.verified2560.1))
private def q46xRead8 : Source := (q46xRead7.block 10 0x200020000c60071071804e104e1020000df00df)
private theorem q46xRead8Ok : q46xRead8.Valid 10 Sample.v := (q46xRead7Ok.block (m:=10) (code:=0x200020000c60071071804e104e1020000df00df) (by decide +kernel))
private def q46xRead9 : Source := (q46xRead7.block 10 0x201020100c70072071904e204e2020100e000e0)
private theorem q46xRead9Ok : q46xRead9.Valid 10 Sample.v := (q46xRead7Ok.block (m:=10) (code:=0x201020100c70072071904e204e2020100e000e0) (by decide +kernel))
private def q46xRead10 : Source := ((Grid.page1536.discount.append 512 Grid.page0.discount).append 1024 Grid.page1024.discount)
private theorem q46xRead10Ok : q46xRead10.Valid 1536 Sample.v := ((Grid.verified1536.1.append Grid.verified0.1).append Grid.verified1024.1)
private def q46xRead11 : Source := (q46xRead10.block 10 0x200020000c60071051802e102e1020000df00df)
private theorem q46xRead11Ok : q46xRead11.Valid 10 Sample.v := (q46xRead10Ok.block (m:=10) (code:=0x200020000c60071051802e102e1020000df00df) (by decide +kernel))
private def q46xRead12 : Source := (((Grid.page7680.discount.append 512 Grid.page8192.discount).append 1024 (Grid.page512.discount.append 512 Grid.page2048.discount)).append 2048 ((Grid.page4096.discount.append 512 Grid.page5632.discount).append 1024 (Grid.page7168.discount.append 512 Grid.page1024.discount)))
private theorem q46xRead12Ok : q46xRead12.Valid 4096 Sample.v := (((Grid.verified7680.1.append Grid.verified8192.1).append (Grid.verified512.1.append Grid.verified2048.1)).append ((Grid.verified4096.1.append Grid.verified5632.1).append (Grid.verified7168.1.append Grid.verified1024.1)))
private def q46xRead13 : Source := (q46xRead12.block 10 0xee10ee10d440b19086d0651065105c203170017)
private theorem q46xRead13Ok : q46xRead13.Valid 10 Sample.v := (q46xRead12Ok.block (m:=10) (code:=0xee10ee10d440b19086d0651065105c203170017) (by decide +kernel))
private def q46xRead14 : Source := (((Grid.aux15104.phi.append 256 Grid.aux15872.phi).append 512 (Grid.aux512.phi.append 256 Grid.aux2304.phi)).append 1024 ((Grid.aux3328.phi.append 256 Grid.aux4608.phi).append 512 (Grid.aux6144.phi.append 256 Grid.aux1792.phi)))
private theorem q46xRead14Ok : q46xRead14.Valid 2048 Sample.phi := (((Grid.certified15104.phi.append Grid.certified15872.phi).append (Grid.certified512.phi.append Grid.certified2304.phi)).append ((Grid.certified3328.phi.append Grid.certified4608.phi).append (Grid.certified6144.phi.append Grid.certified1792.phi)))
private def q46xRead15 : Source := (q46xRead14.block 10 0x71e071e06bb05e6049203ae03ae023d01e800e8)
private theorem q46xRead15Ok : q46xRead15.Valid 10 Sample.phi := (q46xRead14Ok.block (m:=10) (code:=0x71e071e06bb05e6049203ae03ae023d01e800e8) (by decide +kernel))
private def q46xRead16 : Source := (((Grid.aux15104.dphi.append 256 Grid.aux15872.dphi).append 512 (Grid.aux512.dphi.append 256 Grid.aux2304.dphi)).append 1024 ((Grid.aux3328.dphi.append 256 Grid.aux4608.dphi).append 512 (Grid.aux6144.dphi.append 256 Grid.aux1792.dphi)))
private theorem q46xRead16Ok : q46xRead16.Valid 2048 Sample.dphi := (((Grid.certified15104.dphi.append Grid.certified15872.dphi).append (Grid.certified512.dphi.append Grid.certified2304.dphi)).append ((Grid.certified3328.dphi.append Grid.certified4608.dphi).append (Grid.certified6144.dphi.append Grid.certified1792.dphi)))
private def q46xRead17 : Source := (q46xRead16.block 10 0x71e071e06bb05e6049203ae03ae023d01e800e8)
private theorem q46xRead17Ok : q46xRead17.Valid 10 Sample.dphi := (q46xRead16Ok.block (m:=10) (code:=0x71e071e06bb05e6049203ae03ae023d01e800e8) (by decide +kernel))
private def q46xRead18 : Source := (q46xRead16.block 10 0x71f071f06bc05e7049303af03af023e01e900e9)
private theorem q46xRead18Ok : q46xRead18.Valid 10 Sample.dphi := (q46xRead16Ok.block (m:=10) (code:=0x71f071f06bc05e7049303af03af023e01e900e9) (by decide +kernel))
private def q46xRead19 : Source := (((Grid.aux19712.phi.append 256 Grid.aux21248.phi).append 512 (Grid.aux1536.phi.append 256 Grid.aux2816.phi)).append 1024 ((Grid.aux4608.phi.append 256 Grid.aux7424.phi).append 512 (Grid.aux10496.phi.append 256 Grid.aux3072.phi)))
private theorem q46xRead19Ok : q46xRead19.Valid 2048 Sample.phi := (((Grid.certified19712.phi.append Grid.certified21248.phi).append (Grid.certified1536.phi.append Grid.certified2816.phi)).append ((Grid.certified4608.phi.append Grid.certified7424.phi).append (Grid.certified10496.phi.append Grid.certified3072.phi)))
private def q46xRead20 : Source := (q46xRead19.block 10 0x7000700063a058f04e8031f031f020001210021)
private theorem q46xRead20Ok : q46xRead20.Valid 10 Sample.phi := (q46xRead19Ok.block (m:=10) (code:=0x7000700063a058f04e8031f031f020001210021) (by decide +kernel))
private def q46xRead21 : Source := (((Grid.aux19712.dphi.append 256 Grid.aux21248.dphi).append 512 (Grid.aux1536.dphi.append 256 Grid.aux2816.dphi)).append 1024 ((Grid.aux4608.dphi.append 256 Grid.aux7424.dphi).append 512 (Grid.aux10496.dphi.append 256 Grid.aux3072.dphi)))
private theorem q46xRead21Ok : q46xRead21.Valid 2048 Sample.dphi := (((Grid.certified19712.dphi.append Grid.certified21248.dphi).append (Grid.certified1536.dphi.append Grid.certified2816.dphi)).append ((Grid.certified4608.dphi.append Grid.certified7424.dphi).append (Grid.certified10496.dphi.append Grid.certified3072.dphi)))
private def q46xRead22 : Source := (q46xRead21.block 10 0x7000700063a058f04e8031f031f020001210021)
private theorem q46xRead22Ok : q46xRead22.Valid 10 Sample.dphi := (q46xRead21Ok.block (m:=10) (code:=0x7000700063a058f04e8031f031f020001210021) (by decide +kernel))
private def q46xRead23 : Source := (q46xRead21.block 10 0x7010701063b059004e903200320020101220022)
private theorem q46xRead23Ok : q46xRead23.Valid 10 Sample.dphi := (q46xRead21Ok.block (m:=10) (code:=0x7010701063b059004e903200320020101220022) (by decide +kernel))
private def q46xRead24 : Source := (((Grid.aux15104.sinc.append 256 Grid.aux15872.sinc).append 512 (Grid.aux512.sinc.append 256 Grid.aux2304.sinc)).append 1024 ((Grid.aux3328.sinc.append 256 Grid.aux4608.sinc).append 512 (Grid.aux6144.sinc.append 256 Grid.aux1792.sinc)))
private theorem q46xRead24Ok : q46xRead24.Valid 2048 Sample.sinc := (((Grid.certified15104.sinc.append Grid.certified15872.sinc).append (Grid.certified512.sinc.append Grid.certified2304.sinc)).append ((Grid.certified3328.sinc.append Grid.certified4608.sinc).append (Grid.certified6144.sinc.append Grid.certified1792.sinc)))
private def q46xRead25 : Source := (q46xRead24.block 10 0x71e071e06bb05e6049203ae03ae023d01e800e8)
private theorem q46xRead25Ok : q46xRead25.Valid 10 Sample.sinc := (q46xRead24Ok.block (m:=10) (code:=0x71e071e06bb05e6049203ae03ae023d01e800e8) (by decide +kernel))
private def q46xRead26 : Source := (((Grid.aux19712.sinc.append 256 Grid.aux21248.sinc).append 512 (Grid.aux1536.sinc.append 256 Grid.aux2816.sinc)).append 1024 ((Grid.aux4608.sinc.append 256 Grid.aux7424.sinc).append 512 (Grid.aux10496.sinc.append 256 Grid.aux3072.sinc)))
private theorem q46xRead26Ok : q46xRead26.Valid 2048 Sample.sinc := (((Grid.certified19712.sinc.append Grid.certified21248.sinc).append (Grid.certified1536.sinc.append Grid.certified2816.sinc)).append ((Grid.certified4608.sinc.append Grid.certified7424.sinc).append (Grid.certified10496.sinc.append Grid.certified3072.sinc)))
private def q46xRead27 : Source := (q46xRead26.block 10 0x7010701063b059004e903200320020101220022)
private theorem q46xRead27Ok : q46xRead27.Valid 10 Sample.sinc := (q46xRead26Ok.block (m:=10) (code:=0x7010701063b059004e903200320020101220022) (by decide +kernel))
private def q46xRead28 : Source := (((Grid.aux15104.th.append 256 Grid.aux15872.th).append 512 (Grid.aux512.th.append 256 Grid.aux2304.th)).append 1024 ((Grid.aux3328.th.append 256 Grid.aux4608.th).append 512 (Grid.aux6144.th.append 256 Grid.aux1792.th)))
private theorem q46xRead28Ok : q46xRead28.Valid 2048 Sample.th := (((Grid.certified15104.th.append Grid.certified15872.th).append (Grid.certified512.th.append Grid.certified2304.th)).append ((Grid.certified3328.th.append Grid.certified4608.th).append (Grid.certified6144.th.append Grid.certified1792.th)))
private def q46xRead29 : Source := (q46xRead28.block 10 0x71e071e06bb05e6049203ae03ae023d01e800e8)
private theorem q46xRead29Ok : q46xRead29.Valid 10 Sample.th := (q46xRead28Ok.block (m:=10) (code:=0x71e071e06bb05e6049203ae03ae023d01e800e8) (by decide +kernel))
private def q46xRead30 : Source := (((Grid.aux19712.th.append 256 Grid.aux21248.th).append 512 (Grid.aux1536.th.append 256 Grid.aux2816.th)).append 1024 ((Grid.aux4608.th.append 256 Grid.aux7424.th).append 512 (Grid.aux10496.th.append 256 Grid.aux3072.th)))
private theorem q46xRead30Ok : q46xRead30.Valid 2048 Sample.th := (((Grid.certified19712.th.append Grid.certified21248.th).append (Grid.certified1536.th.append Grid.certified2816.th)).append ((Grid.certified4608.th.append Grid.certified7424.th).append (Grid.certified10496.th.append Grid.certified3072.th)))
private def q46xRead31 : Source := (q46xRead30.block 10 0x7010701063b059004e903200320020101220022)
private theorem q46xRead31Ok : q46xRead31.Valid 10 Sample.th := (q46xRead30Ok.block (m:=10) (code:=0x7010701063b059004e903200320020101220022) (by decide +kernel))
def q46xInput : Cubes := ⟨⟨⟨packedWord(10,43,288230376151711744,0x6000000000090000000000c0000000000c0000000001800000000000000000002d00000000054000000000),true⟩,⟨packedWord(10,43,288230788468572160,0x3000000000060000000006000000000090000000000c0000000000c0000000001800000000000000000002d00000000054000000000),true⟩⟩,⟨⟨packedWord(10,0,288230530083339632,0x0),true⟩,⟨packedWord(10,0,288230596054037300,0x0),true⟩⟩,⟨⟨packedWord(10,45,288231475663339520,0x45b6db6db8622db6db6dc35055492493c9dbfadb6dc00a1e6db6dba03525924925b1a92c92492d80000000000362aab6db7db9be7a49250c),true⟩,⟨packedWord(10,46,288233871027957187,0x8b6db6db71022db6db6dc4479e6db6dcc0cb22000003d1fc2db6db778476fb6db6f311dbedb6dbcc0000000000087baedb6dde9f41049249b7),true⟩⟩,⟨⟨packedWord(10,39,288230414265479349,0x3dc80f83d28000000000a6d3d6d17964bc46327aa88014d1ef938cb2731a6e6b0dee7ee407c1e953e73a27c4bdf4a75faa),true⟩,⟨packedWord(10,39,288230926007526977,0x3ffd050cdf8469eb121900652edcf001c70a713807bbe7f9df6280921de04252e634b2613cb3f280000000000000000000),true⟩⟩⟩
def q46xContract : ContractData := ⟨⟨q46xRead2,q46xRead4⟩,⟨⟨packedWord(10,37,288230376151711744,0x97000000046800000018200000000000000000000000000000000002680000001340000000),true⟩,⟨q46xRead5,q46xRead6⟩⟩,⟨⟨packedWord(10,40,288230376151711744,0xcc60000000c710000000b1800000006e100000006e100000000000000000cdf0000000cdf0000000),true⟩,⟨q46xRead8,q46xRead9⟩⟩,⟨packedWord(10,0,288235873709850604,0x0),packedWord(10,0,288238229806195891,0x0)⟩,⟨q46xRead11,q46xRead13⟩,⟨⟨q46xRead15,⟨q46xRead17,q46xRead18⟩⟩,⟨q46xRead20,⟨q46xRead22,q46xRead23⟩⟩⟩,⟨q46xRead25,q46xRead27⟩,⟨q46xRead29,q46xRead31⟩,⟨⟨packedWord(10,40,288231475663339520,0x6c5e650240f1a70877725ae19dac68bf7230c8c8bf7230c8c000000000004280120df0617a36724),packedWord(10,44,288231475663339520,0xc0353708eb0ceeff3095411f8dc4e29689c831fc0c989c831fc0c9000000000000bc296b29910bc296b2991)⟩,⟨packedWord(10,40,288233124930781167,0x857b2e2e9c7f1da934e96505efb0f81192de641f1192de641f00000000008759200a968759200a96),packedWord(10,42,288234762269425875,0x7daedff3b01f6bb7fcec8a98ebc3d75ca2ae326405146936528c7d8c19f3661f63067cd980000000000968a312d8063570ed0de1)⟩,⟨packedWord(10,39,288230405779264388,0x1471b93488a8e37269110e05c60fe23201f4652cbb75c71082caa421fb15954843f6362b35596980000000000089602ebe),packedWord(10,40,288230415303452997,0x476c7118e3476c7118e30e11b9040b1539e499b02121e96499321edf7e23321edf7e23f6e25fd6bb00000000000074dcf065)⟩,⟨packedWord(10,0,288230376151711744,0x0),true⟩,⟨packedWord(10,41,288231647553213734,0xef1cb2298e778e5914c7cfb3370667d1c6245a9ddadec8ad7c06557fe193032abff0c9800000000003b66d8c0195ce28e733e2),true⟩⟩⟩
theorem q46xContractValid : q46xContract.Valid 10 := ⟨⟨q46xRead2Ok,q46xRead4Ok⟩,⟨q46xRead5Ok,q46xRead6Ok⟩,⟨q46xRead8Ok,q46xRead9Ok⟩,⟨q46xRead11Ok,q46xRead13Ok⟩,⟨⟨q46xRead15Ok,⟨q46xRead17Ok,q46xRead18Ok⟩⟩,⟨q46xRead20Ok,⟨q46xRead22Ok,q46xRead23Ok⟩⟩⟩,⟨q46xRead25Ok,q46xRead27Ok⟩,⟨q46xRead29Ok,q46xRead31Ok⟩⟩
theorem q46xCheck : Quick.ContractData.empty q46xContract 10 .long q46xInput = true := by decide +kernel
theorem q46xDone  : Solved pMidTen .long 1 10 q46xInput := Quick.empty q46xContractValid q46xCheck
end FreeOrder.FullInfo.Packed.GenMidTenLong
