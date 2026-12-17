import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.MidFivePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFiveSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q53xRead1 : Source := (((Grid.page4608.discount.append 512 Grid.page512.discount).append 1024 (Grid.page1024.discount.append 512 Grid.page2048.discount)).append 2048 ((Grid.page2560.discount.append 512 Grid.page3072.discount).append 1024 (Grid.page3584.discount.append 512 Grid.page0.discount)))
private theorem q53xRead1Ok : q53xRead1.Valid 4096 Sample.v := (((Grid.verified4608.1.append Grid.verified512.1).append (Grid.verified1024.1.append Grid.verified2048.1)).append ((Grid.verified2560.1.append Grid.verified3072.1).append (Grid.verified3584.1.append Grid.verified0.1)))
private def q53xRead2 : Source := (q53xRead1.block 15 0xf800d000a000a000a000a0008800700070007000700048003c003000180)
private theorem q53xRead2Ok : q53xRead2.Valid 15 Sample.v := (q53xRead1Ok.block (m:=15) (code:=0xf800d000a000a000a000a0008800700070007000700048003c003000180) (by decide +kernel))
private def q53xRead3 : Source := (((Grid.page5120.discount.append 512 Grid.page512.discount).append 1024 (Grid.page1024.discount.append 512 Grid.page1536.discount)).append 2048 ((Grid.page3072.discount.append 512 Grid.page2560.discount).append 1024 (Grid.page3584.discount.append 512 Grid.page4608.discount)))
private theorem q53xRead3Ok : q53xRead3.Valid 4096 Sample.v := (((Grid.verified5120.1.append Grid.verified512.1).append (Grid.verified1024.1.append Grid.verified1536.1)).append ((Grid.verified3072.1.append Grid.verified2560.1).append (Grid.verified3584.1.append Grid.verified4608.1)))
private def q53xRead4 : Source := (q53xRead3.block 15 0x3000e000d000d000d000d0008000a800800080008000600048003c00040)
private theorem q53xRead4Ok : q53xRead4.Valid 15 Sample.v := (q53xRead3Ok.block (m:=15) (code:=0x3000e000d000d000d000d0008000a800800080008000600048003c00040) (by decide +kernel))
private def q53xRead5 : Source := (Grid.page0.discount.pull 15 0x0)
private theorem q53xRead5Ok : q53xRead5.Valid 15 Sample.v :=
  (Grid.verified0.1.pullFull 15 0x0)
private def q53xRead6 : Source := (Grid.page0.discount.pull 15 0x40201008040201008040201008040201)
private theorem q53xRead6Ok : q53xRead6.Valid 15 Sample.v :=
  (Grid.verified0.1.pullFull 15 0x40201008040201008040201008040201)
private def q53xRead7 : Source := (((Grid.page3584.discount.append 512 Grid.page512.discount).append 1024 (Grid.page1536.discount.append 512 Grid.page2048.discount)).append 2048 ((Grid.page2560.discount.append 512 Grid.page3072.discount).append 1024 Grid.page0.discount))
private theorem q53xRead7Ok : q53xRead7.Valid 3584 Sample.v := (((Grid.verified3584.1.append Grid.verified512.1).append (Grid.verified1536.1.append Grid.verified2048.1)).append ((Grid.verified2560.1.append Grid.verified3072.1).append Grid.verified0.1))
private def q53xRead8 : Source := (q53xRead7.block 15 0xcfc0a8c083c083c083c083c070305bf05bf05bf05bf03c3031302620198)
private theorem q53xRead8Ok : q53xRead8.Valid 15 Sample.v := (q53xRead7Ok.block (m:=15) (code:=0xcfc0a8c083c083c083c083c070305bf05bf05bf05bf03c3031302620198) (by decide +kernel))
private def q53xRead9 : Source := (q53xRead7.block 15 0xcfd0a8d083d083d083d083d070405c005c005c005c003c4031402630199)
private theorem q53xRead9Ok : q53xRead9.Valid 15 Sample.v := (q53xRead7Ok.block (m:=15) (code:=0xcfd0a8d083d083d083d083d070405c005c005c005c003c4031402630199) (by decide +kernel))
private def q53xRead10 : Source := (((Grid.page4608.discount.append 512 Grid.page512.discount).append 1024 (Grid.page2048.discount.append 512 Grid.page2560.discount)).append 2048 (Grid.page3584.discount.append 512 Grid.page0.discount))
private theorem q53xRead10Ok : q53xRead10.Valid 3072 Sample.v := (((Grid.verified4608.1.append Grid.verified512.1).append (Grid.verified2048.1.append Grid.verified2560.1)).append (Grid.verified3584.1.append Grid.verified0.1))
private def q53xRead11 : Source := (q53xRead10.block 15 0xac8081e071e073a07570773059e041e04570473048f039e02de021e00ac)
private theorem q53xRead11Ok : q53xRead11.Valid 15 Sample.v := (q53xRead10Ok.block (m:=15) (code:=0xac8081e071e073a07570773059e041e04570473048f039e02de021e00ac) (by decide +kernel))
private def q53xRead12 : Source := (((Grid.page4608.discount.append 512 Grid.page512.discount).append 1024 (Grid.page1024.discount.append 512 Grid.page2560.discount)).append 2048 ((Grid.page2048.discount.append 512 Grid.page3584.discount).append 1024 Grid.page4096.discount))
private theorem q53xRead12Ok : q53xRead12.Valid 3584 Sample.v := (((Grid.verified4608.1.append Grid.verified512.1).append (Grid.verified1024.1.append Grid.verified2560.1)).append ((Grid.verified2048.1.append Grid.verified3584.1).append Grid.verified4096.1))
private def q53xRead13 : Source := (q53xRead12.block 15 0x27e0d7e0a690a7e0a940aa9077e09fe079407a907bf055e03e9032901a9)
private theorem q53xRead13Ok : q53xRead13.Valid 15 Sample.v := (q53xRead12Ok.block (m:=15) (code:=0x27e0d7e0a690a7e0a940aa9077e09fe079407a907bf055e03e9032901a9) (by decide +kernel))
private def q53xRead14 : Source := (Grid.aux0.phi.pull 15 0x2050296409acac81409acac4050a592c96)
private theorem q53xRead14Ok : q53xRead14.Valid 15 Sample.phi :=
  (Grid.certified0.phi.short 15 0x2050296409acac81409acac4050a592c96 (by decide +kernel))
private def q53xRead15 : Source := (Grid.aux0.dphi.pull 15 0x2050296409acac81409acac4050a592c96)
private theorem q53xRead15Ok : q53xRead15.Valid 15 Sample.dphi :=
  (Grid.certified0.dphi.short 15 0x2050296409acac81409acac4050a592c96 (by decide +kernel))
private def q53xRead16 : Source := (Grid.aux0.dphi.pull 15 0x2090497411b0ae82411b0ae415125d2e97)
private theorem q53xRead16Ok : q53xRead16.Valid 15 Sample.dphi :=
  (Grid.certified0.dphi.short 15 0x2090497411b0ae82411b0ae415125d2e97 (by decide +kernel))
private def q53xRead17 : Source := (Grid.aux0.phi.pull 15 0x2ddc2e162aa118e170aa1187070b85c2d3)
private theorem q53xRead17Ok : q53xRead17.Valid 15 Sample.phi :=
  (Grid.certified0.phi.short 15 0x2ddc2e162aa118e170aa1187070b85c2d3 (by decide +kernel))
private def q53xRead18 : Source := (Grid.aux0.dphi.pull 15 0x2ddc2e162aa118e170aa1187070b85c2d3)
private theorem q53xRead18Ok : q53xRead18.Valid 15 Sample.dphi :=
  (Grid.certified0.dphi.short 15 0x2ddc2e162aa118e170aa1187070b85c2d3 (by decide +kernel))
private def q53xRead19 : Source := (Grid.aux0.dphi.pull 15 0x2e1c4e2632a51ae2712a51a7171389c4d4)
private theorem q53xRead19Ok : q53xRead19.Valid 15 Sample.dphi :=
  (Grid.certified0.dphi.short 15 0x2e1c4e2632a51ae2712a51a7171389c4d4 (by decide +kernel))
private def q53xRead20 : Source := (Grid.aux0.sinc.pull 15 0x2050296409acac81409acac4050a592c96)
private theorem q53xRead20Ok : q53xRead20.Valid 15 Sample.sinc :=
  (Grid.certified0.sinc.short 15 0x2050296409acac81409acac4050a592c96 (by decide +kernel))
private def q53xRead21 : Source := (Grid.aux0.sinc.pull 15 0x2e1c4e2632a51ae2712a51a7171389c4d4)
private theorem q53xRead21Ok : q53xRead21.Valid 15 Sample.sinc :=
  (Grid.certified0.sinc.short 15 0x2e1c4e2632a51ae2712a51a7171389c4d4 (by decide +kernel))
private def q53xRead22 : Source := (Grid.aux0.th.pull 15 0x2050296409acac81409acac4050a592c96)
private theorem q53xRead22Ok : q53xRead22.Valid 15 Sample.th :=
  (Grid.certified0.th.short 15 0x2050296409acac81409acac4050a592c96 (by decide +kernel))
private def q53xRead23 : Source := (Grid.aux0.th.pull 15 0x2e1c4e2632a51ae2712a51a7171389c4d4)
private theorem q53xRead23Ok : q53xRead23.Valid 15 Sample.th :=
  (Grid.certified0.th.short 15 0x2e1c4e2632a51ae2712a51a7171389c4d4 (by decide +kernel))
private def q53xRead24 : Source := (((Grid.page4608.discount.append 512 Grid.page512.discount).append 1024 (Grid.page1024.discount.append 512 Grid.page2560.discount)).append 2048 ((Grid.page2048.discount.append 512 Grid.page3072.discount).append 1024 Grid.page4096.discount))
private theorem q53xRead24Ok : q53xRead24.Valid 3584 Sample.v := (((Grid.verified4608.1.append Grid.verified512.1).append (Grid.verified1024.1.append Grid.verified2560.1)).append ((Grid.verified2048.1.append Grid.verified3072.1).append Grid.verified4096.1))
private def q53xRead25 : Source := (q53xRead24.block 15 0x2400c800b800b800b800b80074009c006800680068005400420036001e0)
private theorem q53xRead25Ok : q53xRead25.Valid 15 Sample.v := (q53xRead24Ok.block (m:=15) (code:=0x2400c800b800b800b800b80074009c006800680068005400420036001e0) (by decide +kernel))
private def q53xRead26 : Source := (Grid.aux0.phi.pull 15 0x26d5aba50a20dead56a20de56602e974b4)
private theorem q53xRead26Ok : q53xRead26.Valid 15 Sample.phi :=
  (Grid.certified0.phi.short 15 0x26d5aba50a20dead56a20de56602e974b4 (by decide +kernel))
private def q53xRead27 : Source := (Grid.aux0.dphi.pull 15 0x26d5aba50a20dead56a20de56602e974b4)
private theorem q53xRead27Ok : q53xRead27.Valid 15 Sample.dphi :=
  (Grid.certified0.dphi.short 15 0x26d5aba50a20dead56a20de56602e974b4 (by decide +kernel))
private def q53xRead28 : Source := (Grid.aux0.dphi.pull 15 0x2715cbb51224e0ae57224e05760aed76b5)
private theorem q53xRead28Ok : q53xRead28.Valid 15 Sample.dphi :=
  (Grid.certified0.dphi.short 15 0x2715cbb51224e0ae57224e05760aed76b5 (by decide +kernel))
private def q53xRead29 : Source := (((Grid.page4608.price.append 512 Grid.page512.price).append 1024 (Grid.page1024.price.append 512 Grid.page2048.price)).append 2048 ((Grid.page2560.price.append 512 Grid.page3072.price).append 1024 (Grid.page3584.price.append 512 Grid.page0.price)))
private theorem q53xRead29Ok : q53xRead29.Valid 4096 Sample.U := (((Grid.verified4608.2.append Grid.verified512.2).append (Grid.verified1024.2.append Grid.verified2048.2)).append ((Grid.verified2560.2.append Grid.verified3072.2).append (Grid.verified3584.2.append Grid.verified0.2)))
private def q53xRead30 : Source := (q53xRead29.block 15 0xf800d000a000a000a000a0008800700070007000700048003c003000180)
private theorem q53xRead30Ok : q53xRead30.Valid 15 Sample.U := (q53xRead29Ok.block (m:=15) (code:=0xf800d000a000a000a000a0008800700070007000700048003c003000180) (by decide +kernel))
private def q53xRead31 : Source := (((Grid.page5120.price.append 512 Grid.page512.price).append 1024 (Grid.page1024.price.append 512 Grid.page1536.price)).append 2048 ((Grid.page3072.price.append 512 Grid.page2560.price).append 1024 (Grid.page3584.price.append 512 Grid.page4608.price)))
private theorem q53xRead31Ok : q53xRead31.Valid 4096 Sample.U := (((Grid.verified5120.2.append Grid.verified512.2).append (Grid.verified1024.2.append Grid.verified1536.2)).append ((Grid.verified3072.2.append Grid.verified2560.2).append (Grid.verified3584.2.append Grid.verified4608.2)))
private def q53xRead32 : Source := (q53xRead31.block 15 0x3010e010d010d010d010d0108010a810801080108010601048103c10041)
private theorem q53xRead32Ok : q53xRead32.Valid 15 Sample.U := (q53xRead31Ok.block (m:=15) (code:=0x3010e010d010d010d010d0108010a810801080108010601048103c10041) (by decide +kernel))
private def q53xRead33 : Source := (((Grid.page4608.price.append 512 Grid.page512.price).append 1024 (Grid.page1024.price.append 512 Grid.page2560.price)).append 2048 ((Grid.page2048.price.append 512 Grid.page3072.price).append 1024 Grid.page4096.price))
private theorem q53xRead33Ok : q53xRead33.Valid 3584 Sample.U := (((Grid.verified4608.2.append Grid.verified512.2).append (Grid.verified1024.2.append Grid.verified2560.2)).append ((Grid.verified2048.2.append Grid.verified3072.2).append Grid.verified4096.2))
private def q53xRead34 : Source := (q53xRead33.block 15 0x2400c800b800b800b800b80074009c006800680068005400420036001e0)
private theorem q53xRead34Ok : q53xRead34.Valid 15 Sample.U := (q53xRead33Ok.block (m:=15) (code:=0x2400c800b800b800b800b80074009c006800680068005400420036001e0) (by decide +kernel))
private def q53xRead35 : Source := (q53xRead33.block 15 0x2410c810b810b810b810b81074109c106810681068105410421036101e1)
private theorem q53xRead35Ok : q53xRead35.Valid 15 Sample.U := (q53xRead33Ok.block (m:=15) (code:=0x2410c810b810b810b810b81074109c106810681068105410421036101e1) (by decide +kernel))
private def q53xRead36 : Source := (Grid.page0.discount.pull 15 0x80c0b050200e0b058200e050501c045f)
private theorem q53xRead36Ok : q53xRead36.Valid 15 Sample.v :=
  (Grid.verified0.1.pullFull 15 0x80c0b050200e0b058200e050501c045f)
private def q53xRead37 : Source := (Grid.page0.discount.pull 15 0x4000000000000000000000000804023e)
private theorem q53xRead37Ok : q53xRead37.Valid 15 Sample.v :=
  (Grid.verified0.1.pullFull 15 0x4000000000000000000000000804023e)
private def q53xRead38 : Source := (Grid.aux0.psi.pull 15 0x26d5aba50a20dead56a20de56602e974b4)
private theorem q53xRead38Ok : q53xRead38.Valid 15 Sample.psi :=
  (Grid.certified0.psi.short 15 0x26d5aba50a20dead56a20de56602e974b4 (by decide +kernel))
private def q53xRead39 : Source := (Grid.aux0.psi.pull 15 0x2715cbb51224e0ae57224e05760aed76b5)
private theorem q53xRead39Ok : q53xRead39.Valid 15 Sample.psi :=
  (Grid.certified0.psi.short 15 0x2715cbb51224e0ae57224e05760aed76b5 (by decide +kernel))
private def q53xRead40 : Source := (Grid.aux0.psi.pull 15 0x2050296409acac81409acac4050a592c96)
private theorem q53xRead40Ok : q53xRead40.Valid 15 Sample.psi :=
  (Grid.certified0.psi.short 15 0x2050296409acac81409acac4050a592c96 (by decide +kernel))
private def q53xRead41 : Source := (Grid.aux0.psi.pull 15 0x2e1c4e2632a51ae2712a51a7171389c4d4)
private theorem q53xRead41Ok : q53xRead41.Valid 15 Sample.psi :=
  (Grid.certified0.psi.short 15 0x2e1c4e2632a51ae2712a51a7171389c4d4 (by decide +kernel))
def q53xInput : Cubes := ⟨⟨⟨packedWord(15,41,288230479230926848,0x1b000000000a80000000054000000002a000000001500000000090000000003c000000001e000000000f000000000780000000018000000000900000000030000000012000000000),true⟩,⟨packedWord(15,41,288230582310141952,0x1e000000000c000000000600000000030000000001800000000090000000003c00000000240000000012000000000900000000018000000000600000000018000000011400000000),true⟩⟩,⟨⟨packedWord(15,0,288230422331200110,0x0),true⟩,⟨packedWord(15,0,288230436624851272,0x0),true⟩⟩,⟨⟨packedWord(15,40,288230788468572160,0x600000000060000000008000000000600000000040000000002000000000600000000060000000004000000000200000000000000000009000000000800000000080000000008000000000),true⟩,⟨packedWord(15,40,288230925907525632,0x500000000080000000008000000000600000000040000000002000000000800000000080000000004000000000200000000000000000008000000000800000000080000000007000000000),true⟩⟩,⟨⟨packedWord(15,40,288230376151711744,0x8000000000),true⟩,⟨packedWord(15,40,288230410511450112,0x78000000000000000000080000000008000000000800000000080000000008000000000800000000080000000008000000000800000000380000000038000000003800000000b800000000),true⟩⟩⟩
def q53xLeaf : LeafData := ⟨⟨⟨q53xRead2,q53xRead4⟩,⟨⟨packedWord(15,0,288230376151711744,0x0),true⟩,⟨q53xRead5,q53xRead6⟩⟩,⟨⟨packedWord(15,40,288230443797446656,0xb900000000940000000094000000009400000000940000000080700000006c300000006c300000006c300000006c300000002c7000000021700000001660000000e9c0000000),true⟩,⟨q53xRead8,q53xRead9⟩⟩,⟨packedWord(15,0,288250367272216656,0x0),packedWord(15,0,288256554999992461,0x0)⟩,⟨q53xRead11,q53xRead13⟩,⟨⟨q53xRead14,⟨q53xRead15,q53xRead16⟩⟩,⟨q53xRead17,⟨q53xRead18,q53xRead19⟩⟩⟩,⟨q53xRead20,q53xRead21⟩,⟨q53xRead22,q53xRead23⟩,⟨⟨packedWord(15,42,288231578628273379,0x2a32f3b7b95021969572ec1aa1d84118068007379d81960b9e6420630e8fadfc37d366e8f313b9540e40036bc6b935b0d6a881fe70349c6c96193ce790e2d9d7def4422317e0831df19c0000000000),packedWord(15,44,288231593598656270,0x9978d20a2be0196a9b2fd4039743d370d037eab616530366a04c1dc034f1e6e6e70527c8a821e0760c58697f06ff3afe09a06d0877ddbd06a322e90241a3e84f3f9b235c451bb1c33039bbd6db00000000000)⟩,⟨packedWord(15,43,288240616866373211,0x1c5ff3d0cab2d0980e209a5af628f35dab7b192f60c572eb89d34a26e371d994741237f065448606228facd0fc8e7b57722707b047f019a26dfda6a25c5c1b87dc307047780fc8d5f7ae74c),packedWord(15,43,288244484485615575,0x2805cefcdecc197e4a8fa28401eb6c37309a72abcbfe16931ed42ab2cd56a5344559edd40432ccf828fef659d744ccc0f341ed3f727321ae54e734a215f8da07bc1f7771a217d968e338b3a)⟩,⟨packedWord(15,41,288231475663339520,0xec4ec4ec4c00000000000000000000124924924915555555555333333333200000000000000000000155555555553333333333000000000000000000000000000000000000000001111111111),packedWord(15,41,288231548964114706,0x1111111111088888888881381381381222222222222222222221dddddddddc4444444444222222222222222222221dddddddddd9999999999000000000004e04e04e0427027027021381381381)⟩,⟨packedWord(15,0,288230376151711744,0x0),true⟩,⟨packedWord(15,38,288230925901935260,0x2329c66754d40d792e13502b1b439a54a203cf1cc3a1da633c6d97bb835035e4b84d40d792e11cc3a1da633c6d97bb80000000000d40933bd13502b1b439d40ac6d0e6f43421dea),true⟩⟩⟩,⟨⟨q53xRead25,(some ⟨⟨q53xRead26,⟨q53xRead27,q53xRead28⟩⟩,⟨q53xRead15,q53xRead19⟩,⟨⟨q53xRead14,⟨q53xRead15,q53xRead16⟩⟩,⟨q53xRead17,⟨q53xRead18,q53xRead19⟩⟩⟩⟩)⟩,⟨⟨q53xRead30,q53xRead32⟩,⟨q53xRead34,q53xRead35⟩,q53xRead36,q53xRead37,⟨packedWord(15,43,288231907639224581,0x11d303d96f080b3e51b51284033d533ee08067aa67dc100cf54cfb82019ea99f70809babb88f15ed64b554e2026eaee23c404dd5dc478809babb88f39c243989f2abe8c63528db257a9a37980000000000),packedWord(15,44,288231937069875747,0x9c13ca134cf03959a17459079c1781366079c1781366079c1781366079c17813660a890f2181f0e79e6501160e79e6501160e79e6501160e79e6501162a8c8e6062335dd520bcd646de6c436d600000000000)⟩,⟨packedWord(15,39,288231198302654383,0x14a0fdbc701bbb4d554c37769aaa986eed355530ddda6aaa615c7a5d8c920d108aa7841a21154f0834422a9e106884553c0867e1ebbe0b4541fce00d2a1ae60414217e30e),packedWord(15,39,288231198302777336,0x14a0fe2f1c1bbb4dea8837769bd5106eed37aa20ddda6f54415c7a64c4b20d109563241a212ac6483442558c906884ab190867e216620b454235d80d2a1b285c142196257)⟩,⟨packedWord(15,39,288231205370279504,0x1b9285a455279cb8474c4f39708e989e72e11d313ce5c23a61a160a18122844c52bea6858286048d0b050c091a160a18120bd721cc540a3ab6787009606927c440380508e),packedWord(15,39,288231205370404580,0x1b928643cf279cb924584f397248b09e72e491613ce5c922c1a160aa5042844c6025868582a9410d0b0552821a160aa5040bd722092a0a3ab6ac90096069575c40381e56a)⟩⟩,⟨⟨packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0)⟩,⟨packedWord(15,35,288231418342828119,0x994d0f9c40000000000000000032eec88eccd137ecee6b514dc3000000000000000000cd137ecee6b514dc367e9058bf000000000000000000000000000cb10a435),packedWord(15,35,288231434010163003,0x78586333cf0b0c66789fa5d5f83c2c3199ec999fd986376309469e1618ccf3c2c3199ec999fd98637630946dba89260200000000027e9757e04fd2eafc09fa5d5f8),packedWord(15,35,288231426321756331,0x891c52f408883397385abe993b390bcf25ace92280ee584840171110672e72220ce5cece92280ee5848401762b4a010200000000016afa64ec2d5f4c9d8b5c0a66d),packedWord(15,35,288231426321756332,0x891c52f408883397385abe993b390bcf25ace92280ee584840171110672e72220ce5cece92280ee5848401762b4a010200000000016afa64ec2d5f4c9d8b5c0a66d)⟩,⟨packedWord(15,38,288230546274108498,0x934427c0a9b2866bcb96ca19af2e5b2866bcb96ca19af2e56a2b77feb494dbf21052536fc841494dbf21052536fc8411ac3e3a24c4f0a396e00cf73183374b070d9bc),packedWord(15,38,288230560195815317,0xaff5b2314e1933d9ea0864cf67a821933d9ea0864cf67a817ea9a66a44d93ac9edd7ea9a66a45faa699a917ea9a66a41c73230eb83732c893706cb5cdb2343b6d3088),packedWord(15,38,288230553124355308,0xa15ca59d51e4ad9b853792b66e14de4ad9b853792b66e14d746857cb74b6fa3383150a690cd85429a4336150a690cd81b9a74b64c436cdee2f09f4efb9cb47b68235a),packedWord(15,38,288230553124355309,0xa15ca59d51e4ad9b853792b66e14de4ad9b853792b66e14d746857cb74b6fa3383150a690cd85429a4336150a690cd81b9a74b64c436cdee2f09f4efb9cb47b68235a)⟩,⟨packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0)⟩,⟨packedWord(15,38,288230977296666420,0x72de3c59daffb14ef8e1e79fa367a4acc5b47f110ea5b7ae6bbde3a99c970487515c75ac94ea763d6f21ac33d1e4f4fb460e883a17ab53c6982f77c82270000000003c7c3f9baf),packedWord(15,39,288231025911398746,0x1a45b647e5b4b4e334927620f32065d31e2a844d98457bdddf6629dfd325bf4076894204748d6cb97536a221be70c7479c23158b49708cdec6ce80b8d32ee24000000000360a73e267),packedWord(15,38,288231001154542156,0x6f939a227c669fbba364eb257d6db0bf52e74f40eecf166f271ee9aee11b5d0b686fd0a257e6b2d6ec954d299a2c55ff1fb83bdb15111d21902ef10a9cb00000000039624fb7bf),packedWord(15,38,288231001154542157,0x6f939a227c669fbba364eb257d6db0bf52e74f40eecf166f271ee9aee11b5d0b686fd0a257e6b2d6ec954d299a2c55ff1fb83bdb15111d21902ef10a9cb00000000039624fb7bf)⟩⟩,⟨packedWord(15,39,288231198302654383,0x14a0fdbc701bbb4d554c37769aaa986eed355530ddda6aaa615c7a5d8c920d108aa7841a21154f0834422a9e106884553c0867e1ebbe0b4541fce00d2a1ae60414217e30e),packedWord(15,39,288231205370404580,0x1b928643cf279cb924584f397248b09e72e491613ce5c922c1a160aa5042844c6025868582a9410d0b0552821a160aa5040bd722092a0a3ab6ac90096069575c40381e56a),packedWord(15,39,288231201312809031,0x180a9ad60f2188347f59431068feb28620d1fd650c41a3fac97fc056f4824a31931b65450ef0ff4a8a1de1fe95143bc3fd0a2d337f660b22631d600c06b340542be83bf68),packedWord(15,39,288231201312809032,0x180a9ad60f2188347f59431068feb28620d1fd650c41a3fac97fc056f4824a31931b65450ef0ff4a8a1de1fe95143bc3fd0a2d337f660b22631d600c06b340542be83bf68)⟩,⟨packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0)⟩,⟨⟨packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0)⟩,⟨packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0)⟩,packedWord(15,0,288230376151711744,0x0),packedWord(15,0,288230376151711744,0x0)⟩⟩,(some ⟨⟨⟨q53xRead38,q53xRead39⟩,⟨q53xRead15,q53xRead19⟩,⟨⟨q53xRead14,⟨q53xRead15,q53xRead16⟩⟩,⟨q53xRead17,⟨q53xRead18,q53xRead19⟩⟩⟩,⟨q53xRead40,q53xRead41⟩,⟨packedWord(15,34,288231445703916763,0x14c4e5ae000000000000000000375a225a5bb5533a8a67180c9400000000000000001bb5533a8a67180c9778baf8a9000000000000000000000000006ea3c080),packedWord(15,34,288231454158773541,0xfefffbc43fbffef1054ecbb103fbffef11a9604d6795036bafcfefffbc43fbffef11a9604d6795036bafeff08228c00000000054ecbb10153b2ec4054ecbb10)⟩⟩,⟨packedWord(15,38,288231195105387732,0x994e949b7d918d67e326553f38e519913e611167366aeae54716bd6bb3cf53749b4e7228bff53a8eedd5a8ed57155e10e90c091842b5310fb306a8566a83f83b7446d),packedWord(15,39,288231204876379226,0x1be1b06e2ea7f9a0fa1e5056ac6ffea17478cfe94477c6bfc199839f22a276c8a63d86b529f3d74d7f9a82f69b29d848090b19c65e2608bb7bec7406feb43564286bdc1f0),packedWord(15,39,288231199961911721,0x1752910aba203706cec640dcde41608297b8f59106ec1fcdf16f61ebaf522db2ed8985191943df8a496079b994c139b01009291ef27209cafedc500a2fa836040fffd9604),packedWord(15,39,288231199961911722,0x1752910aba203706cec640dcde41608297b8f59106ec1fcdf16f61ebaf522db2ed8985191943df8a496079b994c139b01009291ef27209cafedc500a2fa836040fffd9604)⟩⟩)⟩
theorem q53xLeafValid : q53xLeaf.Valid 15 := ⟨⟨⟨q53xRead2Ok,q53xRead4Ok⟩,⟨q53xRead5Ok,q53xRead6Ok⟩,⟨q53xRead8Ok,q53xRead9Ok⟩,⟨q53xRead11Ok,q53xRead13Ok⟩,⟨⟨q53xRead14Ok,⟨q53xRead15Ok,q53xRead16Ok⟩⟩,⟨q53xRead17Ok,⟨q53xRead18Ok,q53xRead19Ok⟩⟩⟩,⟨q53xRead20Ok,q53xRead21Ok⟩,⟨q53xRead22Ok,q53xRead23Ok⟩⟩,⟨⟨q53xRead25Ok,(by intro t ht; cases ht; exact ⟨⟨q53xRead26Ok,⟨q53xRead27Ok,q53xRead28Ok⟩⟩,⟨q53xRead15Ok,q53xRead19Ok⟩,⟨⟨q53xRead14Ok,⟨q53xRead15Ok,q53xRead16Ok⟩⟩,⟨q53xRead17Ok,⟨q53xRead18Ok,q53xRead19Ok⟩⟩⟩⟩)⟩,⟨⟨q53xRead30Ok,q53xRead32Ok⟩,⟨q53xRead34Ok,q53xRead35Ok⟩,q53xRead36Ok,q53xRead37Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q53xRead38Ok,q53xRead39Ok⟩,⟨q53xRead15Ok,q53xRead19Ok⟩,⟨⟨q53xRead14Ok,⟨q53xRead15Ok,q53xRead16Ok⟩⟩,⟨q53xRead17Ok,⟨q53xRead18Ok,q53xRead19Ok⟩⟩⟩,⟨q53xRead40Ok,q53xRead41Ok⟩⟩)⟩
theorem q53xCheck : Mixed.Tiny.direct q53xLeaf 15 pMidFive .small q53xInput = true := by decide +kernel
theorem q53xDone  : Solved pMidFive .small 1 15 q53xInput := Mixed.Tiny.direct_sound q53xLeafValid q53xCheck
end FreeOrder.FullInfo.Packed.GenFiveSmall
