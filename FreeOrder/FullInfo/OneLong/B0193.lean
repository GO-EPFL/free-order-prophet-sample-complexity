import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOneLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q193xRead1 : Source := (((Grid.page16896.discount.pull 2 0x0).append 2 (Grid.page18432.discount.pull 2 0x0)).append 4 (Grid.page15872.discount.slice 256 1))
private theorem q193xRead1Ok : q193xRead1.Valid 5 Sample.v :=
  (((Grid.verified16896.1.pullFull 2 0x0).append (Grid.verified18432.1.pullFull 2 0x0)).append (Grid.verified15872.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q193xRead2 : Source := (((Grid.page17408.discount.pull 2 0x20100).append 2 (Grid.page19968.discount.pull 2 0x0)).append 4 (Grid.page16896.discount.slice 0 1))
private theorem q193xRead2Ok : q193xRead2.Valid 5 Sample.v :=
  (((Grid.verified17408.1.pullFull 2 0x20100).append (Grid.verified19968.1.pullFull 2 0x0)).append (Grid.verified16896.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q193xRead3 : Source := (Grid.page0.discount.pull 5 0xb06030160b)
private theorem q193xRead3Ok : q193xRead3.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0xb06030160b)
private def q193xRead4 : Source := (Grid.page0.discount.pull 5 0xc06834180c)
private theorem q193xRead4Ok : q193xRead4.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0xc06834180c)
private def q193xRead5 : Source := (Grid.page8704.discount.append 512 Grid.page9216.discount)
private theorem q193xRead5Ok : q193xRead5.Valid 1024 Sample.v := (Grid.verified8704.1.append Grid.verified9216.1)
private def q193xRead6 : Source := (q193xRead5.block 5 0x1220393014d03740135)
private theorem q193xRead6Ok : q193xRead6.Valid 5 Sample.v := (q193xRead5Ok.block (m:=5) (code:=0x1220393014d03740135) (by decide +kernel))
private def q193xRead7 : Source := (q193xRead5.block 5 0x1230394014e03750136)
private theorem q193xRead7Ok : q193xRead7.Valid 5 Sample.v := (q193xRead5Ok.block (m:=5) (code:=0x1230394014e03750136) (by decide +kernel))
private def q193xRead8 : Source := (((Grid.page16384.discount.pull 2 0x27386).append 2 (Grid.page17920.discount.pull 2 0x2df86)).append 4 (Grid.page15872.discount.slice 62 1))
private theorem q193xRead8Ok : q193xRead8.Valid 5 Sample.v :=
  (((Grid.verified16384.1.pullFull 2 0x27386).append (Grid.verified17920.1.pullFull 2 0x2df86)).append (Grid.verified15872.1.slice (i:=62) (m:=1) (by decide +kernel)))
private def q193xRead9 : Source := (((Grid.page17408.discount.pull 2 0x13ed5).append 2 (Grid.page19456.discount.pull 2 0x387d5)).append 4 (Grid.page16384.discount.slice 451 1))
private theorem q193xRead9Ok : q193xRead9.Valid 5 Sample.v :=
  (((Grid.verified17408.1.pullFull 2 0x13ed5).append (Grid.verified19456.1.pullFull 2 0x387d5)).append (Grid.verified16384.1.slice (i:=451) (m:=1) (by decide +kernel)))
private def q193xRead10 : Source := (Grid.aux0.phi.pull 5 0x3c1e0a8c02a)
private theorem q193xRead10Ok : q193xRead10.Valid 5 Sample.phi :=
  (Grid.certified0.phi.short 5 0x3c1e0a8c02a (by decide +kernel))
private def q193xRead11 : Source := (Grid.aux0.dphi.pull 5 0x3c1e0a8c02a)
private theorem q193xRead11Ok : q193xRead11.Valid 5 Sample.dphi :=
  (Grid.certified0.dphi.short 5 0x3c1e0a8c02a (by decide +kernel))
private def q193xRead12 : Source := (Grid.aux0.dphi.pull 5 0x3d1e8acc22b)
private theorem q193xRead12Ok : q193xRead12.Valid 5 Sample.dphi :=
  (Grid.certified0.dphi.short 5 0x3d1e8acc22b (by decide +kernel))
private def q193xRead13 : Source := (Grid.aux0.phi.pull 5 0xc1481e58c79)
private theorem q193xRead13Ok : q193xRead13.Valid 5 Sample.phi :=
  (Grid.certified0.phi.short 5 0xc1481e58c79 (by decide +kernel))
private def q193xRead14 : Source := (Grid.aux0.dphi.pull 5 0xc1481e58c79)
private theorem q193xRead14Ok : q193xRead14.Valid 5 Sample.dphi :=
  (Grid.certified0.dphi.short 5 0xc1481e58c79 (by decide +kernel))
private def q193xRead15 : Source := (Grid.aux0.dphi.pull 5 0xc2489e98e7a)
private theorem q193xRead15Ok : q193xRead15.Valid 5 Sample.dphi :=
  (Grid.certified0.dphi.short 5 0xc2489e98e7a (by decide +kernel))
private def q193xRead16 : Source := (Grid.aux0.sinc.pull 5 0x3c1e0a8c02a)
private theorem q193xRead16Ok : q193xRead16.Valid 5 Sample.sinc :=
  (Grid.certified0.sinc.short 5 0x3c1e0a8c02a (by decide +kernel))
private def q193xRead17 : Source := (Grid.aux0.sinc.pull 5 0xc2489e98e7a)
private theorem q193xRead17Ok : q193xRead17.Valid 5 Sample.sinc :=
  (Grid.certified0.sinc.short 5 0xc2489e98e7a (by decide +kernel))
private def q193xRead18 : Source := (Grid.aux0.th.pull 5 0x3c1e0a8c02a)
private theorem q193xRead18Ok : q193xRead18.Valid 5 Sample.th :=
  (Grid.certified0.th.short 5 0x3c1e0a8c02a (by decide +kernel))
private def q193xRead19 : Source := (Grid.aux0.th.pull 5 0xc2489e98e7a)
private theorem q193xRead19Ok : q193xRead19.Valid 5 Sample.th :=
  (Grid.certified0.th.short 5 0xc2489e98e7a (by decide +kernel))
private def q193xRead20 : Source := (((Grid.page16896.discount.pull 2 0x30180).append 2 (Grid.page18944.discount.pull 2 0x20100)).append 4 (Grid.page16384.discount.slice 128 1))
private theorem q193xRead20Ok : q193xRead20.Valid 5 Sample.v :=
  (((Grid.verified16896.1.pullFull 2 0x30180).append (Grid.verified18944.1.pullFull 2 0x20100)).append (Grid.verified16384.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q193xRead21 : Source := (((Grid.page16896.price.pull 2 0x0).append 2 (Grid.page18432.price.pull 2 0x0)).append 4 (Grid.page15872.price.slice 256 1))
private theorem q193xRead21Ok : q193xRead21.Valid 5 Sample.U :=
  (((Grid.verified16896.2.pullFull 2 0x0).append (Grid.verified18432.2.pullFull 2 0x0)).append (Grid.verified15872.2.slice (i:=256) (m:=1) (by decide +kernel)))
private def q193xRead22 : Source := (((Grid.page17408.price.pull 2 0x20301).append 2 (Grid.page19968.price.pull 2 0x201)).append 4 (Grid.page16896.price.slice 1 1))
private theorem q193xRead22Ok : q193xRead22.Valid 5 Sample.U :=
  (((Grid.verified17408.2.pullFull 2 0x20301).append (Grid.verified19968.2.pullFull 2 0x201)).append (Grid.verified16896.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q193xRead23 : Source := (((Grid.page16896.price.pull 2 0x30180).append 2 (Grid.page18944.price.pull 2 0x20100)).append 4 (Grid.page16384.price.slice 128 1))
private theorem q193xRead23Ok : q193xRead23.Valid 5 Sample.U :=
  (((Grid.verified16896.2.pullFull 2 0x30180).append (Grid.verified18944.2.pullFull 2 0x20100)).append (Grid.verified16384.2.slice (i:=128) (m:=1) (by decide +kernel)))
private def q193xRead24 : Source := (((Grid.page16896.price.pull 2 0x30381).append 2 (Grid.page18944.price.pull 2 0x20301)).append 4 (Grid.page16384.price.slice 129 1))
private theorem q193xRead24Ok : q193xRead24.Valid 5 Sample.U :=
  (((Grid.verified16896.2.pullFull 2 0x30381).append (Grid.verified18944.2.pullFull 2 0x20301)).append (Grid.verified16384.2.slice (i:=129) (m:=1) (by decide +kernel)))
private def q193xRead25 : Source := (Grid.page0.discount.pull 5 0x6c2c9d8a66f)
private theorem q193xRead25Ok : q193xRead25.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x6c2c9d8a66f)
private def q193xRead26 : Source := (Grid.page0.discount.pull 5 0x180c8643018)
private theorem q193xRead26Ok : q193xRead26.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x180c8643018)
private def q193xRead27 : Source := (Grid.page0.discount.pull 5 0x3c1e0a8c02a)
private theorem q193xRead27Ok : q193xRead27.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x3c1e0a8c02a)
private def q193xRead28 : Source := (Grid.page0.discount.pull 5 0xc1481e58c79)
private theorem q193xRead28Ok : q193xRead28.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0xc1481e58c79)
private def q193xRead29 : Source := (Grid.page0.discount.pull 5 0x713b9952c61)
private theorem q193xRead29Ok : q193xRead29.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x713b9952c61)
private def q193xRead30 : Source := (Grid.page0.discount.pull 5 0x136783e642f1)
private theorem q193xRead30Ok : q193xRead30.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x136783e642f1)
def q193xInput : Cubes := ⟨⟨⟨packedWord(5,40,288234705478746112,0x9000000000900000000030000000003000000000),true⟩,⟨packedWord(5,40,288234911637176320,0xc000000000c00000000030000000003000000000),true⟩⟩,⟨⟨packedWord(5,0,288230382748781510,0x0),true⟩,⟨packedWord(5,32,288230386047316394,0xc49ba5e400000000c49ba5e400000000c49ba5e4),true⟩⟩,⟨⟨packedWord(5,42,288232280902598656,0xbb7c0000002edf000000000000000008c9d00000000000000000),true⟩,⟨packedWord(5,42,288233086141857792,0x176f80000005dbe00000000000000000bb7c00000000000000000),true⟩⟩,⟨⟨packedWord(5,36,288231406943862784,0x800000000800000000000000000000000000),true⟩,⟨packedWord(5,0,288231475663339520,0x0),true⟩⟩⟩
def q193xLeaf : LeafData := ⟨⟨⟨q193xRead1,q193xRead2⟩,⟨⟨packedWord(5,29,288230379104501760,0x80000004000000000000000000000),true⟩,⟨q193xRead3,q193xRead4⟩⟩,⟨⟨packedWord(5,38,288232790460203008,0x9c400000002b00000009480000000130000000),true⟩,⟨q193xRead6,q193xRead7⟩⟩,⟨packedWord(5,45,288322002120688299,0xde38e38ec8080000000000378e38e3b20200000000000),packedWord(5,0,288413628089692633,0x0)⟩,⟨q193xRead8,q193xRead9⟩,⟨⟨q193xRead10,⟨q193xRead11,q193xRead12⟩⟩,⟨q193xRead13,⟨q193xRead14,q193xRead15⟩⟩⟩,⟨q193xRead16,q193xRead17⟩,⟨q193xRead18,q193xRead19⟩,⟨⟨packedWord(5,28,288231475728785459,0xdbd5b59008d0c2000000086ff10c81dbd37),packedWord(5,29,288231475807317599,0x12ce37d000ccaca000000014952af0996a705)⟩,⟨packedWord(5,44,288275334408776796,0xe1d6e5a78c205ddb1c78d9dd14e5c1fee0276313e7b1),packedWord(5,40,288320649531274641,0xb609058d30b6c2118f1038588c0ee33c23665bfe)⟩,⟨packedWord(5,38,288230579985228110,0x11b0c3d17846c30f45e386830c0d7000000000386830c0d7),packedWord(5,39,288230655965295303,0x26b76cef5f4d6ed9debf4a8110d6b000000000052a04435ac)⟩,⟨packedWord(5,28,288231472431612333,0x95f8c2f00cc0bc000000052132534c7838b),true⟩,⟨packedWord(5,40,288231596733456394,0x4aa3af7f334aa3af7f3300000000008839a2e52b0000000000),true⟩⟩⟩,⟨⟨q193xRead20,none⟩,⟨⟨q193xRead21,q193xRead22⟩,⟨q193xRead23,q193xRead24⟩,q193xRead25,q193xRead26,⟨packedWord(5,34,288231484122802972,0x23c7877df000000000000000006078c57b581e315ed),packedWord(5,34,288231488015026012,0x236f0327c00000000000000000551e7859d5479e167)⟩,⟨packedWord(5,38,288232887857009689,0xcc54ec9b2b3153b26ca4a06779e812819de7a0),packedWord(5,38,288232887858157233,0xcc54f9606f3153e581b4a067c1f4d2819f07d3)⟩,⟨packedWord(5,38,288232967341071061,0xed3ee8caa3b4fba32a84420e7e52510839f949),packedWord(5,38,288232967342292384,0xed3ef82b37b4fbe0acd4420ec29d11083b0a74)⟩⟩,⟨⟨packedWord(5,38,288230579985228110,0x11b0c3d17846c30f45e386830c0d7000000000386830c0d7),packedWord(5,39,288230655965295303,0x26b76cef5f4d6ed9debf4a8110d6b000000000052a04435ac),packedWord(5,39,288230612007097510,0x19289cc80332513990070c4cf14a0c00000000043133c5283),packedWord(5,39,288230612007097511,0x19289cc80332513990070c4cf14a0c00000000043133c5283)⟩,⟨packedWord(5,35,288231424756227167,0x5336c0716379220e91fe9679880000000047fa59e62),packedWord(5,34,288231450337623341,0x22a7c5f588a9f17d6343588cf300000000343588cf3),packedWord(5,34,288231438519219699,0x17cfcd38da9d5193e7e722e630000000003e722e630),packedWord(5,34,288231438519219700,0x17cfcd38da9d5193e7e722e630000000003e722e630)⟩,⟨packedWord(5,36,288231360511562638,0xad04fb28ead04fb28e42dbaa48b42dbaa48b),packedWord(5,36,288231378458645497,0xb6b1eb4f0b6b1eb4f0394dd2c81394dd2c81),packedWord(5,36,288231369824509847,0xb3cb9659eb3cb9659e3df0e18aa3df0e18aa),packedWord(5,36,288231369824509848,0xb3cb9659eb3cb9659e3df0e18aa3df0e18aa)⟩,⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,⟨packedWord(5,36,288231387486512083,0x2503113929d29dac13db528358e000000000ab8eb49a2),packedWord(5,36,288231420664944487,0x2ff54a2ce813a873ce976a5df250000000006ff5835b9),packedWord(5,36,288231405071315690,0x2afe0e8c991d27a619b95053a0e0000000008c437add4),packedWord(5,36,288231405071315691,0x2afe0e8c991d27a619b95053a0e0000000008c437add4)⟩⟩,⟨packedWord(5,38,288232887857009689,0xcc54ec9b2b3153b26ca4a06779e812819de7a0),packedWord(5,38,288232967342292384,0xed3ef82b37b4fbe0acd4420ec29d11083b0a74),packedWord(5,38,288232928381136017,0xdee65e84477b997a1114717cebc2d1c5f3af0b),packedWord(5,38,288232928381136018,0xdee65e84477b997a1114717cebc2d1c5f3af0b)⟩,⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,⟨⟨packedWord(5,45,288322002120688299,0xde38e38ec8080000000000378e38e3b20200000000000),packedWord(5,0,288413628089692633,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q193xLeafValid : q193xLeaf.Valid 5 := ⟨⟨⟨q193xRead1Ok,q193xRead2Ok⟩,⟨q193xRead3Ok,q193xRead4Ok⟩,⟨q193xRead6Ok,q193xRead7Ok⟩,⟨q193xRead8Ok,q193xRead9Ok⟩,⟨⟨q193xRead10Ok,⟨q193xRead11Ok,q193xRead12Ok⟩⟩,⟨q193xRead13Ok,⟨q193xRead14Ok,q193xRead15Ok⟩⟩⟩,⟨q193xRead16Ok,q193xRead17Ok⟩,⟨q193xRead18Ok,q193xRead19Ok⟩⟩,⟨⟨q193xRead20Ok,(by intro t ht; cases ht)⟩,⟨⟨q193xRead21Ok,q193xRead22Ok⟩,⟨q193xRead23Ok,q193xRead24Ok⟩,q193xRead25Ok,q193xRead26Ok⟩⟩,(by intro t ht; cases ht)⟩
def q193xPay : BasicRead := ⟨⟨q193xRead27,q193xRead28⟩,⟨q193xRead29,q193xRead30⟩,(.right ⟨packedWord(5,43,288241379895131906,0xaa0e120d207541c241a40cd1a556d7c61a34aadaf8c),packedWord(5,44,288244153240760142,0xb4885ecb2c5b4885ecb2c5207f8eeb434207f8eeb434)⟩ ⟨⟨packedWord(5,38,288232887857009689,0xcc54ec9b2b3153b26ca4a06779e812819de7a0),packedWord(5,38,288232967342292384,0xed3ef82b37b4fbe0acd4420ec29d11083b0a74)⟩,⟨packedWord(5,36,288230432220276575,0x4e6a714680c26d1fbb848d36197000000000de21b3076),packedWord(5,38,288230492274284908,0xe97b851874f8c0a094a2ec3640d30000000001b0bb45204)⟩⟩),⟨packedWord(5,44,288253578513835988,0x9be2091a6a7ad539177d6d35e2243fa900000000000d35e2243fa9),packedWord(5,44,288253578513835989,0x9be2091a6a7ad539177d6d35e2243fa900000000000d35e2243fa9)⟩,⟨packedWord(5,46,288286770336740525,0x9ae85be8d9ce6ba16fa36732a4f74949e20a93dd252788),packedWord(5,46,288286770336740526,0x9ae85be8d9ce6ba16fa36732a4f74949e20a93dd252788)⟩⟩
theorem q193xPayValid : q193xPay.Valid 5 := ⟨⟨q193xRead27Ok,q193xRead28Ok⟩,⟨q193xRead29Ok,q193xRead30Ok⟩⟩
theorem q193xCheck : Mixed.Crossing.basic q193xLeaf 5 pMiddleOne .long q193xInput q193xPay = true := by decide +kernel
theorem q193xDone  : Solved pMiddleOne .long 1 5 q193xInput := Mixed.Crossing.basic_sound q193xLeafValid q193xPayValid q193xCheck
end FreeOrder.FullInfo.Packed.GenOneLong
