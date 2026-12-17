import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MidSevenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSevenSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q86xRead1 : Source := (Grid.page0.discount.pull 8 0xc06024180604812090)
private theorem q86xRead1Ok : q86xRead1.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0xc06024180604812090)
private def q86xRead2 : Source := (Grid.page0.discount.pull 8 0xf078301e07860180c0)
private theorem q86xRead2Ok : q86xRead2.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0xf078301e07860180c0)
private def q86xRead3 : Source := (Grid.page0.discount.pull 8 0x0)
private theorem q86xRead3Ok : q86xRead3.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x0)
private def q86xRead4 : Source := (Grid.page0.discount.pull 8 0x8040201008040201)
private theorem q86xRead4Ok : q86xRead4.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x8040201008040201)
private def q86xRead5 : Source := (Grid.page0.discount.pull 8 0x5c2e0c0b8049800000)
private theorem q86xRead5Ok : q86xRead5.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x5c2e0c0b8049800000)
private def q86xRead6 : Source := (Grid.page0.discount.pull 8 0x5cae4c2b9051840201)
private theorem q86xRead6Ok : q86xRead6.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x5cae4c2b9051840201)
private def q86xRead7 : Source := (Grid.page0.discount.pull 8 0x8448d51281eb20703e)
private theorem q86xRead7Ok : q86xRead7.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x8448d51281eb20703e)
private def q86xRead8 : Source := (Grid.page0.discount.pull 8 0xc3e664f9d474f4fa82)
private theorem q86xRead8Ok : q86xRead8.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0xc3e664f9d474f4fa82)
private def q86xRead9 : Source := (Grid.aux0.phi.pull 8 0x2c118b04230908843d)
private theorem q86xRead9Ok : q86xRead9.Valid 8 Sample.phi :=
  (Grid.certified0.phi.short 8 0x2c118b04230908843d (by decide +kernel))
private def q86xRead10 : Source := (Grid.aux0.dphi.pull 8 0x2c118b04230908843d)
private theorem q86xRead10Ok : q86xRead10.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x2c118b04230908843d (by decide +kernel))
private def q86xRead11 : Source := (Grid.aux0.dphi.pull 8 0x2c91cb2433110c863e)
private theorem q86xRead11Ok : q86xRead11.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x2c91cb2433110c863e (by decide +kernel))
private def q86xRead12 : Source := (Grid.aux0.phi.pull 8 0x3b970ee574115cae51)
private theorem q86xRead12Ok : q86xRead12.Valid 8 Sample.phi :=
  (Grid.certified0.phi.short 8 0x3b970ee574115cae51 (by decide +kernel))
private def q86xRead13 : Source := (Grid.aux0.dphi.pull 8 0x3b970ee574115cae51)
private theorem q86xRead13Ok : q86xRead13.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x3b970ee574115cae51 (by decide +kernel))
private def q86xRead14 : Source := (Grid.aux0.dphi.pull 8 0x3c174f05841960b052)
private theorem q86xRead14Ok : q86xRead14.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x3c174f05841960b052 (by decide +kernel))
private def q86xRead15 : Source := (Grid.aux0.sinc.pull 8 0x2c118b04230908843d)
private theorem q86xRead15Ok : q86xRead15.Valid 8 Sample.sinc :=
  (Grid.certified0.sinc.short 8 0x2c118b04230908843d (by decide +kernel))
private def q86xRead16 : Source := (Grid.aux0.sinc.pull 8 0x3c174f05841960b052)
private theorem q86xRead16Ok : q86xRead16.Valid 8 Sample.sinc :=
  (Grid.certified0.sinc.short 8 0x3c174f05841960b052 (by decide +kernel))
private def q86xRead17 : Source := (Grid.aux0.th.pull 8 0x2c118b04230908843d)
private theorem q86xRead17Ok : q86xRead17.Valid 8 Sample.th :=
  (Grid.certified0.th.short 8 0x2c118b04230908843d (by decide +kernel))
private def q86xRead18 : Source := (Grid.aux0.th.pull 8 0x3c174f05841960b052)
private theorem q86xRead18Ok : q86xRead18.Valid 8 Sample.th :=
  (Grid.certified0.th.short 8 0x3c174f05841960b052 (by decide +kernel))
private def q86xRead19 : Source := (Grid.page0.discount.pull 8 0xd86c2a1b06c54150a8)
private theorem q86xRead19Ok : q86xRead19.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0xd86c2a1b06c54150a8)
private def q86xRead20 : Source := (Grid.aux0.phi.pull 8 0x33944ce4c389309847)
private theorem q86xRead20Ok : q86xRead20.Valid 8 Sample.phi :=
  (Grid.certified0.phi.short 8 0x33944ce4c389309847 (by decide +kernel))
private def q86xRead21 : Source := (Grid.aux0.dphi.pull 8 0x33944ce4c389309847)
private theorem q86xRead21Ok : q86xRead21.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x33944ce4c389309847 (by decide +kernel))
private def q86xRead22 : Source := (Grid.aux0.dphi.pull 8 0x34148d04d391349a48)
private theorem q86xRead22Ok : q86xRead22.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x34148d04d391349a48 (by decide +kernel))
private def q86xRead23 : Source := (Grid.page0.price.pull 8 0xc06024180604812090)
private theorem q86xRead23Ok : q86xRead23.Valid 8 Sample.U :=
  (Grid.verified0.2.pullFull 8 0xc06024180604812090)
private def q86xRead24 : Source := (Grid.page0.price.pull 8 0xf0f8703e178e0582c1)
private theorem q86xRead24Ok : q86xRead24.Valid 8 Sample.U :=
  (Grid.verified0.2.pullFull 8 0xf0f8703e178e0582c1)
private def q86xRead25 : Source := (Grid.page0.price.pull 8 0xd86c2a1b06c54150a8)
private theorem q86xRead25Ok : q86xRead25.Valid 8 Sample.U :=
  (Grid.verified0.2.pullFull 8 0xd86c2a1b06c54150a8)
private def q86xRead26 : Source := (Grid.page0.price.pull 8 0xd8ec6a3b16cd4552a9)
private theorem q86xRead26Ok : q86xRead26.Valid 8 Sample.U :=
  (Grid.verified0.2.pullFull 8 0xd8ec6a3b16cd4552a9)
private def q86xRead27 : Source := (Grid.page0.discount.pull 8 0x481c0e06020140402)
private theorem q86xRead27Ok : q86xRead27.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x481c0e06020140402)
private def q86xRead28 : Source := (Grid.page0.discount.pull 8 0x200c08030100c0201)
private theorem q86xRead28Ok : q86xRead28.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x200c08030100c0201)
private def q86xRead29 : Source := (Grid.aux0.psi.pull 8 0x33944ce4c389309847)
private theorem q86xRead29Ok : q86xRead29.Valid 8 Sample.psi :=
  (Grid.certified0.psi.short 8 0x33944ce4c389309847 (by decide +kernel))
private def q86xRead30 : Source := (Grid.aux0.psi.pull 8 0x34148d04d391349a48)
private theorem q86xRead30Ok : q86xRead30.Valid 8 Sample.psi :=
  (Grid.certified0.psi.short 8 0x34148d04d391349a48 (by decide +kernel))
private def q86xRead31 : Source := (Grid.aux0.psi.pull 8 0x2c118b04230908843d)
private theorem q86xRead31Ok : q86xRead31.Valid 8 Sample.psi :=
  (Grid.certified0.psi.short 8 0x2c118b04230908843d (by decide +kernel))
private def q86xRead32 : Source := (Grid.aux0.psi.pull 8 0x3c174f05841960b052)
private theorem q86xRead32Ok : q86xRead32.Valid 8 Sample.psi :=
  (Grid.certified0.psi.short 8 0x3c174f05841960b052 (by decide +kernel))
private def q86xRead33 : Source := (Grid.page0.discount.pull 8 0x2c118b04230908843d)
private theorem q86xRead33Ok : q86xRead33.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x2c118b04230908843d)
private def q86xRead34 : Source := (Grid.page0.discount.pull 8 0x3b970ee574115cae51)
private theorem q86xRead34Ok : q86xRead34.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x3b970ee574115cae51)
private def q86xRead35 : Source := (Grid.page0.discount.pull 8 0x36154d850399409a48)
private theorem q86xRead35Ok : q86xRead35.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x36154d850399409a48)
private def q86xRead36 : Source := (Grid.page0.discount.pull 8 0x2d120b44430910843e)
private theorem q86xRead36Ok : q86xRead36.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x2d120b44430910843e)
private def q86xRead37 : Source := (Grid.page0.discount.pull 8 0x3f988fa5d4296cb053)
private theorem q86xRead37Ok : q86xRead37.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x3f988fa5d4296cb053)
private def q86xRead38 : Source := (Grid.page0.discount.pull 8 0x33944ce4c389309847)
private theorem q86xRead38Ok : q86xRead38.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x33944ce4c389309847)
def q86xInput : Cubes := ⟨⟨⟨packedWord(8,36,288230414806417408,0xf00000000f00000000900000000f00000000300000000900000000000000000000000000),true⟩,⟨packedWord(8,37,288230427691319296,0x90000000048000000018000000012000000001800000003000000000000000000000000000),true⟩⟩,⟨⟨packedWord(8,0,288230452018014060,0x0),true⟩,⟨packedWord(8,0,288230469610200105,0x0),true⟩⟩,⟨⟨packedWord(8,38,288230616669880320,0x6000000000800000000600000000040000000080000000004000000001000000000000000000),true⟩,⟨packedWord(8,38,288230633849749504,0x7000000000800000000700000000040000000090000000004000000001000000000000000000),true⟩⟩,⟨⟨packedWord(8,36,288230410511450112,0x800000000800000000800000000800000000000000000800000000000000000000000000),true⟩,⟨packedWord(8,37,288230444871188480,0x80000000040000000010000000010000000000000000002000000000000000000000000000),true⟩⟩⟩
def q86xLeaf : LeafData := ⟨⟨⟨q86xRead1,q86xRead2⟩,⟨⟨packedWord(8,0,288230376151711744,0x0),true⟩,⟨q86xRead3,q86xRead4⟩⟩,⟨⟨packedWord(8,36,288230376151711744,0xb80000000b80000000600000000b80000000090000000600000000000000000000000000),true⟩,⟨q86xRead5,q86xRead6⟩⟩,⟨packedWord(8,0,288243311582626750,0x0),packedWord(8,0,288246311102839047,0x0)⟩,⟨q86xRead7,q86xRead8⟩,⟨⟨q86xRead9,⟨q86xRead10,q86xRead11⟩⟩,⟨q86xRead12,⟨q86xRead13,q86xRead14⟩⟩⟩,⟨q86xRead15,q86xRead16⟩,⟨q86xRead17,q86xRead18⟩,⟨⟨packedWord(8,44,288236386690225693,0x4733acb7b100d9fc25a271f8cd1ba0e2000000000009604c879f2a17dd205424fb52d3a57caeac5733e4c6d),packedWord(8,45,288238522027566262,0x6cd6cef0a900838eb92168a87f1f3ba1600000000000d36ae9570650d299a55745ba18f4e7a5079ea17859702)⟩,⟨packedWord(8,38,288236888837277845,0x9867624f76b185f6a9e51dd98cd1ac180af009034b40031da769dfc2e00000000000fffc84b6),packedWord(8,39,288238465930936310,0x784de00f0d0091f6d14d339c8966c4123d967f007bcafaf2eadc719067800000000000ffef04ec)⟩,⟨packedWord(8,41,288233308182719146,0x1f07c1f07c464646464647c1f07c1f1555555555600000000005555555555aaaaaaaaaad999999999a),packedWord(8,41,288233574730992547,0x253c8253c8c5d1745d17494f2094f235b8a15b8a2000000000056e2856e28ab7142b7145a98ef606a7)⟩,⟨packedWord(8,0,288230376151711744,0x0),true⟩,⟨packedWord(8,37,288230752540310294,0x93f612b8e96a31e67924fd84ae3a2dfb73912b9b5fd6340b7edce4485bf6e7224000000000),true⟩⟩⟩,⟨⟨q86xRead19,(some ⟨⟨q86xRead20,⟨q86xRead21,q86xRead22⟩⟩,⟨q86xRead10,q86xRead14⟩,⟨⟨q86xRead9,⟨q86xRead10,q86xRead11⟩⟩,⟨q86xRead12,⟨q86xRead13,q86xRead14⟩⟩⟩⟩)⟩,⟨⟨q86xRead23,q86xRead24⟩,⟨q86xRead25,q86xRead26⟩,q86xRead27,q86xRead28,⟨packedWord(8,44,288240319141647891,0x221a2342d3c0000000000088748a85793221a2342d3cccb4cee67f3ccb4cee67f3),packedWord(8,45,288242662620411634,0x71b71df1f9800000000000554d55f19cf8e36e3be3f3238bb91104231c5dc888211)⟩,⟨packedWord(8,32,288231196140963637,0x80d8c87a80d8c87a4011178580d8c87a10d11db0401117850000000000000000),packedWord(8,32,288231196141085944,0x80d8cb0080d8cb00401118c680d8cb0010d11e04401118c60000000000000000)⟩,⟨packedWord(8,32,288231196423104352,0xc1a48b98c1a48b987007ad44c1a48b981563480a7007ad440000000000000000),packedWord(8,32,288231196423226743,0xc1a48f63c1a48f637007af76c1a48f63156348757007af760000000000000000)⟩⟩,⟨⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨packedWord(8,34,288231441699019097,0x28fa72ea2416c08cf28fa72ea294c4e21b00000000294c4e21ba5313886ee8554d0f),packedWord(8,34,288231450188528767,0x21c7f475d971766d521c7f475ddb71a1f3000000001db71a1f376dc687ce1ff10878),packedWord(8,34,288231446057052665,0x256ac5561e901142c256ac556234e6ecc000000000234e6ecc08d39bb30280fab8e3),packedWord(8,34,288231446057052666,0x256ac5561e901142c256ac556234e6ecc000000000234e6ecc08d39bb30280fab8e3)⟩,⟨packedWord(8,33,288230538017715865,0xf60f46dcfb07a36e649b584b7ec1e8db93068887fc936b096c0000000000000000),packedWord(8,34,288230539642030121,0x9574661aa55d1986a62d35f55255d1986a18677edb58b4d7d5400000000000000000),packedWord(8,34,288230538828197693,0x882a4e1b620a9386d55f181f2e20a9386d184ddafa157c607cb00000000000000000),packedWord(8,34,288230538828197694,0x882a4e1b620a9386d55f181f2e20a9386d184ddafa157c607cb00000000000000000)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨packedWord(8,37,288231185909672736,0x3382641c1c66d70d3acaaf72c6db3feeea0420000000004c54e3cb3a3607086bd439aaaf6e),packedWord(8,37,288231206481206840,0x37f742e80406c3f7574bef88475b283a001e8000000000469abe8b59fc54a9f21277465af2),packedWord(8,37,288231196123109760,0x35cf14d5e4381bec014b53a937e53468efdef000000000498cbbae1a19a2071c535c183f20),packedWord(8,37,288231196123109761,0x35cf14d5e4381bec014b53a937e53468efdef000000000498cbbae1a19a2071c535c183f20)⟩⟩,⟨packedWord(8,32,288231196140963637,0x80d8c87a80d8c87a4011178580d8c87a10d11db0401117850000000000000000),packedWord(8,32,288231196423226743,0xc1a48f63c1a48f637007af76c1a48f63156348757007af760000000000000000),packedWord(8,32,288231196272405106,0x9fc27a2f9fc27a2f567ac8b29fc27a2f131d5ba4567ac8b20000000000000000),packedWord(8,32,288231196272405107,0x9fc27a2f9fc27a2f567ac8b29fc27a2f131d5ba4567ac8b20000000000000000)⟩,⟨packedWord(8,41,288233448893822928,0x333f479931d5c3d5e55a8a7182bd1ed9937284a4300000000005fca7061526b26c6d17a19febceb277),packedWord(8,41,288233767747304104,0x41b124bd1d5a696491dd8dc1879996bb666aa8be60000000000667cfbbe73ec609589865b4c8114cb9),packedWord(8,41,288233601333601805,0x3a0685edefd81fddbcedcbfef65e7e7a7afad37670000000000631e7ebd3e2bcbc10cbbdaa517892d1),packedWord(8,41,288233601333601806,0x3a0685edefd81fddbcedcbfef65e7e7a7afad37670000000000631e7ebd3e2bcbc10cbbdaa517892d1)⟩,⟨⟨packedWord(8,0,288243311582626750,0x0),packedWord(8,0,288246311102839047,0x0),packedWord(8,0,288244655523501169,0x0),packedWord(8,0,288244655523501170,0x0)⟩,⟨packedWord(8,0,288231475663339520,0x0),packedWord(8,0,288231475663339520,0x0),packedWord(8,0,288231475663339520,0x0),packedWord(8,0,288231475663339520,0x0)⟩,packedWord(8,41,288233448893822928,0x333f479931d5c3d5e55a8a7182bd1ed9937284a4300000000005fca7061526b26c6d17a19febceb277),packedWord(8,41,288233767747304104,0x41b124bd1d5a696491dd8dc1879996bb666aa8be60000000000667cfbbe73ec609589865b4c8114cb9)⟩⟩,(some ⟨⟨⟨q86xRead29,q86xRead30⟩,⟨q86xRead10,q86xRead14⟩,⟨⟨q86xRead9,⟨q86xRead10,q86xRead11⟩⟩,⟨q86xRead12,⟨q86xRead13,q86xRead14⟩⟩⟩,⟨q86xRead31,q86xRead32⟩,⟨packedWord(8,33,288231458232956897,0x2b13ae4f4b7804f3cac4eb93d5913d1c9000000005644f4726b227a393844c7c52),packedWord(8,33,288231462675381945,0x230fb77134a1530d88c3eddc4f5a6e2b8000000003d69b8ae1eb4dc57118cbbb3c)⟩⟩,⟨packedWord(8,31,288231195910803865,0xb63126779334ab7d28603cee6b8a89d0b9f0320b6c319800000000009f4faa),packedWord(8,32,288231196233816109,0xa9068a9bb063c89a5edbb1beb251913d0c0a816f6646a1610000000000bca153),packedWord(8,32,288231196072278173,0x8203b5598a8d370141ec949f8c79d9bf08eca41949f4aae30000000000adf704),packedWord(8,32,288231196072278174,0x8203b5598a8d370141ec949f8c79d9bf08eca41949f4aae30000000000adf704)⟩⟩)⟩
theorem q86xLeafValid : q86xLeaf.Valid 8 := ⟨⟨⟨q86xRead1Ok,q86xRead2Ok⟩,⟨q86xRead3Ok,q86xRead4Ok⟩,⟨q86xRead5Ok,q86xRead6Ok⟩,⟨q86xRead7Ok,q86xRead8Ok⟩,⟨⟨q86xRead9Ok,⟨q86xRead10Ok,q86xRead11Ok⟩⟩,⟨q86xRead12Ok,⟨q86xRead13Ok,q86xRead14Ok⟩⟩⟩,⟨q86xRead15Ok,q86xRead16Ok⟩,⟨q86xRead17Ok,q86xRead18Ok⟩⟩,⟨⟨q86xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q86xRead20Ok,⟨q86xRead21Ok,q86xRead22Ok⟩⟩,⟨q86xRead10Ok,q86xRead14Ok⟩,⟨⟨q86xRead9Ok,⟨q86xRead10Ok,q86xRead11Ok⟩⟩,⟨q86xRead12Ok,⟨q86xRead13Ok,q86xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q86xRead23Ok,q86xRead24Ok⟩,⟨q86xRead25Ok,q86xRead26Ok⟩,q86xRead27Ok,q86xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q86xRead29Ok,q86xRead30Ok⟩,⟨q86xRead10Ok,q86xRead14Ok⟩,⟨⟨q86xRead9Ok,⟨q86xRead10Ok,q86xRead11Ok⟩⟩,⟨q86xRead12Ok,⟨q86xRead13Ok,q86xRead14Ok⟩⟩⟩,⟨q86xRead31Ok,q86xRead32Ok⟩⟩)⟩
def q86xPay : RefinedRead := ⟨⟨q86xRead33,q86xRead34⟩,⟨q86xRead35,⟨q86xRead36,q86xRead37⟩,⟨q86xRead36,q86xRead37⟩⟩,⟨q86xRead38,⟨q86xRead33,q86xRead34⟩,⟨q86xRead33,q86xRead34⟩⟩,(.right ⟨⟨packedWord(8,34,288231454646599509,0x23f6922f48fda48bd0000000008fda48bd9512da20c000000008b8e8bd922e3a2f64),packedWord(8,34,288231489296024877,0xfef03ba0bfbc0ee82e10da92bbfbc0ee8207a88794b8436a4ae00000000000000000),packedWord(8,33,288231476564016598,0x8ff8d189c7fc68c4d37930d2b1ff1a3131135737326f261a540000000000000000),packedWord(8,33,288231476564016599,0x8ff8d189c7fc68c4d37930d2b1ff1a3131135737326f261a540000000000000000)⟩,⟨packedWord(8,36,288231313111175563,0x395a73c06a8bb4d50f32ef1d3d4bfd2c388e000000000bac79064fb1748f142c99213f75),packedWord(8,36,288231326055907141,0x3b8760de494fd4f30236a5cedb2ac2123f83000000000a83ba6aeb9d0a78300b54971957),packedWord(8,36,288231319539138017,0x3a6dc3cdc9ef8850d134c46a292b61634f74000000000b19cb00ada75c6b106bf8aa0736),packedWord(8,36,288231319539138018,0x3a6dc3cdc9ef8850d134c46a292b61634f74000000000b19cb00ada75c6b106bf8aa0736)⟩⟩),⟨⟨packedWord(8,45,288265423300139121,0x16d087d82a2b3ab586287e45b421f60a8afaf7640100e000000000003ebdd9004039f5eec80201d2d2905e4013),packedWord(8,45,288277284302926411,0x21ba26b86bfbf3d2bec819486e89ae1aff3aca4530baa000000000004eb2914c2eaa75948a61755817546a0edd),packedWord(8,45,288270662344698494,0x1b882b7345d38f11742894c6e20adcd17517c3a49e5cd0000000000045f0e92797362f87493cb9b52ef03a9fb1),packedWord(8,45,288270662344698495,0x1b882b7345d38f11742894c6e20adcd17517c3a49e5cd0000000000045f0e92797362f87493cb9b52ef03a9fb1)⟩,⟨packedWord(8,37,288231515005554923,0x8001e37ccc000f1be652f9c57cb70003c6f99190146a01a5f38af96c000000000000000000),packedWord(8,37,288231528430004635,0x9c57bcb764e2bde5bb19c027416138af796ec194cbb74733804e82c0000000000000000000),packedWord(8,37,288231521698115038,0x8e0e2f561c70717ab0d655897d531c1c5eac31926e4be6acab12faa4000000000000000000),packedWord(8,37,288231521698115039,0x8e0e2f561c70717ab0d655897d531c1c5eac31926e4be6acab12faa4000000000000000000)⟩⟩⟩
theorem q86xPayValid : q86xPay.Valid 8 := ⟨⟨q86xRead33Ok,q86xRead34Ok⟩,⟨q86xRead35Ok,⟨q86xRead36Ok,q86xRead37Ok⟩,⟨q86xRead36Ok,q86xRead37Ok⟩⟩,⟨q86xRead38Ok,⟨q86xRead33Ok,q86xRead34Ok⟩,⟨q86xRead33Ok,q86xRead34Ok⟩⟩,True.intro⟩
theorem q86xCheck : Mixed.LeafData.refined q86xLeaf 8 pMidSeven .small q86xInput q86xPay = true := by decide +kernel
theorem q86xDone  : Solved pMidSeven .small 1 8 q86xInput := Mixed.refined q86xLeafValid q86xPayValid q86xCheck
end FreeOrder.FullInfo.Packed.GenSevenSmall
