import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.MiddleTwo
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenTwoPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q33xRead1 : Source := (((Grid.page14848.discount.slice 128 1).append 1 (Grid.page16896.discount.slice 0 1)).append 2 (Grid.page17408.discount.slice 256 1))
private theorem q33xRead1Ok : q33xRead1.Valid 3 Sample.v :=
  (((Grid.verified14848.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified16896.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified17408.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q33xRead2 : Source := (((Grid.page15360.discount.slice 0 1).append 1 (Grid.page17408.discount.slice 256 1)).append 2 (Grid.page18432.discount.slice 0 1))
private theorem q33xRead2Ok : q33xRead2.Valid 3 Sample.v :=
  (((Grid.verified15360.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified17408.1.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified18432.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q33xRead3 : Source := (Grid.page0.discount.pull 3 0x804017)
private theorem q33xRead3Ok : q33xRead3.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x804017)
private def q33xRead4 : Source := (Grid.page0.discount.pull 3 0x844218)
private theorem q33xRead4Ok : q33xRead4.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x844218)
private def q33xRead5 : Source := (Grid.page7680.discount.pull 3 0x4e66308)
private theorem q33xRead5Ok : q33xRead5.Valid 3 Sample.v :=
  (Grid.verified7680.1.pullFull 3 0x4e66308)
private def q33xRead6 : Source := (Grid.page7680.discount.pull 3 0x4ea6509)
private theorem q33xRead6Ok : q33xRead6.Valid 3 Sample.v :=
  (Grid.verified7680.1.pullFull 3 0x4ea6509)
private def q33xRead7 : Source := (((Grid.page13824.discount.slice 110 1).append 1 (Grid.page15360.discount.slice 494 1)).append 2 (Grid.page16384.discount.slice 238 1))
private theorem q33xRead7Ok : q33xRead7.Valid 3 Sample.v :=
  (((Grid.verified13824.1.slice (i:=110) (m:=1) (by decide +kernel)).append (Grid.verified15360.1.slice (i:=494) (m:=1) (by decide +kernel))).append (Grid.verified16384.1.slice (i:=238) (m:=1) (by decide +kernel)))
private def q33xRead8 : Source := (((Grid.page14848.discount.slice 174 1).append 1 (Grid.page16896.discount.slice 318 1)).append 2 (Grid.page17920.discount.slice 62 1))
private theorem q33xRead8Ok : q33xRead8.Valid 3 Sample.v :=
  (((Grid.verified14848.1.slice (i:=174) (m:=1) (by decide +kernel)).append (Grid.verified16896.1.slice (i:=318) (m:=1) (by decide +kernel))).append (Grid.verified17920.1.slice (i:=62) (m:=1) (by decide +kernel)))
private def q33xRead9 : Source := (Grid.aux256.phi.pull 3 0x3058251)
private theorem q33xRead9Ok : q33xRead9.Valid 3 Sample.phi :=
  (Grid.certified256.phi.short 3 0x3058251 (by decide +kernel))
private def q33xRead10 : Source := (Grid.aux256.dphi.pull 3 0x3058251)
private theorem q33xRead10Ok : q33xRead10.Valid 3 Sample.dphi :=
  (Grid.certified256.dphi.short 3 0x3058251 (by decide +kernel))
private def q33xRead11 : Source := (Grid.aux256.dphi.pull 3 0x3098452)
private theorem q33xRead11Ok : q33xRead11.Valid 3 Sample.dphi :=
  (Grid.certified256.dphi.short 3 0x3098452 (by decide +kernel))
private def q33xRead12 : Source := (Grid.aux1024.phi.pull 3 0x442211)
private theorem q33xRead12Ok : q33xRead12.Valid 3 Sample.phi :=
  (Grid.certified1024.phi.short 3 0x442211 (by decide +kernel))
private def q33xRead13 : Source := (Grid.aux1024.dphi.pull 3 0x442211)
private theorem q33xRead13Ok : q33xRead13.Valid 3 Sample.dphi :=
  (Grid.certified1024.dphi.short 3 0x442211 (by decide +kernel))
private def q33xRead14 : Source := (Grid.aux1024.dphi.pull 3 0x482412)
private theorem q33xRead14Ok : q33xRead14.Valid 3 Sample.dphi :=
  (Grid.certified1024.dphi.short 3 0x482412 (by decide +kernel))
private def q33xRead15 : Source := (Grid.aux256.sinc.pull 3 0x3058251)
private theorem q33xRead15Ok : q33xRead15.Valid 3 Sample.sinc :=
  (Grid.certified256.sinc.short 3 0x3058251 (by decide +kernel))
private def q33xRead16 : Source := (Grid.aux1024.sinc.pull 3 0x482412)
private theorem q33xRead16Ok : q33xRead16.Valid 3 Sample.sinc :=
  (Grid.certified1024.sinc.short 3 0x482412 (by decide +kernel))
private def q33xRead17 : Source := (Grid.aux256.th.pull 3 0x3058251)
private theorem q33xRead17Ok : q33xRead17.Valid 3 Sample.th :=
  (Grid.certified256.th.short 3 0x3058251 (by decide +kernel))
private def q33xRead18 : Source := (Grid.aux1024.th.pull 3 0x482412)
private theorem q33xRead18Ok : q33xRead18.Valid 3 Sample.th :=
  (Grid.certified1024.th.short 3 0x482412 (by decide +kernel))
private def q33xRead19 : Source := (((Grid.page14848.discount.slice 320 1).append 1 (Grid.page16896.discount.slice 384 1)).append 2 (Grid.page17920.discount.slice 128 1))
private theorem q33xRead19Ok : q33xRead19.Valid 3 Sample.v :=
  (((Grid.verified14848.1.slice (i:=320) (m:=1) (by decide +kernel)).append (Grid.verified16896.1.slice (i:=384) (m:=1) (by decide +kernel))).append (Grid.verified17920.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q33xRead20 : Source := (Grid.aux512.phi.pull 3 0x345a281)
private theorem q33xRead20Ok : q33xRead20.Valid 3 Sample.phi :=
  (Grid.certified512.phi.short 3 0x345a281 (by decide +kernel))
private def q33xRead21 : Source := (Grid.aux512.dphi.pull 3 0x345a281)
private theorem q33xRead21Ok : q33xRead21.Valid 3 Sample.dphi :=
  (Grid.certified512.dphi.short 3 0x345a281 (by decide +kernel))
private def q33xRead22 : Source := (Grid.aux512.dphi.pull 3 0x349a482)
private theorem q33xRead22Ok : q33xRead22.Valid 3 Sample.dphi :=
  (Grid.certified512.dphi.short 3 0x349a482 (by decide +kernel))
private def q33xRead23 : Source := (((Grid.page14848.price.slice 128 1).append 1 (Grid.page16896.price.slice 0 1)).append 2 (Grid.page17408.price.slice 256 1))
private theorem q33xRead23Ok : q33xRead23.Valid 3 Sample.U :=
  (((Grid.verified14848.2.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified16896.2.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified17408.2.slice (i:=256) (m:=1) (by decide +kernel)))
private def q33xRead24 : Source := (((Grid.page15360.price.slice 1 1).append 1 (Grid.page17408.price.slice 257 1)).append 2 (Grid.page18432.price.slice 1 1))
private theorem q33xRead24Ok : q33xRead24.Valid 3 Sample.U :=
  (((Grid.verified15360.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified17408.2.slice (i:=257) (m:=1) (by decide +kernel))).append (Grid.verified18432.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q33xRead25 : Source := (((Grid.page14848.price.slice 320 1).append 1 (Grid.page16896.price.slice 384 1)).append 2 (Grid.page17920.price.slice 128 1))
private theorem q33xRead25Ok : q33xRead25.Valid 3 Sample.U :=
  (((Grid.verified14848.2.slice (i:=320) (m:=1) (by decide +kernel)).append (Grid.verified16896.2.slice (i:=384) (m:=1) (by decide +kernel))).append (Grid.verified17920.2.slice (i:=128) (m:=1) (by decide +kernel)))
private def q33xRead26 : Source := (((Grid.page14848.price.slice 321 1).append 1 (Grid.page16896.price.slice 385 1)).append 2 (Grid.page17920.price.slice 129 1))
private theorem q33xRead26Ok : q33xRead26.Valid 3 Sample.U :=
  (((Grid.verified14848.2.slice (i:=321) (m:=1) (by decide +kernel)).append (Grid.verified16896.2.slice (i:=385) (m:=1) (by decide +kernel))).append (Grid.verified17920.2.slice (i:=129) (m:=1) (by decide +kernel)))
private def q33xRead27 : Source := (Grid.page0.discount.pull 3 0x79bb1a3)
private theorem q33xRead27Ok : q33xRead27.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x79bb1a3)
private def q33xRead28 : Source := (Grid.page0.discount.pull 3 0x1188c34)
private theorem q33xRead28Ok : q33xRead28.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x1188c34)
private def q33xRead29 : Source := (Grid.aux512.psi.pull 3 0x345a281)
private theorem q33xRead29Ok : q33xRead29.Valid 3 Sample.psi :=
  (Grid.certified512.psi.short 3 0x345a281 (by decide +kernel))
private def q33xRead30 : Source := (Grid.aux512.psi.pull 3 0x349a482)
private theorem q33xRead30Ok : q33xRead30.Valid 3 Sample.psi :=
  (Grid.certified512.psi.short 3 0x349a482 (by decide +kernel))
private def q33xRead31 : Source := (Grid.aux256.psi.pull 3 0x3058251)
private theorem q33xRead31Ok : q33xRead31.Valid 3 Sample.psi :=
  (Grid.certified256.psi.short 3 0x3058251 (by decide +kernel))
private def q33xRead32 : Source := (Grid.aux1024.psi.pull 3 0x482412)
private theorem q33xRead32Ok : q33xRead32.Valid 3 Sample.psi :=
  (Grid.certified1024.psi.short 3 0x482412 (by decide +kernel))
private def q33xRead33 : Source := (Grid.page0.discount.pull 3 0x7078351)
private theorem q33xRead33Ok : q33xRead33.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x7078351)
private def q33xRead34 : Source := (Grid.page1024.discount.pull 3 0x442211)
private theorem q33xRead34Ok : q33xRead34.Valid 3 Sample.v :=
  (Grid.verified1024.1.pullFull 3 0x442211)
private def q33xRead35 : Source := ((Grid.page0.discount.slice 440 1).append 1 (Grid.page512.discount.pull 2 0xbc59))
private theorem q33xRead35Ok : q33xRead35.Valid 3 Sample.v :=
  ((Grid.verified0.1.slice (i:=440) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 2 0xbc59))
private def q33xRead36 : Source := ((Grid.page1024.discount.pull 2 0x3f1c3).append 2 (Grid.page1536.discount.slice 6 1))
private theorem q33xRead36Ok : q33xRead36.Valid 3 Sample.v :=
  ((Grid.verified1024.1.pullFull 2 0x3f1c3).append (Grid.verified1536.1.slice (i:=6) (m:=1) (by decide +kernel)))
def q33xInput : Cubes := ⟨⟨⟨packedWord(3,40,288234396241100800,0xa80000000078000000000000000000),true⟩,⟨packedWord(3,40,288234499320315904,0xc00000000090000000000000000000),true⟩⟩,⟨⟨packedWord(3,33,288230389345851277,0x4189374be0c49ba5e00000000),true⟩,⟨packedWord(3,0,288230398141944300,0x0),true⟩⟩,⟨⟨packedWord(3,0,288237917577412608,0x0),true⟩,⟨packedWord(3,0,288244359491485696,0x0),true⟩⟩,⟨⟨packedWord(3,0,288231475663339520,0x0),true⟩,⟨packedWord(3,0,288256764430778368,0x0),true⟩⟩⟩
def q33xLeaf : LeafData := ⟨⟨⟨q33xRead1,q33xRead2⟩,⟨⟨packedWord(3,32,288230382325727232,0x900000009000000000000000),true⟩,⟨q33xRead3,q33xRead4⟩⟩,⟨⟨packedWord(3,34,288232508602974208,0x310000000a4000000000000000),true⟩,⟨q33xRead5,q33xRead6⟩⟩,⟨packedWord(3,0,288285351733099344,0x0),packedWord(3,45,288299095628449370,0x14d555555773)⟩,⟨q33xRead7,q33xRead8⟩,⟨⟨q33xRead9,⟨q33xRead10,q33xRead11⟩⟩,⟨q33xRead12,⟨q33xRead13,q33xRead14⟩⟩⟩,⟨q33xRead15,q33xRead16⟩,⟨q33xRead17,q33xRead18⟩,⟨⟨packedWord(3,30,288231475832359120,0x1256cdd60afb6eb),packedWord(3,30,288231475991790104,0x23a531535384c93)⟩,⟨packedWord(3,39,288257050741878014,0x1a6112a248a9a06ba8360000000000),packedWord(3,44,288264362465693611,0x1440a0042f000000000009d4859b84f7)⟩,⟨packedWord(3,0,288230462606438522,0x0),packedWord(3,0,288230536456389874,0x0)⟩,⟨packedWord(3,32,288231466994671832,0x46b47999e75a42d),true⟩,⟨packedWord(3,30,288233147384962171,0x2413cc24),true⟩⟩⟩,⟨⟨q33xRead19,(some ⟨⟨q33xRead20,⟨q33xRead21,q33xRead22⟩⟩,⟨q33xRead10,q33xRead14⟩,⟨⟨q33xRead9,⟨q33xRead10,q33xRead11⟩⟩,⟨q33xRead12,⟨q33xRead13,q33xRead14⟩⟩⟩⟩)⟩,⟨⟨q33xRead23,q33xRead24⟩,⟨q33xRead25,q33xRead26⟩,q33xRead27,q33xRead28,⟨packedWord(3,34,288231488015024918,0x26791f7cf4a293ac2),packedWord(3,34,288231490596914689,0x2ea558b0b4f834d71)⟩,⟨packedWord(3,39,288232757303165693,0x107bdd5e8fd8739dbc5e0000000000),packedWord(3,39,288232757304197043,0x107bde5c6018739f2f688000000000)⟩,⟨packedWord(3,39,288232802267185115,0x11c0b2322f9bbbb2ca218000000000),packedWord(3,39,288232802268255783,0x11c0b349971bbbb478f68000000000)⟩⟩,⟨⟨packedWord(3,0,288230462606438522,0x0),packedWord(3,0,288230536456389874,0x0),packedWord(3,0,288230488480537907,0x0),packedWord(3,0,288230488480537908,0x0)⟩,⟨packedWord(3,0,288231252706767438,0x0),packedWord(3,35,288231366932850070,0x5d8ff692a),packedWord(3,34,288231310959593591,0x3af16e797),packedWord(3,34,288231310959593592,0x3af16e797)⟩,⟨packedWord(3,36,288231328130310635,0xf4caa85b2bb7cd562e000000000),packedWord(3,36,288231339700385347,0xfa8c125e0c9b094a37000000000),packedWord(3,36,288231334015981774,0xf8485c420c3568df73000000000),packedWord(3,36,288231334015981775,0xf8485c420c3568df73000000000)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨packedWord(3,37,288231203791951352,0x6819d211c274c2e4b66000000000),packedWord(3,37,288231322940975296,0x45bbe11e75c05379faa000000000),packedWord(3,37,288231261963849167,0x59c71b4db230ade5b90000000000),packedWord(3,37,288231261963849168,0x59c71b4db230ade5b90000000000)⟩⟩,⟨packedWord(3,39,288232757303165693,0x107bdd5e8fd8739dbc5e0000000000),packedWord(3,39,288232802268255783,0x11c0b349971bbbb478f68000000000),packedWord(3,39,288232779960031480,0x11278d0bd95a2a4501520000000000),packedWord(3,39,288232779960031481,0x11278d0bd95a2a4501520000000000)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨⟨packedWord(3,0,288285351733099344,0x0),packedWord(3,45,288299095628449370,0x14d555555773),packedWord(3,43,288291460131032534,0x6f1c71c7883),packedWord(3,43,288291460131032535,0x6f1c71c7883)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩⟩,(some ⟨⟨⟨q33xRead29,q33xRead30⟩,⟨q33xRead10,q33xRead14⟩,⟨⟨q33xRead9,⟨q33xRead10,q33xRead11⟩⟩,⟨q33xRead12,⟨q33xRead13,q33xRead14⟩⟩⟩,⟨q33xRead31,q33xRead32⟩,⟨packedWord(3,0,288231341751450084,0x0),packedWord(3,34,288231416435212830,0x3663dcf4e)⟩⟩,⟨packedWord(3,39,288232690525270000,0x113aecc9e059612621140000000000),packedWord(3,39,288232794599911516,0x11c89ca1e09bb6fa8bcb8000000000),packedWord(3,39,288232741418291272,0x1180ccf3581a81ea37bc8000000000),packedWord(3,39,288232741418291273,0x1180ccf3581a81ea37bc8000000000)⟩⟩)⟩
theorem q33xLeafValid : q33xLeaf.Valid 3 := ⟨⟨⟨q33xRead1Ok,q33xRead2Ok⟩,⟨q33xRead3Ok,q33xRead4Ok⟩,⟨q33xRead5Ok,q33xRead6Ok⟩,⟨q33xRead7Ok,q33xRead8Ok⟩,⟨⟨q33xRead9Ok,⟨q33xRead10Ok,q33xRead11Ok⟩⟩,⟨q33xRead12Ok,⟨q33xRead13Ok,q33xRead14Ok⟩⟩⟩,⟨q33xRead15Ok,q33xRead16Ok⟩,⟨q33xRead17Ok,q33xRead18Ok⟩⟩,⟨⟨q33xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q33xRead20Ok,⟨q33xRead21Ok,q33xRead22Ok⟩⟩,⟨q33xRead10Ok,q33xRead14Ok⟩,⟨⟨q33xRead9Ok,⟨q33xRead10Ok,q33xRead11Ok⟩⟩,⟨q33xRead12Ok,⟨q33xRead13Ok,q33xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q33xRead23Ok,q33xRead24Ok⟩,⟨q33xRead25Ok,q33xRead26Ok⟩,q33xRead27Ok,q33xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q33xRead29Ok,q33xRead30Ok⟩,⟨q33xRead10Ok,q33xRead14Ok⟩,⟨⟨q33xRead9Ok,⟨q33xRead10Ok,q33xRead11Ok⟩⟩,⟨q33xRead12Ok,⟨q33xRead13Ok,q33xRead14Ok⟩⟩⟩,⟨q33xRead31Ok,q33xRead32Ok⟩⟩)⟩
def q33xPay : BasicRead := ⟨⟨q33xRead33,q33xRead34⟩,⟨q33xRead35,q33xRead36⟩,(.right ⟨packedWord(3,43,288239337954731953,0x15abd3c8c3a5bf5be7c36e80000000000),packedWord(3,43,288240416940982314,0x1f3fda80497ab6f2e071ac00000000000)⟩ ⟨⟨packedWord(3,39,288232757303165693,0x107bdd5e8fd8739dbc5e0000000000),packedWord(3,39,288232802268255783,0x11c0b349971bbbb478f68000000000)⟩,⟨packedWord(3,33,288230400251779468,0x2fbf52eb51430af1),packedWord(3,31,288230444212886414,0x2feab35d069a1ced)⟩⟩),⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩⟩
theorem q33xPayValid : q33xPay.Valid 3 := ⟨⟨q33xRead33Ok,q33xRead34Ok⟩,⟨q33xRead35Ok,q33xRead36Ok⟩⟩
theorem q33xCheck : Mixed.ExactPayment.basic q33xLeaf 3 pMiddleTwo .post q33xInput q33xPay = true := by decide +kernel
theorem q33xDone  : Solved pMiddleTwo .post 1 3 q33xInput := Mixed.ExactPayment.basic_sound q33xLeafValid q33xPayValid q33xCheck
end FreeOrder.FullInfo.Packed.GenTwoPost
