import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MiddleTwo
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenTwoSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q30xRead1 : Source := (((Grid.page1536.discount.slice 0 1).append 1 (Grid.page0.discount.slice 384 1)).append 2 (Grid.page1024.discount.slice 128 1))
private theorem q30xRead1Ok : q30xRead1.Valid 3 Sample.v :=
  (((Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=384) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q30xRead2 : Source := (((Grid.page1536.discount.slice 384 1).append 1 (Grid.page512.discount.slice 256 1)).append 2 (Grid.page1536.discount.slice 0 1))
private theorem q30xRead2Ok : q30xRead2.Valid 3 Sample.v :=
  (((Grid.verified1536.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q30xRead3 : Source := (Grid.page0.discount.pull 3 0x0)
private theorem q30xRead3Ok : q30xRead3.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x0)
private def q30xRead4 : Source := (Grid.page0.discount.pull 3 0x40201)
private theorem q30xRead4Ok : q30xRead4.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x40201)
private def q30xRead5 : Source := (((Grid.page1024.discount.slice 427 1).append 1 (Grid.page0.discount.slice 335 1)).append 2 (Grid.page1024.discount.slice 57 1))
private theorem q30xRead5Ok : q30xRead5.Valid 3 Sample.v :=
  (((Grid.verified1024.1.slice (i:=427) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=335) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.slice (i:=57) (m:=1) (by decide +kernel)))
private def q30xRead6 : Source := (((Grid.page1024.discount.slice 428 1).append 1 (Grid.page0.discount.slice 336 1)).append 2 (Grid.page1024.discount.slice 58 1))
private theorem q30xRead6Ok : q30xRead6.Valid 3 Sample.v :=
  (((Grid.verified1024.1.slice (i:=428) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=336) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.slice (i:=58) (m:=1) (by decide +kernel)))
private def q30xRead7 : Source := (((Grid.page1024.discount.slice 481 1).append 1 (Grid.page0.discount.slice 358 1)).append 2 (Grid.page1024.discount.slice 97 1))
private theorem q30xRead7Ok : q30xRead7.Valid 3 Sample.v :=
  (((Grid.verified1024.1.slice (i:=481) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=358) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.slice (i:=97) (m:=1) (by decide +kernel)))
private def q30xRead8 : Source := (((Grid.page1536.discount.slice 368 1).append 1 (Grid.page512.discount.slice 243 1)).append 2 (Grid.page1024.discount.slice 496 1))
private theorem q30xRead8Ok : q30xRead8.Valid 3 Sample.v :=
  (((Grid.verified1536.1.slice (i:=368) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=243) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.slice (i:=496) (m:=1) (by decide +kernel)))
private def q30xRead9 : Source := (Grid.aux0.phi.pull 3 0x3c180f)
private theorem q30xRead9Ok : q30xRead9.Valid 3 Sample.phi :=
  (Grid.certified0.phi.short 3 0x3c180f (by decide +kernel))
private def q30xRead10 : Source := (Grid.aux0.dphi.pull 3 0x3c180f)
private theorem q30xRead10Ok : q30xRead10.Valid 3 Sample.dphi :=
  (Grid.certified0.dphi.short 3 0x3c180f (by decide +kernel))
private def q30xRead11 : Source := (Grid.aux0.dphi.pull 3 0x401a10)
private theorem q30xRead11Ok : q30xRead11.Valid 3 Sample.dphi :=
  (Grid.certified0.dphi.short 3 0x401a10 (by decide +kernel))
private def q30xRead12 : Source := (Grid.aux0.phi.pull 3 0x78321e)
private theorem q30xRead12Ok : q30xRead12.Valid 3 Sample.phi :=
  (Grid.certified0.phi.short 3 0x78321e (by decide +kernel))
private def q30xRead13 : Source := (Grid.aux0.dphi.pull 3 0x78321e)
private theorem q30xRead13Ok : q30xRead13.Valid 3 Sample.dphi :=
  (Grid.certified0.dphi.short 3 0x78321e (by decide +kernel))
private def q30xRead14 : Source := (Grid.aux0.dphi.pull 3 0x7c341f)
private theorem q30xRead14Ok : q30xRead14.Valid 3 Sample.dphi :=
  (Grid.certified0.dphi.short 3 0x7c341f (by decide +kernel))
private def q30xRead15 : Source := (Grid.aux0.sinc.pull 3 0x3c180f)
private theorem q30xRead15Ok : q30xRead15.Valid 3 Sample.sinc :=
  (Grid.certified0.sinc.short 3 0x3c180f (by decide +kernel))
private def q30xRead16 : Source := (Grid.aux0.sinc.pull 3 0x7c341f)
private theorem q30xRead16Ok : q30xRead16.Valid 3 Sample.sinc :=
  (Grid.certified0.sinc.short 3 0x7c341f (by decide +kernel))
private def q30xRead17 : Source := (Grid.aux0.th.pull 3 0x3c180f)
private theorem q30xRead17Ok : q30xRead17.Valid 3 Sample.th :=
  (Grid.certified0.th.short 3 0x3c180f (by decide +kernel))
private def q30xRead18 : Source := (Grid.aux0.th.pull 3 0x7c341f)
private theorem q30xRead18Ok : q30xRead18.Valid 3 Sample.th :=
  (Grid.certified0.th.short 3 0x7c341f (by decide +kernel))
private def q30xRead19 : Source := (((Grid.page1536.discount.slice 192 1).append 1 (Grid.page512.discount.slice 64 1)).append 2 (Grid.page1024.discount.slice 320 1))
private theorem q30xRead19Ok : q30xRead19.Valid 3 Sample.v :=
  (((Grid.verified1536.1.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=64) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.slice (i:=320) (m:=1) (by decide +kernel)))
private def q30xRead20 : Source := (Grid.aux0.phi.pull 3 0x582416)
private theorem q30xRead20Ok : q30xRead20.Valid 3 Sample.phi :=
  (Grid.certified0.phi.short 3 0x582416 (by decide +kernel))
private def q30xRead21 : Source := (Grid.aux0.dphi.pull 3 0x582416)
private theorem q30xRead21Ok : q30xRead21.Valid 3 Sample.dphi :=
  (Grid.certified0.dphi.short 3 0x582416 (by decide +kernel))
private def q30xRead22 : Source := (Grid.aux0.dphi.pull 3 0x5c2617)
private theorem q30xRead22Ok : q30xRead22.Valid 3 Sample.dphi :=
  (Grid.certified0.dphi.short 3 0x5c2617 (by decide +kernel))
private def q30xRead23 : Source := (((Grid.page1536.price.slice 0 1).append 1 (Grid.page0.price.slice 384 1)).append 2 (Grid.page1024.price.slice 128 1))
private theorem q30xRead23Ok : q30xRead23.Valid 3 Sample.U :=
  (((Grid.verified1536.2.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified0.2.slice (i:=384) (m:=1) (by decide +kernel))).append (Grid.verified1024.2.slice (i:=128) (m:=1) (by decide +kernel)))
private def q30xRead24 : Source := (((Grid.page1536.price.slice 385 1).append 1 (Grid.page512.price.slice 257 1)).append 2 (Grid.page1536.price.slice 1 1))
private theorem q30xRead24Ok : q30xRead24.Valid 3 Sample.U :=
  (((Grid.verified1536.2.slice (i:=385) (m:=1) (by decide +kernel)).append (Grid.verified512.2.slice (i:=257) (m:=1) (by decide +kernel))).append (Grid.verified1536.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q30xRead25 : Source := (((Grid.page1536.price.slice 192 1).append 1 (Grid.page512.price.slice 64 1)).append 2 (Grid.page1024.price.slice 320 1))
private theorem q30xRead25Ok : q30xRead25.Valid 3 Sample.U :=
  (((Grid.verified1536.2.slice (i:=192) (m:=1) (by decide +kernel)).append (Grid.verified512.2.slice (i:=64) (m:=1) (by decide +kernel))).append (Grid.verified1024.2.slice (i:=320) (m:=1) (by decide +kernel)))
private def q30xRead26 : Source := (((Grid.page1536.price.slice 193 1).append 1 (Grid.page512.price.slice 65 1)).append 2 (Grid.page1024.price.slice 321 1))
private theorem q30xRead26Ok : q30xRead26.Valid 3 Sample.U :=
  (((Grid.verified1536.2.slice (i:=193) (m:=1) (by decide +kernel)).append (Grid.verified512.2.slice (i:=65) (m:=1) (by decide +kernel))).append (Grid.verified1024.2.slice (i:=321) (m:=1) (by decide +kernel)))
private def q30xRead27 : Source := (Grid.page0.discount.pull 3 0x1c0609)
private theorem q30xRead27Ok : q30xRead27.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x1c0609)
private def q30xRead28 : Source := (Grid.page0.discount.pull 3 0x80203)
private theorem q30xRead28Ok : q30xRead28.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x80203)
private def q30xRead29 : Source := (Grid.aux0.psi.pull 3 0x582416)
private theorem q30xRead29Ok : q30xRead29.Valid 3 Sample.psi :=
  (Grid.certified0.psi.short 3 0x582416 (by decide +kernel))
private def q30xRead30 : Source := (Grid.aux0.psi.pull 3 0x5c2617)
private theorem q30xRead30Ok : q30xRead30.Valid 3 Sample.psi :=
  (Grid.certified0.psi.short 3 0x5c2617 (by decide +kernel))
private def q30xRead31 : Source := (Grid.aux0.psi.pull 3 0x3c180f)
private theorem q30xRead31Ok : q30xRead31.Valid 3 Sample.psi :=
  (Grid.certified0.psi.short 3 0x3c180f (by decide +kernel))
private def q30xRead32 : Source := (Grid.aux0.psi.pull 3 0x7c341f)
private theorem q30xRead32Ok : q30xRead32.Valid 3 Sample.psi :=
  (Grid.certified0.psi.short 3 0x7c341f (by decide +kernel))
private def q30xRead33 : Source := (Grid.page0.discount.pull 3 0x3c180f)
private theorem q30xRead33Ok : q30xRead33.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x3c180f)
private def q30xRead34 : Source := (Grid.page0.discount.pull 3 0x78321e)
private theorem q30xRead34Ok : q30xRead34.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x78321e)
private def q30xRead35 : Source := (Grid.page0.discount.pull 3 0x481a13)
private theorem q30xRead35Ok : q30xRead35.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x481a13)
private def q30xRead36 : Source := (Grid.page0.discount.pull 3 0x983828)
private theorem q30xRead36Ok : q30xRead36.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x983828)
def q30xInput : Cubes := ⟨⟨⟨packedWord(3,39,288230479230926848,0xc0000000000000000004800000000),true⟩,⟨packedWord(3,39,288230582310141952,0xc0000000000000000004800000000),true⟩⟩,⟨⟨packedWord(3,0,288230389345851277,0x0),true⟩,⟨packedWord(3,0,288230398141944300,0x0),true⟩⟩,⟨⟨packedWord(3,37,288230651029618688,0x4000000000000000001000000000),true⟩,⟨packedWord(3,37,288230719749095424,0x4000000000000000001000000000),true⟩⟩,⟨⟨packedWord(3,38,288230513590665216,0x20000000000000000003000000000),true⟩,⟨packedWord(3,39,288230651029618688,0x100000000000000000002000000000),true⟩⟩⟩
def q30xLeaf : LeafData := ⟨⟨⟨q30xRead1,q30xRead2⟩,⟨⟨packedWord(3,0,288230376151711744,0x0),true⟩,⟨q30xRead3,q30xRead4⟩⟩,⟨⟨packedWord(3,39,288230466077589504,0xba8000000000000000045c0000000),true⟩,⟨q30xRead5,q30xRead6⟩⟩,⟨packedWord(3,0,288285351733099344,0x0),packedWord(3,0,288322002120695245,0x0)⟩,⟨q30xRead7,q30xRead8⟩,⟨⟨q30xRead9,⟨q30xRead10,q30xRead11⟩⟩,⟨q30xRead12,⟨q30xRead13,q30xRead14⟩⟩⟩,⟨q30xRead15,q30xRead16⟩,⟨q30xRead17,q30xRead18⟩,⟨⟨packedWord(3,41,288232192186634790,0x1069876fee72d95c149b20000000000),packedWord(3,43,288232488588159009,0x1cd72ba48f2275fd3fbb400000000000)⟩,⟨packedWord(3,42,288259065766538177,0x24ebfa69c0f00000000003731e8c404a),packedWord(3,43,288280403436519327,0xf4165f3dc6000000000005af0a76535d)⟩,⟨packedWord(3,40,288233308182719146,0x88888888890000000000),packedWord(3,40,288233894588920628,0xcccccccccc0000000000)⟩,⟨packedWord(3,0,288230376151711744,0x0),true⟩,⟨packedWord(3,36,288230810771690230,0x9a889066e0000000009a889066e),true⟩⟩⟩,⟨⟨q30xRead19,(some ⟨⟨q30xRead20,⟨q30xRead21,q30xRead22⟩⟩,⟨q30xRead10,q30xRead14⟩,⟨⟨q30xRead9,⟨q30xRead10,q30xRead11⟩⟩,⟨q30xRead12,⟨q30xRead13,q30xRead14⟩⟩⟩⟩)⟩,⟨⟨q30xRead23,q30xRead24⟩,⟨q30xRead25,q30xRead26⟩,q30xRead27,q30xRead28,⟨packedWord(3,42,288233314325521661,0x868d134901cb4efb37f280000000000),packedWord(3,43,288233892218053362,0x38643f19553fd025bca0000000000000)⟩,⟨packedWord(3,35,288231198302654383,0x10cfc3d77c00000000790d438e4),packedWord(3,35,288231198302777336,0x10cfc42cc400000000790d45f9b)⟩,⟨packedWord(3,36,288231205370279504,0x5eb90e62a000000000a02472bd7),packedWord(3,36,288231205370404580,0x5eb910495000000000a02475fcf)⟩⟩,⟨⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨packedWord(3,31,288231467478389436,0x28670ee100000000),packedWord(3,30,288231471555575033,0xc349a0ec0000000),packedWord(3,31,288231469649103864,0x2071595500000000),packedWord(3,31,288231469649103865,0x2071595500000000)⟩,⟨packedWord(3,36,288230546274108498,0x6b0f8e893000000000a5a952177),packedWord(3,36,288230560195815317,0x71cc8c3ae000000000afd84e7a4),packedWord(3,36,288230553124355308,0x6e69d2d93000000000aabb9db39),packedWord(3,36,288230553124355309,0x6e69d2d93000000000aabb9db39)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨packedWord(3,35,288231232112869467,0xe9c086c00000000043f2b016e),packedWord(3,34,288231281265007427,0x5404d4f43634fa716),packedWord(3,34,288231257457466054,0x22308ba6fb5caafda),packedWord(3,34,288231257457466055,0x22308ba6fb5caafda)⟩⟩,⟨packedWord(3,35,288231198302654383,0x10cfc3d77c00000000790d438e4),packedWord(3,36,288231205370404580,0x5eb910495000000000a02475fcf),packedWord(3,36,288231201312809031,0x51699bfb30000000008d29beb24),packedWord(3,36,288231201312809032,0x51699bfb30000000008d29beb24)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩⟩,(some ⟨⟨⟨q30xRead29,q30xRead30⟩,⟨q30xRead10,q30xRead14⟩,⟨⟨q30xRead9,⟨q30xRead10,q30xRead11⟩⟩,⟨q30xRead12,⟨q30xRead13,q30xRead14⟩⟩⟩,⟨q30xRead31,q30xRead32⟩,⟨packedWord(3,30,288231471545316020,0xa376ea800000000),packedWord(3,29,288231473603060531,0x3118bf520000000)⟩⟩,⟨packedWord(3,35,288231196173539511,0x10a3103c5c00000000781542fe6),packedWord(3,36,288231206174455120,0x5ed77b871000000000a0615f155),packedWord(3,36,288231201143689554,0x507795fe00000000008be070e85),packedWord(3,36,288231201143689555,0x507795fe00000000008be070e85)⟩⟩)⟩
theorem q30xLeafValid : q30xLeaf.Valid 3 := ⟨⟨⟨q30xRead1Ok,q30xRead2Ok⟩,⟨q30xRead3Ok,q30xRead4Ok⟩,⟨q30xRead5Ok,q30xRead6Ok⟩,⟨q30xRead7Ok,q30xRead8Ok⟩,⟨⟨q30xRead9Ok,⟨q30xRead10Ok,q30xRead11Ok⟩⟩,⟨q30xRead12Ok,⟨q30xRead13Ok,q30xRead14Ok⟩⟩⟩,⟨q30xRead15Ok,q30xRead16Ok⟩,⟨q30xRead17Ok,q30xRead18Ok⟩⟩,⟨⟨q30xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q30xRead20Ok,⟨q30xRead21Ok,q30xRead22Ok⟩⟩,⟨q30xRead10Ok,q30xRead14Ok⟩,⟨⟨q30xRead9Ok,⟨q30xRead10Ok,q30xRead11Ok⟩⟩,⟨q30xRead12Ok,⟨q30xRead13Ok,q30xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q30xRead23Ok,q30xRead24Ok⟩,⟨q30xRead25Ok,q30xRead26Ok⟩,q30xRead27Ok,q30xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q30xRead29Ok,q30xRead30Ok⟩,⟨q30xRead10Ok,q30xRead14Ok⟩,⟨⟨q30xRead9Ok,⟨q30xRead10Ok,q30xRead11Ok⟩⟩,⟨q30xRead12Ok,⟨q30xRead13Ok,q30xRead14Ok⟩⟩⟩,⟨q30xRead31Ok,q30xRead32Ok⟩⟩)⟩
def q30xPay : BasicRead := ⟨⟨q30xRead33,q30xRead34⟩,⟨q30xRead35,q30xRead36⟩,(.right ⟨packedWord(3,37,288231393058895444,0x2788e362a40000000010d5b2535d),packedWord(3,36,288231588736110984,0x863383a24000000000f30de5e08)⟩ ⟨⟨packedWord(3,35,288231198302654383,0x10cfc3d77c00000000790d438e4),packedWord(3,36,288231205370404580,0x5eb910495000000000a02475fcf)⟩,⟨packedWord(3,35,288231290049538160,0x4b9714cefbfd27009000000000),packedWord(3,35,288231359263742801,0x28bb949528a5045ee800000000)⟩⟩),⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩⟩
theorem q30xPayValid : q30xPay.Valid 3 := ⟨⟨q30xRead33Ok,q30xRead34Ok⟩,⟨q30xRead35Ok,q30xRead36Ok⟩⟩
theorem q30xCheck : Mixed.ExactPayment.tiny q30xLeaf 3 pMiddleTwo .small q30xInput q30xPay = true := by decide +kernel
theorem q30xDone  : Solved pMiddleTwo .small 1 3 q30xInput := Mixed.ExactPayment.tiny_sound q30xLeafValid q30xPayValid q30xCheck
end FreeOrder.FullInfo.Packed.GenTwoSmall
