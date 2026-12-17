import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.MidTenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidTenSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q12xRead1 : Source := (((Grid.page11264.discount.slice 256 1).append 1 (Grid.page10752.discount.slice 0 1)).append 2 ((Grid.page12288.discount.slice 0 1).append 1 (Grid.page18432.discount.slice 0 1)))
private theorem q12xRead1Ok : q12xRead1.Valid 4 Sample.v :=
  (((Grid.verified11264.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified10752.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified18432.1.slice (i:=0) (m:=1) (by decide +kernel))))
private def q12xRead2 : Source := (((Grid.page12288.discount.pull 2 0x0).append 2 (Grid.page13824.discount.slice 0 1)).append 3 (Grid.page21504.discount.slice 0 1))
private theorem q12xRead2Ok : q12xRead2.Valid 4 Sample.v :=
  (((Grid.verified12288.1.pullFull 2 0x0).append (Grid.verified13824.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified21504.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q12xRead3 : Source := (Grid.page0.discount.pull 4 0x9a4ba512c)
private theorem q12xRead3Ok : q12xRead3.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x9a4ba512c)
private def q12xRead4 : Source := (Grid.page0.discount.pull 4 0x9acbe532d)
private theorem q12xRead4Ok : q12xRead4.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x9acbe532d)
private def q12xRead5 : Source := (Grid.page3072.discount.pull 4 0x6f31956bb)
private theorem q12xRead5Ok : q12xRead5.Valid 4 Sample.v :=
  (Grid.verified3072.1.pullFull 4 0x6f31956bb)
private def q12xRead6 : Source := (Grid.page3072.discount.pull 4 0x6fb1d58bc)
private theorem q12xRead6Ok : q12xRead6.Valid 4 Sample.v :=
  (Grid.verified3072.1.pullFull 4 0x6fb1d58bc)
private def q12xRead7 : Source := (((Grid.page10240.discount.slice 460 1).append 1 (Grid.page9728.discount.slice 466 1)).append 2 ((Grid.page11264.discount.slice 463 1).append 1 (Grid.page17408.discount.slice 204 1)))
private theorem q12xRead7Ok : q12xRead7.Valid 4 Sample.v :=
  (((Grid.verified10240.1.slice (i:=460) (m:=1) (by decide +kernel)).append (Grid.verified9728.1.slice (i:=466) (m:=1) (by decide +kernel))).append ((Grid.verified11264.1.slice (i:=463) (m:=1) (by decide +kernel)).append (Grid.verified17408.1.slice (i:=204) (m:=1) (by decide +kernel))))
private def q12xRead8 : Source := (((Grid.page11776.discount.pull 2 0x1b079).append 2 (Grid.page13312.discount.slice 210 1)).append 3 (Grid.page20992.discount.slice 204 1))
private theorem q12xRead8Ok : q12xRead8.Valid 4 Sample.v :=
  (((Grid.verified11776.1.pullFull 2 0x1b079).append (Grid.verified13312.1.slice (i:=210) (m:=1) (by decide +kernel))).append (Grid.verified20992.1.slice (i:=204) (m:=1) (by decide +kernel)))
private def q12xRead9 : Source := (Grid.aux256.phi.pull 4 0x1a0b85086)
private theorem q12xRead9Ok : q12xRead9.Valid 4 Sample.phi :=
  (Grid.certified256.phi.short 4 0x1a0b85086 (by decide +kernel))
private def q12xRead10 : Source := (Grid.aux256.dphi.pull 4 0x1a0b85086)
private theorem q12xRead10Ok : q12xRead10.Valid 4 Sample.dphi :=
  (Grid.certified256.dphi.short 4 0x1a0b85086 (by decide +kernel))
private def q12xRead11 : Source := (Grid.aux256.dphi.pull 4 0x1a8bc5287)
private theorem q12xRead11Ok : q12xRead11.Valid 4 Sample.dphi :=
  (Grid.certified256.dphi.short 4 0x1a8bc5287 (by decide +kernel))
private def q12xRead12 : Source := (((Grid.aux768.phi.slice 51 1).append 1 (Grid.aux512.phi.pull 2 0x602d)).append 3 (Grid.aux768.phi.slice 51 1))
private theorem q12xRead12Ok : q12xRead12.Valid 4 Sample.phi :=
  (((Grid.certified768.phi.slice (i:=51) (m:=1) (by decide +kernel)).append (Grid.certified512.phi.short 2 0x602d (by decide +kernel))).append (Grid.certified768.phi.slice (i:=51) (m:=1) (by decide +kernel)))
private def q12xRead13 : Source := (((Grid.aux768.dphi.slice 51 1).append 1 (Grid.aux512.dphi.pull 2 0x602d)).append 3 (Grid.aux768.dphi.slice 51 1))
private theorem q12xRead13Ok : q12xRead13.Valid 4 Sample.dphi :=
  (((Grid.certified768.dphi.slice (i:=51) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 2 0x602d (by decide +kernel))).append (Grid.certified768.dphi.slice (i:=51) (m:=1) (by decide +kernel)))
private def q12xRead14 : Source := (((Grid.aux768.dphi.slice 52 1).append 1 (Grid.aux512.dphi.pull 2 0x622e)).append 3 (Grid.aux768.dphi.slice 52 1))
private theorem q12xRead14Ok : q12xRead14.Valid 4 Sample.dphi :=
  (((Grid.certified768.dphi.slice (i:=52) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 2 0x622e (by decide +kernel))).append (Grid.certified768.dphi.slice (i:=52) (m:=1) (by decide +kernel)))
private def q12xRead15 : Source := (Grid.aux256.sinc.pull 4 0x1a0b85086)
private theorem q12xRead15Ok : q12xRead15.Valid 4 Sample.sinc :=
  (Grid.certified256.sinc.short 4 0x1a0b85086 (by decide +kernel))
private def q12xRead16 : Source := (((Grid.aux768.sinc.slice 52 1).append 1 (Grid.aux512.sinc.pull 2 0x622e)).append 3 (Grid.aux768.sinc.slice 52 1))
private theorem q12xRead16Ok : q12xRead16.Valid 4 Sample.sinc :=
  (((Grid.certified768.sinc.slice (i:=52) (m:=1) (by decide +kernel)).append (Grid.certified512.sinc.short 2 0x622e (by decide +kernel))).append (Grid.certified768.sinc.slice (i:=52) (m:=1) (by decide +kernel)))
private def q12xRead17 : Source := (Grid.aux256.th.pull 4 0x1a0b85086)
private theorem q12xRead17Ok : q12xRead17.Valid 4 Sample.th :=
  (Grid.certified256.th.short 4 0x1a0b85086 (by decide +kernel))
private def q12xRead18 : Source := (((Grid.aux768.th.slice 52 1).append 1 (Grid.aux512.th.pull 2 0x622e)).append 3 (Grid.aux768.th.slice 52 1))
private theorem q12xRead18Ok : q12xRead18.Valid 4 Sample.th :=
  (((Grid.certified768.th.slice (i:=52) (m:=1) (by decide +kernel)).append (Grid.certified512.th.short 2 0x622e (by decide +kernel))).append (Grid.certified768.th.slice (i:=52) (m:=1) (by decide +kernel)))
private def q12xRead19 : Source := (((Grid.page11776.discount.slice 128 1).append 1 (Grid.page11264.discount.slice 256 1)).append 2 ((Grid.page12800.discount.slice 256 1).append 1 (Grid.page19968.discount.slice 0 1)))
private theorem q12xRead19Ok : q12xRead19.Valid 4 Sample.v :=
  (((Grid.verified11776.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified11264.1.slice (i:=256) (m:=1) (by decide +kernel))).append ((Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified19968.1.slice (i:=0) (m:=1) (by decide +kernel))))
private def q12xRead20 : Source := ((Grid.aux512.phi.slice 73 1).append 1 (Grid.aux256.phi.pull 3 0x37cdc6a))
private theorem q12xRead20Ok : q12xRead20.Valid 4 Sample.phi :=
  ((Grid.certified512.phi.slice (i:=73) (m:=1) (by decide +kernel)).append (Grid.certified256.phi.short 3 0x37cdc6a (by decide +kernel)))
private def q12xRead21 : Source := ((Grid.aux512.dphi.slice 73 1).append 1 (Grid.aux256.dphi.pull 3 0x37cdc6a))
private theorem q12xRead21Ok : q12xRead21.Valid 4 Sample.dphi :=
  ((Grid.certified512.dphi.slice (i:=73) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.short 3 0x37cdc6a (by decide +kernel)))
private def q12xRead22 : Source := ((Grid.aux512.dphi.slice 74 1).append 1 (Grid.aux256.dphi.pull 3 0x380de6b))
private theorem q12xRead22Ok : q12xRead22.Valid 4 Sample.dphi :=
  ((Grid.certified512.dphi.slice (i:=74) (m:=1) (by decide +kernel)).append (Grid.certified256.dphi.short 3 0x380de6b (by decide +kernel)))
private def q12xRead23 : Source := (((Grid.page11264.price.slice 256 1).append 1 (Grid.page10752.price.slice 0 1)).append 2 ((Grid.page12288.price.slice 0 1).append 1 (Grid.page18432.price.slice 0 1)))
private theorem q12xRead23Ok : q12xRead23.Valid 4 Sample.U :=
  (((Grid.verified11264.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified10752.2.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified12288.2.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified18432.2.slice (i:=0) (m:=1) (by decide +kernel))))
private def q12xRead24 : Source := (((Grid.page12288.price.pull 2 0x201).append 2 (Grid.page13824.price.slice 1 1)).append 3 (Grid.page21504.price.slice 1 1))
private theorem q12xRead24Ok : q12xRead24.Valid 4 Sample.U :=
  (((Grid.verified12288.2.pullFull 2 0x201).append (Grid.verified13824.2.slice (i:=1) (m:=1) (by decide +kernel))).append (Grid.verified21504.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q12xRead25 : Source := (((Grid.page11776.price.slice 128 1).append 1 (Grid.page11264.price.slice 256 1)).append 2 ((Grid.page12800.price.slice 256 1).append 1 (Grid.page19968.price.slice 0 1)))
private theorem q12xRead25Ok : q12xRead25.Valid 4 Sample.U :=
  (((Grid.verified11776.2.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified11264.2.slice (i:=256) (m:=1) (by decide +kernel))).append ((Grid.verified12800.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified19968.2.slice (i:=0) (m:=1) (by decide +kernel))))
private def q12xRead26 : Source := (((Grid.page11776.price.slice 129 1).append 1 (Grid.page11264.price.slice 257 1)).append 2 ((Grid.page12800.price.slice 257 1).append 1 (Grid.page19968.price.slice 1 1)))
private theorem q12xRead26Ok : q12xRead26.Valid 4 Sample.U :=
  (((Grid.verified11776.2.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.verified11264.2.slice (i:=257) (m:=1) (by decide +kernel))).append ((Grid.verified12800.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified19968.2.slice (i:=1) (m:=1) (by decide +kernel))))
private def q12xRead27 : Source := ((Grid.page512.discount.pull 3 0x55dfd3f).append 3 (Grid.page1024.discount.slice 385 1))
private theorem q12xRead27Ok : q12xRead27.Valid 4 Sample.v :=
  ((Grid.verified512.1.pullFull 3 0x55dfd3f).append (Grid.verified1024.1.slice (i:=385) (m:=1) (by decide +kernel)))
private def q12xRead28 : Source := (Grid.page0.discount.pull 4 0x61ab13ca7)
private theorem q12xRead28Ok : q12xRead28.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x61ab13ca7)
private def q12xRead29 : Source := ((Grid.aux512.psi.slice 73 1).append 1 (Grid.aux256.psi.pull 3 0x37cdc6a))
private theorem q12xRead29Ok : q12xRead29.Valid 4 Sample.psi :=
  ((Grid.certified512.psi.slice (i:=73) (m:=1) (by decide +kernel)).append (Grid.certified256.psi.short 3 0x37cdc6a (by decide +kernel)))
private def q12xRead30 : Source := ((Grid.aux512.psi.slice 74 1).append 1 (Grid.aux256.psi.pull 3 0x380de6b))
private theorem q12xRead30Ok : q12xRead30.Valid 4 Sample.psi :=
  ((Grid.certified512.psi.slice (i:=74) (m:=1) (by decide +kernel)).append (Grid.certified256.psi.short 3 0x380de6b (by decide +kernel)))
private def q12xRead31 : Source := (Grid.aux256.psi.pull 4 0x1a0b85086)
private theorem q12xRead31Ok : q12xRead31.Valid 4 Sample.psi :=
  (Grid.certified256.psi.short 4 0x1a0b85086 (by decide +kernel))
private def q12xRead32 : Source := (((Grid.aux768.psi.slice 52 1).append 1 (Grid.aux512.psi.pull 2 0x622e)).append 3 (Grid.aux768.psi.slice 52 1))
private theorem q12xRead32Ok : q12xRead32.Valid 4 Sample.psi :=
  (((Grid.certified768.psi.slice (i:=52) (m:=1) (by decide +kernel)).append (Grid.certified512.psi.short 2 0x622e (by decide +kernel))).append (Grid.certified768.psi.slice (i:=52) (m:=1) (by decide +kernel)))
private def q12xRead33 : Source := (Grid.page0.discount.pull 4 0x9a4ba5186)
private theorem q12xRead33Ok : q12xRead33.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x9a4ba5186)
private def q12xRead34 : Source := (Grid.page512.discount.pull 4 0x998c05b33)
private theorem q12xRead34Ok : q12xRead34.Valid 4 Sample.v :=
  (Grid.verified512.1.pullFull 4 0x998c05b33)
private def q12xRead35 : Source := (Grid.page512.discount.pull 4 0x821c072ad)
private theorem q12xRead35Ok : q12xRead35.Valid 4 Sample.v :=
  (Grid.verified512.1.pullFull 4 0x821c072ad)
private def q12xRead36 : Source := (((Grid.page1536.discount.slice 169 1).append 1 (Grid.page1024.discount.pull 2 0x3735c)).append 3 (Grid.page2048.discount.slice 257 1))
private theorem q12xRead36Ok : q12xRead36.Valid 4 Sample.v :=
  (((Grid.verified1536.1.slice (i:=169) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.pullFull 2 0x3735c)).append (Grid.verified2048.1.slice (i:=257) (m:=1) (by decide +kernel)))
def q12xInput : Cubes := ⟨⟨⟨packedWord(4,41,288233262369734656,0xf0000000001800000000000000000003000000000),true⟩,⟨packedWord(4,42,288233674686595072,0x900000000006000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(4,0,288230530083339632,0x0),true⟩,⟨packedWord(4,0,288230596054037300,0x0),true⟩⟩,⟨⟨packedWord(4,39,288230773436186622,0x780000000078000000000000000051c0000001),true⟩,⟨packedWord(4,39,288231124549763071,0xa38000000203c000000000000000051c0000001),true⟩⟩,⟨⟨packedWord(4,39,288230723687776141,0x156635052611d7f42ca701720f2b98000000000),true⟩,⟨packedWord(4,39,288231046943640848,0xb397b5b56b4765dd73e67056ee47b8000000000),true⟩⟩⟩
def q12xLeaf : LeafData := ⟨⟨⟨q12xRead1,q12xRead2⟩,⟨⟨packedWord(4,32,288230455608606720,0xc0000000600000000000000040000000),true⟩,⟨q12xRead3,q12xRead4⟩⟩,⟨⟨packedWord(4,34,288231246687895552,0xcc0000001b000000000000000100000000),true⟩,⟨q12xRead5,q12xRead6⟩⟩,⟨packedWord(4,0,288235873709850604,0x0),packedWord(4,0,288238229806195891,0x0)⟩,⟨q12xRead7,q12xRead8⟩,⟨⟨q12xRead9,⟨q12xRead10,q12xRead11⟩⟩,⟨q12xRead12,⟨q12xRead13,q12xRead14⟩⟩⟩,⟨q12xRead15,q12xRead16⟩,⟨q12xRead17,q12xRead18⟩,⟨⟨packedWord(4,32,288231475698530831,0x56f34475ba263ae4c30c64c1),packedWord(4,33,288231475865803281,0x328e7e247752b899f56726a36)⟩,⟨packedWord(4,38,288233005532905918,0xac002c6064f8f418cfd00000000005bb575877),packedWord(4,38,288234234388080566,0xb431c21a550009285ba02ef96904c000000000)⟩,⟨packedWord(4,39,288231475663339520,0x1d85ccac11bc0d38ee018000000000),packedWord(4,41,288231991503084548,0x9865257dbdcf94585886298c9ba08700000000000)⟩,⟨packedWord(4,32,288231395890722742,0x5db00dc5ccdaa84f9e908dc5),true⟩,⟨packedWord(4,37,288231017445109307,0xfd4fc6d89019963a97c000000001fa3647ca8),true⟩⟩⟩,⟨⟨q12xRead19,(some ⟨⟨q12xRead20,⟨q12xRead21,q12xRead22⟩⟩,⟨q12xRead10,q12xRead14⟩,⟨⟨q12xRead9,⟨q12xRead10,q12xRead11⟩⟩,⟨q12xRead12,⟨q12xRead13,q12xRead14⟩⟩⟩⟩)⟩,⟨⟨q12xRead23,q12xRead24⟩,⟨q12xRead25,q12xRead26⟩,q12xRead27,q12xRead28,⟨packedWord(4,36,288231481463483214,0x7b841ae84c1016bba1c1016bba1),packedWord(4,37,288231488015026012,0x2a2658b69623be8170cd7afc7401)⟩,⟨packedWord(4,40,288232196284393434,0xd41a2bd30931bb854d78000000000018fce021c3),packedWord(4,40,288232196284996047,0xd41a3754fd31bb879661000000000018fce13f8b)⟩,⟨packedWord(4,40,288232409883910954,0xd2741f60ec2faa1cc70200000000000000000000),packedWord(4,40,288232409884663304,0xd2742bd9cd2faa1f347100000000000000000000)⟩⟩,⟨⟨packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0)⟩,⟨packedWord(4,36,288231292411401556,0xbd8e6b8e0bfe104887000000000),packedWord(4,35,288231380003337882,0x8bcdaad152c6541dce827b710e800000000),packedWord(4,36,288231338224973251,0x5319cb3ffaf8273abab2bc159ab000000000),packedWord(4,36,288231338224973252,0x5319cb3ffaf8273abab2bc159ab000000000)⟩,⟨packedWord(4,38,288231142554943578,0xf63e2717092acb4f1c600000000009bf6c4e12),packedWord(4,38,288231222761906001,0xcc46b3c544f46e4788f0000000000000000000),packedWord(4,38,288231184421201354,0xe2629c6a710fef424580000000000491b8699a),packedWord(4,38,288231184421201355,0xe2629c6a710fef424580000000000491b8699a)⟩,⟨packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0)⟩,⟨packedWord(4,36,288231413373336793,0xbb0bbb0ea6117db167279397504000000000),packedWord(4,35,288231439624102504,0xfc61f92e94cec79081eefdb86c000000000),packedWord(4,36,288231427360616264,0x9e89d47e55cd34c8f437ac53681000000000),packedWord(4,36,288231427360616265,0x9e89d47e55cd34c8f437ac53681000000000)⟩⟩,⟨packedWord(4,40,288232196284393434,0xd41a2bd30931bb854d78000000000018fce021c3),packedWord(4,40,288232409884663304,0xd2742bd9cd2faa1f347100000000000000000000),packedWord(4,40,288232303606515174,0xd5d96ec80330f76ebf2200000000000c6bb099ff),packedWord(4,40,288232303606515175,0xd5d96ec80330f76ebf2200000000000c6bb099ff)⟩,⟨packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0)⟩,⟨⟨packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0)⟩,⟨packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0)⟩,packedWord(4,0,288230376151711744,0x0),packedWord(4,0,288230376151711744,0x0)⟩⟩,(some ⟨⟨⟨q12xRead29,q12xRead30⟩,⟨q12xRead10,q12xRead14⟩,⟨⟨q12xRead9,⟨q12xRead10,q12xRead11⟩⟩,⟨q12xRead12,⟨q12xRead13,q12xRead14⟩⟩⟩,⟨q12xRead31,q12xRead32⟩,⟨packedWord(4,35,288231369374767000,0x1e830cb9efdbd5e70a800000000),packedWord(4,34,288231424107399435,0x9ff683d76aea91dd2b75f8adb800000000)⟩⟩,⟨packedWord(4,40,288232133112180975,0xd0929e574e324b82a2c700000000001894c859fc),packedWord(4,40,288232399689825139,0xeaa5c9490b3a6bbf7eb90b880116950000000000),packedWord(4,40,288232278119676527,0xd7f24e9166312369c9b9000000000008c91c2bd5),packedWord(4,40,288232278119676528,0xd7f24e9166312369c9b9000000000008c91c2bd5)⟩⟩)⟩
theorem q12xLeafValid : q12xLeaf.Valid 4 := ⟨⟨⟨q12xRead1Ok,q12xRead2Ok⟩,⟨q12xRead3Ok,q12xRead4Ok⟩,⟨q12xRead5Ok,q12xRead6Ok⟩,⟨q12xRead7Ok,q12xRead8Ok⟩,⟨⟨q12xRead9Ok,⟨q12xRead10Ok,q12xRead11Ok⟩⟩,⟨q12xRead12Ok,⟨q12xRead13Ok,q12xRead14Ok⟩⟩⟩,⟨q12xRead15Ok,q12xRead16Ok⟩,⟨q12xRead17Ok,q12xRead18Ok⟩⟩,⟨⟨q12xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q12xRead20Ok,⟨q12xRead21Ok,q12xRead22Ok⟩⟩,⟨q12xRead10Ok,q12xRead14Ok⟩,⟨⟨q12xRead9Ok,⟨q12xRead10Ok,q12xRead11Ok⟩⟩,⟨q12xRead12Ok,⟨q12xRead13Ok,q12xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q12xRead23Ok,q12xRead24Ok⟩,⟨q12xRead25Ok,q12xRead26Ok⟩,q12xRead27Ok,q12xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q12xRead29Ok,q12xRead30Ok⟩,⟨q12xRead10Ok,q12xRead14Ok⟩,⟨⟨q12xRead9Ok,⟨q12xRead10Ok,q12xRead11Ok⟩⟩,⟨q12xRead12Ok,⟨q12xRead13Ok,q12xRead14Ok⟩⟩⟩,⟨q12xRead31Ok,q12xRead32Ok⟩⟩)⟩
def q12xPay : BasicRead := ⟨⟨q12xRead33,q12xRead34⟩,⟨q12xRead35,q12xRead36⟩,(.left ⟨packedWord(4,38,288230589834618796,0x1ec27f48c7aa871367cab7cb2d0bd),packedWord(4,38,288230635369299649,0x2278e641b0cf42380726d64ae054a)⟩ ⟨⟨packedWord(4,36,288231450766744184,0xa0d738f91439c07f920000000001a1574ca4),packedWord(4,39,288231791422447385,0x913d26d5000c339db2d800000000013b2218c5c)⟩,⟨packedWord(4,37,288230927070632859,0x2471039e04afbf1cb354df8c3fa0000000000),packedWord(4,36,288231302399272818,0xc7adb1f042b63b2ace1b4db0dce000000000)⟩⟩ ⟨⟨packedWord(4,36,288231474386839508,0xb248d42716b05de0a200000000012c15eaf4),packedWord(4,41,288232336504700264,0x8f6941c56e015d1f3e5bc0000000000348fcc228e)⟩,⟨packedWord(4,38,288230616781188082,0x2970622632873cc5fc1934fdcc27d),packedWord(4,36,288231292861654865,0xcb835ca441b121790e18d9bc5a1000000000)⟩⟩ ⟨⟨packedWord(4,37,288231521106543291,0xa391663c5b5058b006c0bb9da8ee000000000),packedWord(4,40,288233021007546850,0x85dad7510d253bb2359900000000005ab3e11a1d)⟩,⟨packedWord(4,36,288230564002037392,0xb81bb9095d9f590d57c485c2cdd000000000),packedWord(4,36,288231269652932280,0xbf9bc5bce00000000021be97983123130661)⟩⟩),⟨packedWord(4,42,288236441778584050,0x24d1ba5cee695c9f8a065c0000000000),packedWord(4,42,288236441778584051,0x24d1ba5cee695c9f8a065c0000000000)⟩,⟨packedWord(4,47,288245554440975537,0x986cd39b6cde191fb49b4fcc0000000000002d8cfca4e5d),packedWord(4,47,288245554440975538,0x986cd39b6cde191fb49b4fcc0000000000002d8cfca4e5d)⟩⟩
theorem q12xPayValid : q12xPay.Valid 4 := ⟨⟨q12xRead33Ok,q12xRead34Ok⟩,⟨q12xRead35Ok,q12xRead36Ok⟩⟩
theorem q12xCheck : Mixed.Tiny.basic q12xLeaf 4 pMidTen .small q12xInput q12xPay = true := by decide +kernel
theorem q12xDone  : Solved pMidTen .small 1 4 q12xInput := Mixed.Tiny.basic_sound q12xLeafValid q12xPayValid q12xCheck
end FreeOrder.FullInfo.Packed.GenMidTenSmall
