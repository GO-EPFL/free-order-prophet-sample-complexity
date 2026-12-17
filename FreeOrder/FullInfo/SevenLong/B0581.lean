import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.AuxGrid.Page04
import FreeOrder.FullInfo.AuxGrid.Page05
import FreeOrder.FullInfo.AuxGrid.Page06
import FreeOrder.FullInfo.AuxGrid.Page07
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.MidSevenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSevenLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q581xRead1 : Source := (((Grid.page15872.discount.slice 256 1).append 1 (Grid.page17408.discount.slice 256 1)).append 2 (Grid.page16896.discount.slice 0 1))
private theorem q581xRead1Ok : q581xRead1.Valid 3 Sample.v :=
  (((Grid.verified15872.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified17408.1.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified16896.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q581xRead2 : Source := (((Grid.page16896.discount.slice 0 1).append 1 (Grid.page18432.discount.slice 0 1)).append 2 (Grid.page17408.discount.slice 256 1))
private theorem q581xRead2Ok : q581xRead2.Valid 3 Sample.v :=
  (((Grid.verified16896.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified18432.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified17408.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q581xRead3 : Source := (Grid.page0.discount.pull 3 0x24524a3)
private theorem q581xRead3Ok : q581xRead3.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x24524a3)
private def q581xRead4 : Source := (Grid.page0.discount.pull 3 0x24926a4)
private theorem q581xRead4Ok : q581xRead4.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x24926a4)
private def q581xRead5 : Source := ((Grid.page4608.discount.slice 431 1).append 1 (Grid.page5120.discount.pull 2 0xf87e))
private theorem q581xRead5Ok : q581xRead5.Valid 3 Sample.v :=
  ((Grid.verified4608.1.slice (i:=431) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.pullFull 2 0xf87e))
private def q581xRead6 : Source := ((Grid.page4608.discount.slice 432 1).append 1 (Grid.page5120.discount.pull 2 0xfa7f))
private theorem q581xRead6Ok : q581xRead6.Valid 3 Sample.v :=
  ((Grid.verified4608.1.slice (i:=432) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.pullFull 2 0xfa7f))
private def q581xRead7 : Source := (((Grid.page9216.discount.slice 444 1).append 1 (Grid.page12288.discount.slice 440 1)).append 2 (Grid.page8704.discount.slice 485 1))
private theorem q581xRead7Ok : q581xRead7.Valid 3 Sample.v :=
  (((Grid.verified9216.1.slice (i:=444) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.slice (i:=440) (m:=1) (by decide +kernel))).append (Grid.verified8704.1.slice (i:=485) (m:=1) (by decide +kernel)))
private def q581xRead8 : Source := (((Grid.page11264.discount.slice 235 1).append 1 (Grid.page14336.discount.slice 501 1)).append 2 (Grid.page11264.discount.slice 321 1))
private theorem q581xRead8Ok : q581xRead8.Valid 3 Sample.v :=
  (((Grid.verified11264.1.slice (i:=235) (m:=1) (by decide +kernel)).append (Grid.verified14336.1.slice (i:=501) (m:=1) (by decide +kernel))).append (Grid.verified11264.1.slice (i:=321) (m:=1) (by decide +kernel)))
private def q581xRead9 : Source := (((Grid.aux5376.phi.slice 20 1).append 1 (Grid.aux3584.phi.slice 10 1)).append 2 (Grid.aux5888.phi.slice 190 1))
private theorem q581xRead9Ok : q581xRead9.Valid 3 Sample.phi :=
  (((Grid.certified5376.phi.slice (i:=20) (m:=1) (by decide +kernel)).append (Grid.certified3584.phi.slice (i:=10) (m:=1) (by decide +kernel))).append (Grid.certified5888.phi.slice (i:=190) (m:=1) (by decide +kernel)))
private def q581xRead10 : Source := (((Grid.aux5376.dphi.slice 20 1).append 1 (Grid.aux3584.dphi.slice 10 1)).append 2 (Grid.aux5888.dphi.slice 190 1))
private theorem q581xRead10Ok : q581xRead10.Valid 3 Sample.dphi :=
  (((Grid.certified5376.dphi.slice (i:=20) (m:=1) (by decide +kernel)).append (Grid.certified3584.dphi.slice (i:=10) (m:=1) (by decide +kernel))).append (Grid.certified5888.dphi.slice (i:=190) (m:=1) (by decide +kernel)))
private def q581xRead11 : Source := (((Grid.aux5376.dphi.slice 21 1).append 1 (Grid.aux3584.dphi.slice 11 1)).append 2 (Grid.aux5888.dphi.slice 191 1))
private theorem q581xRead11Ok : q581xRead11.Valid 3 Sample.dphi :=
  (((Grid.certified5376.dphi.slice (i:=21) (m:=1) (by decide +kernel)).append (Grid.certified3584.dphi.slice (i:=11) (m:=1) (by decide +kernel))).append (Grid.certified5888.dphi.slice (i:=191) (m:=1) (by decide +kernel)))
private def q581xRead12 : Source := (((Grid.aux6400.phi.slice 67 1).append 1 (Grid.aux4864.phi.slice 71 1)).append 2 (Grid.aux7680.phi.slice 26 1))
private theorem q581xRead12Ok : q581xRead12.Valid 3 Sample.phi :=
  (((Grid.certified6400.phi.slice (i:=67) (m:=1) (by decide +kernel)).append (Grid.certified4864.phi.slice (i:=71) (m:=1) (by decide +kernel))).append (Grid.certified7680.phi.slice (i:=26) (m:=1) (by decide +kernel)))
private def q581xRead13 : Source := (((Grid.aux6400.dphi.slice 67 1).append 1 (Grid.aux4864.dphi.slice 71 1)).append 2 (Grid.aux7680.dphi.slice 26 1))
private theorem q581xRead13Ok : q581xRead13.Valid 3 Sample.dphi :=
  (((Grid.certified6400.dphi.slice (i:=67) (m:=1) (by decide +kernel)).append (Grid.certified4864.dphi.slice (i:=71) (m:=1) (by decide +kernel))).append (Grid.certified7680.dphi.slice (i:=26) (m:=1) (by decide +kernel)))
private def q581xRead14 : Source := (((Grid.aux6400.dphi.slice 68 1).append 1 (Grid.aux4864.dphi.slice 72 1)).append 2 (Grid.aux7680.dphi.slice 27 1))
private theorem q581xRead14Ok : q581xRead14.Valid 3 Sample.dphi :=
  (((Grid.certified6400.dphi.slice (i:=68) (m:=1) (by decide +kernel)).append (Grid.certified4864.dphi.slice (i:=72) (m:=1) (by decide +kernel))).append (Grid.certified7680.dphi.slice (i:=27) (m:=1) (by decide +kernel)))
private def q581xRead15 : Source := (((Grid.aux5376.sinc.slice 20 1).append 1 (Grid.aux3584.sinc.slice 10 1)).append 2 (Grid.aux5888.sinc.slice 190 1))
private theorem q581xRead15Ok : q581xRead15.Valid 3 Sample.sinc :=
  (((Grid.certified5376.sinc.slice (i:=20) (m:=1) (by decide +kernel)).append (Grid.certified3584.sinc.slice (i:=10) (m:=1) (by decide +kernel))).append (Grid.certified5888.sinc.slice (i:=190) (m:=1) (by decide +kernel)))
private def q581xRead16 : Source := (((Grid.aux6400.sinc.slice 68 1).append 1 (Grid.aux4864.sinc.slice 72 1)).append 2 (Grid.aux7680.sinc.slice 27 1))
private theorem q581xRead16Ok : q581xRead16.Valid 3 Sample.sinc :=
  (((Grid.certified6400.sinc.slice (i:=68) (m:=1) (by decide +kernel)).append (Grid.certified4864.sinc.slice (i:=72) (m:=1) (by decide +kernel))).append (Grid.certified7680.sinc.slice (i:=27) (m:=1) (by decide +kernel)))
private def q581xRead17 : Source := (((Grid.aux5376.th.slice 20 1).append 1 (Grid.aux3584.th.slice 10 1)).append 2 (Grid.aux5888.th.slice 190 1))
private theorem q581xRead17Ok : q581xRead17.Valid 3 Sample.th :=
  (((Grid.certified5376.th.slice (i:=20) (m:=1) (by decide +kernel)).append (Grid.certified3584.th.slice (i:=10) (m:=1) (by decide +kernel))).append (Grid.certified5888.th.slice (i:=190) (m:=1) (by decide +kernel)))
private def q581xRead18 : Source := (((Grid.aux6400.th.slice 68 1).append 1 (Grid.aux4864.th.slice 72 1)).append 2 (Grid.aux7680.th.slice 27 1))
private theorem q581xRead18Ok : q581xRead18.Valid 3 Sample.th :=
  (((Grid.certified6400.th.slice (i:=68) (m:=1) (by decide +kernel)).append (Grid.certified4864.th.slice (i:=72) (m:=1) (by decide +kernel))).append (Grid.certified7680.th.slice (i:=27) (m:=1) (by decide +kernel)))
private def q581xRead19 : Source := (((Grid.page16384.discount.slice 128 1).append 1 (Grid.page17920.discount.slice 128 1)).append 2 (Grid.page16896.discount.slice 384 1))
private theorem q581xRead19Ok : q581xRead19.Valid 3 Sample.v :=
  (((Grid.verified16384.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified17920.1.slice (i:=128) (m:=1) (by decide +kernel))).append (Grid.verified16896.1.slice (i:=384) (m:=1) (by decide +kernel)))
private def q581xRead20 : Source := (((Grid.page15872.price.slice 256 1).append 1 (Grid.page17408.price.slice 256 1)).append 2 (Grid.page16896.price.slice 0 1))
private theorem q581xRead20Ok : q581xRead20.Valid 3 Sample.U :=
  (((Grid.verified15872.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified17408.2.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified16896.2.slice (i:=0) (m:=1) (by decide +kernel)))
private def q581xRead21 : Source := (((Grid.page16896.price.slice 1 1).append 1 (Grid.page18432.price.slice 1 1)).append 2 (Grid.page17408.price.slice 257 1))
private theorem q581xRead21Ok : q581xRead21.Valid 3 Sample.U :=
  (((Grid.verified16896.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified18432.2.slice (i:=1) (m:=1) (by decide +kernel))).append (Grid.verified17408.2.slice (i:=257) (m:=1) (by decide +kernel)))
private def q581xRead22 : Source := (((Grid.page16384.price.slice 128 1).append 1 (Grid.page17920.price.slice 128 1)).append 2 (Grid.page16896.price.slice 384 1))
private theorem q581xRead22Ok : q581xRead22.Valid 3 Sample.U :=
  (((Grid.verified16384.2.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified17920.2.slice (i:=128) (m:=1) (by decide +kernel))).append (Grid.verified16896.2.slice (i:=384) (m:=1) (by decide +kernel)))
private def q581xRead23 : Source := (((Grid.page16384.price.slice 129 1).append 1 (Grid.page17920.price.slice 129 1)).append 2 (Grid.page16896.price.slice 385 1))
private theorem q581xRead23Ok : q581xRead23.Valid 3 Sample.U :=
  (((Grid.verified16384.2.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.verified17920.2.slice (i:=129) (m:=1) (by decide +kernel))).append (Grid.verified16896.2.slice (i:=385) (m:=1) (by decide +kernel)))
private def q581xRead24 : Source := (Grid.page512.discount.pull 3 0x30f232)
private theorem q581xRead24Ok : q581xRead24.Valid 3 Sample.v :=
  (Grid.verified512.1.pullFull 3 0x30f232)
private def q581xRead25 : Source := (Grid.page0.discount.pull 3 0x339b2d3)
private theorem q581xRead25Ok : q581xRead25.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x339b2d3)
private def q581xRead26 : Source := (((Grid.page5120.discount.slice 276 1).append 1 (Grid.page3584.discount.slice 10 1)).append 2 (Grid.page5632.discount.slice 446 1))
private theorem q581xRead26Ok : q581xRead26.Valid 3 Sample.v :=
  (((Grid.verified5120.1.slice (i:=276) (m:=1) (by decide +kernel)).append (Grid.verified3584.1.slice (i:=10) (m:=1) (by decide +kernel))).append (Grid.verified5632.1.slice (i:=446) (m:=1) (by decide +kernel)))
private def q581xRead27 : Source := (((Grid.page6144.discount.slice 323 1).append 1 (Grid.page4608.discount.slice 327 1)).append 2 (Grid.page7680.discount.slice 26 1))
private theorem q581xRead27Ok : q581xRead27.Valid 3 Sample.v :=
  (((Grid.verified6144.1.slice (i:=323) (m:=1) (by decide +kernel)).append (Grid.verified4608.1.slice (i:=327) (m:=1) (by decide +kernel))).append (Grid.verified7680.1.slice (i:=26) (m:=1) (by decide +kernel)))
private def q581xRead28 : Source := (((Grid.page5632.discount.slice 22 1).append 1 (Grid.page3584.discount.slice 378 1)).append 2 (Grid.page6144.discount.slice 156 1))
private theorem q581xRead28Ok : q581xRead28.Valid 3 Sample.v :=
  (((Grid.verified5632.1.slice (i:=22) (m:=1) (by decide +kernel)).append (Grid.verified3584.1.slice (i:=378) (m:=1) (by decide +kernel))).append (Grid.verified6144.1.slice (i:=156) (m:=1) (by decide +kernel)))
private def q581xRead29 : Source := (((Grid.page6656.discount.slice 173 1).append 1 (Grid.page5120.discount.slice 427 1)).append 2 (Grid.page7680.discount.slice 306 1))
private theorem q581xRead29Ok : q581xRead29.Valid 3 Sample.v :=
  (((Grid.verified6656.1.slice (i:=173) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.slice (i:=427) (m:=1) (by decide +kernel))).append (Grid.verified7680.1.slice (i:=306) (m:=1) (by decide +kernel)))
def q581xInput : Cubes := ⟨⟨⟨packedWord(3,39,288234705478746112,0xc0000000030000000000000000000),true⟩,⟨packedWord(3,39,288234911637176320,0xc0000000030000000000000000000),true⟩⟩,⟨⟨packedWord(3,34,288230452018014060,0x20c49ba5e),true⟩,⟨packedWord(3,34,288230460814107082,0x20c49ba5f),true⟩⟩,⟨⟨packedWord(3,44,288244359491485696,0x8c9d000000000000000000464e8000000),true⟩,⟨packedWord(3,44,288247580448522240,0x8c9d0000000000000000002edf0000000),true⟩⟩,⟨⟨packedWord(3,39,288230925907525632,0x20000000000000000000),true⟩,⟨packedWord(3,38,288231200785432576,0x8000000000000000000),true⟩⟩⟩
def q581xLeaf : LeafData := ⟨⟨⟨q581xRead1,q581xRead2⟩,⟨⟨packedWord(3,33,288230415074852864,0x2000000120000000),true⟩,⟨q581xRead3,q581xRead4⟩⟩,⟨⟨packedWord(3,36,288231728797974528,0xcd0000000cf0000000000000000),true⟩,⟨q581xRead5,q581xRead6⟩⟩,⟨packedWord(3,41,288243311582626750,0x4e3a47942ce71d23ca1660000000000),packedWord(3,41,288244655523501170,0x605e0df925702f06fc92a0000000000)⟩,⟨q581xRead7,q581xRead8⟩,⟨⟨q581xRead9,⟨q581xRead10,q581xRead11⟩⟩,⟨q581xRead12,⟨q581xRead13,q581xRead14⟩⟩⟩,⟨q581xRead15,q581xRead16⟩,⟨q581xRead17,q581xRead18⟩,⟨⟨packedWord(3,32,288231476448700421,0xb6deedfa00000000c0daae90),packedWord(3,34,288231477865179621,0x266c6e638000000001cc165f8a)⟩,⟨packedWord(3,40,288236390181505401,0x7d40aa7fe4da983c65930000000000),packedWord(3,40,288237229143507449,0xb652c3be4bf29a3e32810000000000)⟩,⟨packedWord(3,35,288230421148111186,0x2f12d594534ddf9299),packedWord(3,36,288230427277273703,0x839c8461430e8513b7)⟩,⟨packedWord(3,33,288231437239207600,0x56efd2ff86847addc00000000),true⟩,⟨packedWord(3,40,288233358547172358,0x825f518dcb0000000000242435ff17),true⟩⟩⟩,⟨⟨q581xRead19,none⟩,⟨⟨q581xRead20,q581xRead21⟩,⟨q581xRead22,q581xRead23⟩,q581xRead24,q581xRead25,⟨packedWord(3,33,288231488015024918,0x26791f7cc000000015479dfe5),packedWord(3,33,288231490596914689,0x2ea558b08000000019d0bb3d7)⟩,⟨packedWord(3,38,288232887857009689,0x12819de7a08e275fa48c000000000),packedWord(3,38,288232887858157233,0x12819f07d38e27686a08000000000)⟩,⟨packedWord(3,38,288232967341071061,0x110839f949824e74b710000000000),packedWord(3,38,288232967342292384,0x11083b0a74824e7cfb8c000000000)⟩⟩,⟨⟨packedWord(3,35,288230421148111186,0x2f12d594534ddf9299),packedWord(3,36,288230427277273703,0x839c8461430e8513b7),packedWord(3,35,288230424017281153,0x373f2dd33333a5b274),packedWord(3,35,288230424017281154,0x373f2dd33333a5b274)⟩,⟨packedWord(3,37,288230757722930870,0x3688ae01d8a6bd2f387),packedWord(3,38,288230818803295538,0x8525a5449876533fa74),packedWord(3,37,288230786896921450,0x3c4a01946490d8317d7),packedWord(3,37,288230786896921451,0x3c4a01946490d8317d7)⟩,⟨packedWord(3,35,288231360511562638,0x10b6ea922fe14bea07800000000),packedWord(3,35,288231378458645497,0xe5374b207514a8415000000000),packedWord(3,35,288231369824509847,0xf7c3862ab97157eab800000000),packedWord(3,35,288231369824509848,0xf7c3862ab97157eab800000000)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨packedWord(3,37,288231164352513999,0x383867f35246a6e8423),packedWord(3,37,288231229689235566,0x3328b72ae81ce03d48e),packedWord(3,37,288231197871011813,0x35d4998e66317d2cba1),packedWord(3,37,288231197871011814,0x35d4998e66317d2cba1)⟩⟩,⟨packedWord(3,38,288232887857009689,0x12819de7a08e275fa48c000000000),packedWord(3,38,288232967342292384,0x11083b0a74824e7cfb8c000000000),packedWord(3,38,288232928381136017,0x11c5f3af0b883e776f30000000000),packedWord(3,38,288232928381136018,0x11c5f3af0b883e776f30000000000)⟩,⟨packedWord(3,42,288233159980207443,0x8f3281d832c3aa7fa2a53),packedWord(3,42,288234191490062803,0xe6e9ecb5738253bfa4cc4),packedWord(3,42,288233628545082919,0xb48bb9e4f2832e3bfa9a4),packedWord(3,42,288233628545082920,0xb48bb9e4f2832e3bfa9a4)⟩,⟨⟨packedWord(3,41,288243311582626750,0x4e3a47942ce71d23ca1660000000000),packedWord(3,41,288244655523501170,0x605e0df925702f06fc92a0000000000),packedWord(3,41,288243950369338738,0x5696c05058ab4b60282c40000000000),packedWord(3,41,288243950369338739,0x5696c05058ab4b60282c40000000000)⟩,⟨packedWord(3,41,288231475663339520,0x620a46f354c00000000000000000000),packedWord(3,42,288231475663339520,0x27853e319d3000000000000000000000),packedWord(3,41,288231475663339520,0x7d50701989c00000000000000000000),packedWord(3,41,288231475663339520,0x7d5070198a000000000000000000000)⟩,packedWord(3,42,288233159980207443,0x8f3281d832c3aa7fa2a53),packedWord(3,42,288234191490062803,0xe6e9ecb5738253bfa4cc4)⟩⟩,none⟩
theorem q581xLeafValid : q581xLeaf.Valid 3 := ⟨⟨⟨q581xRead1Ok,q581xRead2Ok⟩,⟨q581xRead3Ok,q581xRead4Ok⟩,⟨q581xRead5Ok,q581xRead6Ok⟩,⟨q581xRead7Ok,q581xRead8Ok⟩,⟨⟨q581xRead9Ok,⟨q581xRead10Ok,q581xRead11Ok⟩⟩,⟨q581xRead12Ok,⟨q581xRead13Ok,q581xRead14Ok⟩⟩⟩,⟨q581xRead15Ok,q581xRead16Ok⟩,⟨q581xRead17Ok,q581xRead18Ok⟩⟩,⟨⟨q581xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q581xRead20Ok,q581xRead21Ok⟩,⟨q581xRead22Ok,q581xRead23Ok⟩,q581xRead24Ok,q581xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
def q581xPay : BasicRead := ⟨⟨q581xRead26,q581xRead27⟩,⟨q581xRead28,q581xRead29⟩,(.left ⟨packedWord(3,37,288230688008524346,0x5e515fe5d000000000186fb5c860),packedWord(3,38,288230746515346252,0x296b82dd6b00000000021a60cf44f)⟩ ⟨⟨packedWord(3,39,288231478542773943,0x22060290208774d05f37),packedWord(3,40,288231514858812414,0xc724f22ecd16dd5421ee)⟩,⟨packedWord(3,39,288230734527759515,0x1a97f684bd000000000056da2cad39),packedWord(3,38,288231101326848358,0x29759370e7000000000226adef711)⟩⟩ ⟨⟨packedWord(3,38,288231536698836306,0xe8ef87219877b63a31b),packedWord(3,41,288231662879795452,0x384232063e6272b75dd36)⟩,⟨packedWord(3,40,288230537378128032,0x8574df171100000000006a781161fe),packedWord(3,38,288231093969024773,0x24e1d3c7390000000001d8a33e6f0)⟩⟩ ⟨⟨packedWord(3,38,288231645573275164,0x8d8cdd081831e7167b8),packedWord(3,41,288231888014616984,0x31b4cf6e2ae2fd99b818b)⟩,⟨packedWord(3,39,288230537378128032,0x1b073045ff4000000000509af63178),packedWord(3,37,288231089065541239,0x69cf6783900000000014b814fae5)⟩⟩),⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩,⟨packedWord(3,0,288230376151711744,0x0),packedWord(3,0,288230376151711744,0x0)⟩⟩
theorem q581xPayValid : q581xPay.Valid 3 := ⟨⟨q581xRead26Ok,q581xRead27Ok⟩,⟨q581xRead28Ok,q581xRead29Ok⟩⟩
theorem q581xCheck : Mixed.ExactPayment.basic q581xLeaf 3 pMidSeven .long q581xInput q581xPay = true := by decide +kernel
theorem q581xDone  : Solved pMidSeven .long 1 3 q581xInput := Mixed.ExactPayment.basic_sound q581xLeafValid q581xPayValid q581xCheck
end FreeOrder.FullInfo.Packed.GenSevenLong
