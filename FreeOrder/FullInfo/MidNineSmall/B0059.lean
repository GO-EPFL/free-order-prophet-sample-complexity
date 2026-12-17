import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.MidNinePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidNineSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q59xRead1 : Source := (Grid.page9216.discount.pull 6 0x18060180c120)
private theorem q59xRead1Ok : q59xRead1.Valid 6 Sample.v :=
  (Grid.verified9216.1.pullFull 6 0x18060180c120)
private def q59xRead2 : Source := (Grid.page9216.discount.pull 6 0xc1e0903018180)
private theorem q59xRead2Ok : q59xRead2.Valid 6 Sample.v :=
  (Grid.verified9216.1.pullFull 6 0xc1e0903018180)
private def q59xRead3 : Source := (Grid.page0.discount.pull 6 0x1e6d07abd1e8cf)
private theorem q59xRead3Ok : q59xRead3.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x1e6d07abd1e8cf)
private def q59xRead4 : Source := (Grid.page0.discount.pull 6 0x1e8d17b3d5ead0)
private theorem q59xRead4Ok : q59xRead4.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x1e8d17b3d5ead0)
private def q59xRead5 : Source := (((Grid.page4096.discount.slice 41 1).append 1 (Grid.page3584.discount.pull 3 0x4ae4b25)).append 4 ((Grid.page4096.discount.slice 47 1).append 1 (Grid.page3584.discount.slice 286 1)))
private theorem q59xRead5Ok : q59xRead5.Valid 6 Sample.v :=
  (((Grid.verified4096.1.slice (i:=41) (m:=1) (by decide +kernel)).append (Grid.verified3584.1.pullFull 3 0x4ae4b25)).append ((Grid.verified4096.1.slice (i:=47) (m:=1) (by decide +kernel)).append (Grid.verified3584.1.slice (i:=286) (m:=1) (by decide +kernel))))
private def q59xRead6 : Source := (((Grid.page4096.discount.slice 42 1).append 1 (Grid.page3584.discount.pull 3 0x4b24d26)).append 4 ((Grid.page4096.discount.slice 48 1).append 1 (Grid.page3584.discount.slice 287 1)))
private theorem q59xRead6Ok : q59xRead6.Valid 6 Sample.v :=
  (((Grid.verified4096.1.slice (i:=42) (m:=1) (by decide +kernel)).append (Grid.verified3584.1.pullFull 3 0x4b24d26)).append ((Grid.verified4096.1.slice (i:=48) (m:=1) (by decide +kernel)).append (Grid.verified3584.1.slice (i:=287) (m:=1) (by decide +kernel))))
private def q59xRead7 : Source := ((Grid.page8704.discount.pull 5 0x188410885d28).append 5 (Grid.page8192.discount.slice 473 1))
private theorem q59xRead7Ok : q59xRead7.Valid 6 Sample.v :=
  ((Grid.verified8704.1.pullFull 5 0x188410885d28).append (Grid.verified8192.1.slice (i:=473) (m:=1) (by decide +kernel)))
private def q59xRead8 : Source := (((Grid.page8704.discount.pull 4 0x99349b9d6).append 4 (Grid.page9216.discount.slice 63 1)).append 5 (Grid.page8704.discount.slice 144 1))
private theorem q59xRead8Ok : q59xRead8.Valid 6 Sample.v :=
  (((Grid.verified8704.1.pullFull 4 0x99349b9d6).append (Grid.verified9216.1.slice (i:=63) (m:=1) (by decide +kernel))).append (Grid.verified8704.1.slice (i:=144) (m:=1) (by decide +kernel)))
private def q59xRead9 : Source := (Grid.aux256.phi.pull 6 0x19ea076bb5c6a9)
private theorem q59xRead9Ok : q59xRead9.Valid 6 Sample.phi :=
  (Grid.certified256.phi.short 6 0x19ea076bb5c6a9 (by decide +kernel))
private def q59xRead10 : Source := (Grid.aux256.dphi.pull 6 0x19ea076bb5c6a9)
private theorem q59xRead10Ok : q59xRead10.Valid 6 Sample.dphi :=
  (Grid.certified256.dphi.short 6 0x19ea076bb5c6a9 (by decide +kernel))
private def q59xRead11 : Source := (Grid.aux256.dphi.pull 6 0x1a0a1773b9c8aa)
private theorem q59xRead11Ok : q59xRead11.Valid 6 Sample.dphi :=
  (Grid.certified256.dphi.short 6 0x1a0a1773b9c8aa (by decide +kernel))
private def q59xRead12 : Source := (((Grid.aux256.phi.slice 247 1).append 1 (Grid.aux512.phi.pull 3 0xf47a31)).append 4 ((Grid.aux256.phi.slice 247 1).append 1 (Grid.aux512.phi.slice 38 1)))
private theorem q59xRead12Ok : q59xRead12.Valid 6 Sample.phi :=
  (((Grid.certified256.phi.slice (i:=247) (m:=1) (by decide +kernel)).append (Grid.certified512.phi.short 3 0xf47a31 (by decide +kernel))).append ((Grid.certified256.phi.slice (i:=247) (m:=1) (by decide +kernel)).append (Grid.certified512.phi.slice (i:=38) (m:=1) (by decide +kernel))))
private def q59xRead13 : Source := (((Grid.aux256.dphi.slice 247 1).append 1 (Grid.aux512.dphi.pull 3 0xf47a31)).append 4 ((Grid.aux256.dphi.slice 247 1).append 1 (Grid.aux512.dphi.slice 38 1)))
private theorem q59xRead13Ok : q59xRead13.Valid 6 Sample.dphi :=
  (((Grid.certified256.dphi.slice (i:=247) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 3 0xf47a31 (by decide +kernel))).append ((Grid.certified256.dphi.slice (i:=247) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=38) (m:=1) (by decide +kernel))))
private def q59xRead14 : Source := (((Grid.aux256.dphi.slice 248 1).append 1 (Grid.aux512.dphi.pull 3 0xf87c32)).append 4 ((Grid.aux256.dphi.slice 248 1).append 1 (Grid.aux512.dphi.slice 39 1)))
private theorem q59xRead14Ok : q59xRead14.Valid 6 Sample.dphi :=
  (((Grid.certified256.dphi.slice (i:=248) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 3 0xf87c32 (by decide +kernel))).append ((Grid.certified256.dphi.slice (i:=248) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=39) (m:=1) (by decide +kernel))))
private def q59xRead15 : Source := (Grid.aux256.sinc.pull 6 0x19ea076bb5c6a9)
private theorem q59xRead15Ok : q59xRead15.Valid 6 Sample.sinc :=
  (Grid.certified256.sinc.short 6 0x19ea076bb5c6a9 (by decide +kernel))
private def q59xRead16 : Source := (((Grid.aux256.sinc.slice 248 1).append 1 (Grid.aux512.sinc.pull 3 0xf87c32)).append 4 ((Grid.aux256.sinc.slice 248 1).append 1 (Grid.aux512.sinc.slice 39 1)))
private theorem q59xRead16Ok : q59xRead16.Valid 6 Sample.sinc :=
  (((Grid.certified256.sinc.slice (i:=248) (m:=1) (by decide +kernel)).append (Grid.certified512.sinc.short 3 0xf87c32 (by decide +kernel))).append ((Grid.certified256.sinc.slice (i:=248) (m:=1) (by decide +kernel)).append (Grid.certified512.sinc.slice (i:=39) (m:=1) (by decide +kernel))))
private def q59xRead17 : Source := (Grid.aux256.th.pull 6 0x19ea076bb5c6a9)
private theorem q59xRead17Ok : q59xRead17.Valid 6 Sample.th :=
  (Grid.certified256.th.short 6 0x19ea076bb5c6a9 (by decide +kernel))
private def q59xRead18 : Source := (((Grid.aux256.th.slice 248 1).append 1 (Grid.aux512.th.pull 3 0xf87c32)).append 4 ((Grid.aux256.th.slice 248 1).append 1 (Grid.aux512.th.slice 39 1)))
private theorem q59xRead18Ok : q59xRead18.Valid 6 Sample.th :=
  (((Grid.certified256.th.slice (i:=248) (m:=1) (by decide +kernel)).append (Grid.certified512.th.short 3 0xf87c32 (by decide +kernel))).append ((Grid.certified256.th.slice (i:=248) (m:=1) (by decide +kernel)).append (Grid.certified512.th.slice (i:=39) (m:=1) (by decide +kernel))))
private def q59xRead19 : Source := (Grid.page9216.discount.pull 6 0x61b0782412150)
private theorem q59xRead19Ok : q59xRead19.Valid 6 Sample.v :=
  (Grid.verified9216.1.pullFull 6 0x61b0782412150)
private def q59xRead20 : Source := (((Grid.aux256.phi.slice 208 1).append 1 (Grid.aux512.phi.pull 3 0x542a0a)).append 4 (Grid.aux256.phi.pull 2 0x1f4cb))
private theorem q59xRead20Ok : q59xRead20.Valid 6 Sample.phi :=
  (((Grid.certified256.phi.slice (i:=208) (m:=1) (by decide +kernel)).append (Grid.certified512.phi.short 3 0x542a0a (by decide +kernel))).append (Grid.certified256.phi.short 2 0x1f4cb (by decide +kernel)))
private def q59xRead21 : Source := (((Grid.aux256.dphi.slice 208 1).append 1 (Grid.aux512.dphi.pull 3 0x542a0a)).append 4 (Grid.aux256.dphi.pull 2 0x1f4cb))
private theorem q59xRead21Ok : q59xRead21.Valid 6 Sample.dphi :=
  (((Grid.certified256.dphi.slice (i:=208) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 3 0x542a0a (by decide +kernel))).append (Grid.certified256.dphi.short 2 0x1f4cb (by decide +kernel)))
private def q59xRead22 : Source := (((Grid.aux256.dphi.slice 209 1).append 1 (Grid.aux512.dphi.pull 3 0x582c0b)).append 4 (Grid.aux256.dphi.pull 2 0x1f6cc))
private theorem q59xRead22Ok : q59xRead22.Valid 6 Sample.dphi :=
  (((Grid.certified256.dphi.slice (i:=209) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.short 3 0x582c0b (by decide +kernel))).append (Grid.certified256.dphi.short 2 0x1f6cc (by decide +kernel)))
private def q59xRead23 : Source := (Grid.page9216.price.pull 6 0x18060180c120)
private theorem q59xRead23Ok : q59xRead23.Valid 6 Sample.U :=
  (Grid.verified9216.2.pullFull 6 0x18060180c120)
private def q59xRead24 : Source := (Grid.page9216.price.pull 6 0xc3e190b058381)
private theorem q59xRead24Ok : q59xRead24.Valid 6 Sample.U :=
  (Grid.verified9216.2.pullFull 6 0xc3e190b058381)
private def q59xRead25 : Source := (Grid.page9216.price.pull 6 0x61b0782412150)
private theorem q59xRead25Ok : q59xRead25.Valid 6 Sample.U :=
  (Grid.verified9216.2.pullFull 6 0x61b0782412150)
private def q59xRead26 : Source := (Grid.page9216.price.pull 6 0x63b178a452351)
private theorem q59xRead26Ok : q59xRead26.Valid 6 Sample.U :=
  (Grid.verified9216.2.pullFull 6 0x63b178a452351)
private def q59xRead27 : Source := (Grid.page0.discount.pull 6 0x395ace7f33859a)
private theorem q59xRead27Ok : q59xRead27.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x395ace7f33859a)
private def q59xRead28 : Source := (Grid.page0.discount.pull 6 0x1fce77fbf9f2dc)
private theorem q59xRead28Ok : q59xRead28.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x1fce77fbf9f2dc)
private def q59xRead29 : Source := (Grid.page0.discount.pull 6 0x39fa0f6fb7c7a9)
private theorem q59xRead29Ok : q59xRead29.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x39fa0f6fb7c7a9)
private def q59xRead30 : Source := (((Grid.page0.discount.slice 503 1).append 1 (Grid.page512.discount.pull 3 0xf47a31)).append 4 ((Grid.page0.discount.slice 503 1).append 1 (Grid.page512.discount.slice 38 1)))
private theorem q59xRead30Ok : q59xRead30.Valid 6 Sample.v :=
  (((Grid.verified0.1.slice (i:=503) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 3 0xf47a31)).append ((Grid.verified0.1.slice (i:=503) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=38) (m:=1) (by decide +kernel))))
private def q59xRead31 : Source := (Grid.page512.discount.pull 6 0x36164e7f336f55)
private theorem q59xRead31Ok : q59xRead31.Valid 6 Sample.v :=
  (Grid.verified512.1.pullFull 6 0x36164e7f336f55)
private def q59xRead32 : Source := (Grid.page512.discount.pull 6 0x29d05b95beb8fa)
private theorem q59xRead32Ok : q59xRead32.Valid 6 Sample.v :=
  (Grid.verified512.1.pullFull 6 0x29d05b95beb8fa)
private def q59xRead33 : Source := (((Grid.page512.discount.slice 431 1).append 1 (Grid.page1024.discount.pull 3 0xb45213)).append 4 ((Grid.page512.discount.slice 452 1).append 1 (Grid.page1024.discount.slice 18 1)))
private theorem q59xRead33Ok : q59xRead33.Valid 6 Sample.v :=
  (((Grid.verified512.1.slice (i:=431) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.pullFull 3 0xb45213)).append ((Grid.verified512.1.slice (i:=452) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=18) (m:=1) (by decide +kernel))))
private def q59xRead34 : Source := (((Grid.page0.discount.slice 464 1).append 1 (Grid.page512.discount.pull 3 0x542a0a)).append 4 (Grid.page0.discount.pull 2 0x3f5cb))
private theorem q59xRead34Ok : q59xRead34.Valid 6 Sample.v :=
  (((Grid.verified0.1.slice (i:=464) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 3 0x542a0a)).append (Grid.verified0.1.pullFull 2 0x3f5cb))
private def q59xRead35 : Source := (Grid.page8704.discount.pull 6 0x6be46d1e90b7f)
private theorem q59xRead35Ok : q59xRead35.Valid 6 Sample.v :=
  (Grid.verified8704.1.pullFull 6 0x6be46d1e90b7f)
def q59xInput : Cubes := ⟨⟨⟨packedWord(6,37,288232850052874240,0x18000000006000000001800000000c00000001200000000),true⟩,⟨packedWord(6,37,288232875822678016,0x18000000006000000001800000000c00000001200000000),true⟩⟩,⟨⟨packedWord(6,35,288230492699944288,0x22d0e56040000000008b439581116872b0222d0e5604000000000),true⟩,⟨packedWord(6,35,288230511391641960,0x22d0e56048000000008b439581316872b0262d0e5604800000000),true⟩⟩,⟨⟨packedWord(6,36,288231387117986962,0xa4edb6db7f76492492f76492492a4edb6db7f76492492),true⟩,⟨packedWord(6,36,288231431390663241,0xa4edb6db7a4edb6db7a4edb6db75276db6dba4edb6db7),true⟩⟩,⟨⟨packedWord(6,36,288230991050281748,0x96f7d6d7e96f7d6d7e000000000000000000000000000000000000),true⟩,⟨packedWord(6,35,288231031575478418,0x39c6a6f575300d9b8c00000000000000000000000000000000000),true⟩⟩⟩
def q59xLeaf : LeafData := ⟨⟨⟨q59xRead1,q59xRead2⟩,⟨⟨packedWord(6,34,288230431717851136,0x900000000100000009800000025000000094000000000000000),true⟩,⟨q59xRead3,q59xRead4⟩⟩,⟨⟨packedWord(6,37,288231414996926464,0x111000000006800000001c00000000e00000010b0000000),true⟩,⟨q59xRead5,q59xRead6⟩⟩,⟨packedWord(6,40,288238229806195839,0xfcbab8f06e000000000000000000000000000000fcbab8f06e),packedWord(6,41,288239315270636782,0x14dcb248f6300000000000000000000000000000014dcb248f63)⟩,⟨q59xRead7,q59xRead8⟩,⟨⟨q59xRead9,⟨q59xRead10,q59xRead11⟩⟩,⟨q59xRead12,⟨q59xRead13,q59xRead14⟩⟩⟩,⟨q59xRead15,q59xRead16⟩,⟨q59xRead17,q59xRead18⟩,⟨⟨packedWord(6,32,288231487634964835,0xa9310ebe00000000656491b68d03724b88bc974425df61ee),packedWord(6,32,288231488768022180,0xb9703ef1000000006be22aa997274f5991d6c2e925f44a3c)⟩,⟨packedWord(6,39,288233982636219532,0x7a945a727407cf138c1406cf0902ec0fc1403157837783cdb),packedWord(6,40,288234500493484686,0xa12268e8760420b365cf01b3094ed501f5e4e5609e41069905)⟩,⟨packedWord(6,36,288231475663339520,0xabd921a0500000000000000000000000000054289cbec000000000),packedWord(6,37,288231498254502893,0x2252d9103a57b084e190000000000000000000af6109c32000000000)⟩,⟨packedWord(6,34,288231412785559785,0x903d8eee214dda30000000000141f1d030469a135633238525),true⟩,⟨packedWord(6,34,288231137405174940,0x3b2ceac6deab121be3aac486f875d32a587b1f00a95),true⟩⟩⟩,⟨⟨q59xRead19,(some ⟨⟨q59xRead20,⟨q59xRead21,q59xRead22⟩⟩,⟨q59xRead10,q59xRead14⟩,⟨⟨q59xRead9,⟨q59xRead10,q59xRead11⟩⟩,⟨q59xRead12,⟨q59xRead13,q59xRead14⟩⟩⟩⟩)⟩,⟨⟨q59xRead23,q59xRead24⟩,⟨q59xRead25,q59xRead26⟩,q59xRead27,q59xRead28,⟨packedWord(6,34,288231589397902069,0xb9b0872c0000000005a31f04ba2507dca18941f7284b1d3d775),packedWord(6,34,288231592381358624,0xbf14a28a4000000005ccd0186234ee469f8d3b91a7cb6f3ea2d)⟩,⟨packedWord(6,36,288231983538863794,0xc3c961c2b619d2801f30bb927ff30bb927ff92a2830d5),packedWord(6,36,288231983539333768,0xc3c96962e619d2bc7730bb945ff30bb945ff92a288bd8)⟩,⟨packedWord(6,36,288231996620486220,0xc453ebfb761e6f0b8b30e19598330e195983930dcf83c),packedWord(6,36,288231996620963874,0xc453f3b0e61e6f488e30e1977db30e1977db930dd5440)⟩⟩,⟨⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩,⟨packedWord(6,34,288231340635595757,0x476bd34cb66401be700000000000000000239f40f0366401be7),packedWord(6,34,288231357399740197,0x6196af56be596fd0c000000000000000002062ac27f7296dfba),packedWord(6,34,288231349019098700,0x556602c53a983def100000000000000000220a013476c8326ee),packedWord(6,34,288231349019098701,0x556602c53a983def100000000000000000220a013476c8326ee)⟩,⟨packedWord(6,35,288231049708896131,0x5a1d49c2e5aa2fcad05ae33bb08b5c6776143c8bee3f),packedWord(6,35,288231055808273555,0x59951208a5a1fdffae5a62bdb5cb4c57b6bc3647adf0),packedWord(6,35,288231052762708077,0x59d9d13d25a6215ffe5aa3a6790b5474cf2439719067),packedWord(6,35,288231052762708078,0x59d9d13d25a6215ffe5aa3a6790b5474cf2439719067)⟩,⟨packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0),packedWord(6,0,288230376151711744,0x0)⟩,⟨packedWord(6,33,288231373027358127,0xc28430177aff4bb24061bb36000000000dfc16b74ff158fda),packedWord(6,33,288231377029055045,0x1a7114d7dd5860dc53e1d5c36800000000dc5294f6f614e08f),packedWord(6,33,288231375041368976,0x135957243a89a33c63f3e44f6000000000de0a0666fa9018ec),packedWord(6,33,288231375041368977,0x135957243a89a33c63f3e44f6000000000de0a0666fa9018ec)⟩⟩,⟨packedWord(6,36,288231983538863794,0xc3c961c2b619d2801f30bb927ff30bb927ff92a2830d5),packedWord(6,36,288231996620963874,0xc453f3b0e61e6f488e30e1977db30e1977db930dd5440),packedWord(6,36,288231990074783470,0xc40fcb8fe61c29da0330cedc63530cedc63592d904016),packedWord(6,36,288231990074783471,0xc40fcb8fe61c29da0330cedc63530cedc63592d904016)⟩,⟨packedWord(6,40,288241055412043023,0x2c4deab5d3b51f429def3af6f50952000000000033169045737753e1850e),packedWord(6,40,288241533289240459,0x6a8309c9a9f7b0bf09033d9a6dcffb0000000000367e703d4f7caad7c64b),packedWord(6,40,288241291171434194,0x4a1c38f15ad52162ff3a3c443305e1000000000034c20ac82479f6448f6f),packedWord(6,40,288241291171434195,0x4a1c38f15ad52162ff3a3c443305e1000000000034c20ac82479f6448f6f)⟩,⟨⟨packedWord(6,40,288238229806195839,0xfcbab8f06e000000000000000000000000000000fcbab8f06e),packedWord(6,41,288239315270636782,0x14dcb248f6300000000000000000000000000000014dcb248f63),packedWord(6,41,288238737456865965,0x1210a304b8a0000000000000000000000000000001210a304b8a),packedWord(6,41,288238737456865966,0x1210a304b8a0000000000000000000000000000001210a304b8a)⟩,⟨packedWord(6,0,288231475663339520,0x0),packedWord(6,0,288231475663339520,0x0),packedWord(6,0,288231475663339520,0x0),packedWord(6,0,288231475663339520,0x0)⟩,packedWord(6,40,288241055412043023,0x2c4deab5d3b51f429def3af6f50952000000000033169045737753e1850e),packedWord(6,40,288241533289240459,0x6a8309c9a9f7b0bf09033d9a6dcffb0000000000367e703d4f7caad7c64b)⟩⟩,none⟩
theorem q59xLeafValid : q59xLeaf.Valid 6 := ⟨⟨⟨q59xRead1Ok,q59xRead2Ok⟩,⟨q59xRead3Ok,q59xRead4Ok⟩,⟨q59xRead5Ok,q59xRead6Ok⟩,⟨q59xRead7Ok,q59xRead8Ok⟩,⟨⟨q59xRead9Ok,⟨q59xRead10Ok,q59xRead11Ok⟩⟩,⟨q59xRead12Ok,⟨q59xRead13Ok,q59xRead14Ok⟩⟩⟩,⟨q59xRead15Ok,q59xRead16Ok⟩,⟨q59xRead17Ok,q59xRead18Ok⟩⟩,⟨⟨q59xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q59xRead20Ok,⟨q59xRead21Ok,q59xRead22Ok⟩⟩,⟨q59xRead10Ok,q59xRead14Ok⟩,⟨⟨q59xRead9Ok,⟨q59xRead10Ok,q59xRead11Ok⟩⟩,⟨q59xRead12Ok,⟨q59xRead13Ok,q59xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q59xRead23Ok,q59xRead24Ok⟩,⟨q59xRead25Ok,q59xRead26Ok⟩,q59xRead27Ok,q59xRead28Ok⟩⟩,(by intro t ht; cases ht)⟩
def q59xPay : RefinedRead := ⟨⟨q59xRead29,q59xRead30⟩,⟨q59xRead31,⟨q59xRead32,q59xRead33⟩,⟨q59xRead32,q59xRead33⟩⟩,⟨q59xRead34,⟨q59xRead29,q59xRead30⟩,⟨q59xRead29,q59xRead30⟩⟩,(.left ⟨q59xRead35,⟨q59xRead7,q59xRead8⟩,⟨q59xRead7,q59xRead8⟩⟩ ⟨packedWord(6,35,288230917692222391,0x3ed4eec4b000000000995c6ea4da606ee54333625d251d2b86077),packedWord(6,36,288230931534345547,0x847f961730000000004e83f1a356cdd09b3e692afbeae1c1f6854f),packedWord(6,36,288230924471211594,0x80fd51c3e0000000004dadf4f236b3fe02d067de136e61cc2afcb5),packedWord(6,36,288230924471211595,0x80fd51c3e0000000004dadf4f236b3fe02d067de136e61cc2afcb5)⟩ ⟨⟨packedWord(6,36,288231730061874116,0x48fb8daeaee1650304460ede12f44fba0ddf0000000004cb3fecae),packedWord(6,36,288231816143286113,0x6ce9f759df4a71478454d89cd1453c43c0ce0000000005c4ac4f55),packedWord(6,36,288231771776475943,0x59e2567a5f164c1d444d10b4c404bfca7cf80000000005417a7969),packedWord(6,36,288231771776475944,0x59e2567a5f164c1d444d10b4c404bfca7cf80000000005417a7969)⟩,⟨packedWord(6,35,288230869240382218,0xf15dab6100000000091ac1dd08edb01db9bce427b8bdb7fb6c24),packedWord(6,36,288230941432022350,0x4ac986815000000000615fe9d3e5442f1d138ea0d75d47378699c4),packedWord(6,36,288230902874096440,0x3181ab73700000000053ceaa01546743a6878365cbc366651bd7ec),packedWord(6,36,288230902874096441,0x3181ab73700000000053ceaa01546743a6878365cbc366651bd7ec)⟩⟩ ⟨⟨packedWord(6,36,288231809989977860,0x264b1c905ed0234b72429a6831c307309c81000000000647e38faf),packedWord(6,36,288231883747501019,0x2e698b017df332ab3646fcf14192f903934900000000071e0da319),packedWord(6,36,288231845943991150,0x2a2c9c539e6912a16244ba9724d300eeb8a70000000006aea21b51),packedWord(6,36,288231845943991151,0x2a2c9c539e6912a16244ba9724d300eeb8a70000000006aea21b51)⟩,⟨packedWord(6,35,288230845795030128,0x1627cd01d8000000008035e3c1af39b165433b37bc17c2d35a0b6),packedWord(6,36,288230897278115039,0x51712388c0000000005b418e75255ba530b68532fea9d61abf3811),packedWord(6,35,288230870198972143,0x1e7f4065300000000098dd526cd20bc643d3a8432d7050cdaafa9),packedWord(6,35,288230870198972144,0x1e7f4065300000000098dd526cd20bc643d3a8432d7050cdaafa9)⟩⟩ ⟨⟨packedWord(6,36,288231850506773280,0xa5f214dcd84aaeb8d3a24e923f1cd9d103d0000000006e440cf5d),packedWord(6,36,288231905214698655,0xce62cc80cd64dca6f3c59773df1b6d827390000000007701a98f9),packedWord(6,36,288231877362477474,0xb97cde1ad318b15dd3b39efe6a1c2c9ef0b000000000728399f8e),packedWord(6,36,288231877362477475,0xb97cde1ad318b15dd3b39efe6a1c2c9ef0b000000000728399f8e)⟩,⟨packedWord(6,35,288230839778260987,0x1931e374b00000000078dd177daf49affe6af709c3c838ec2f84c),packedWord(6,35,288230879525480873,0x2790b1287000000000a163ea4e940dd7b387a543bfaa4ef1f255f),packedWord(6,35,288230858834993490,0x1fceadcf08000000008ba4cbd8517fc0ea0b483d7790c31b76cd4),packedWord(6,35,288230858834993491,0x1fceadcf08000000008ba4cbd8517fc0ea0b483d7790c31b76cd4)⟩⟩),⟨⟨packedWord(6,40,288238792385081552,0x4c9909f926fc5de50ba8000000000000000000002582b0279bfc5de50ba8),packedWord(6,41,288240059735009316,0x116bcb30e2d87f475cbf1000000000000000000000590281c62d544bf42116),packedWord(6,41,288239384161315699,0xd267fb5ea53acc57c7df0000000000000000000005189c2058b239ec7411b),packedWord(6,41,288239384161315700,0xd267fb5ea53acc57c7df0000000000000000000005189c2058b239ec7411b)⟩,⟨packedWord(6,40,288240808027247283,0xeeb88b084b74903d73ae3999486a5c3999486a5cb0ed29ef6a),packedWord(6,40,288241055412530747,0xf461ca14637753e2073e3af6f549b83af6f549b8b51f436487),packedWord(6,40,288240930995133155,0xf188eba0f975effd034a3a471898e13a471898e1b303111848),packedWord(6,40,288240930995133156,0xf188eba0f975effd034a3a471898e13a471898e1b303111848)⟩⟩⟩
theorem q59xPayValid : q59xPay.Valid 6 := ⟨⟨q59xRead29Ok,q59xRead30Ok⟩,⟨q59xRead31Ok,⟨q59xRead32Ok,q59xRead33Ok⟩,⟨q59xRead32Ok,q59xRead33Ok⟩⟩,⟨q59xRead34Ok,⟨q59xRead29Ok,q59xRead30Ok⟩,⟨q59xRead29Ok,q59xRead30Ok⟩⟩,⟨q59xRead35Ok,⟨q59xRead7Ok,q59xRead8Ok⟩,⟨q59xRead7Ok,q59xRead8Ok⟩⟩⟩
theorem q59xCheck : Mixed.LeafData.refined q59xLeaf 6 pMidNine .small q59xInput q59xPay = true := by decide +kernel
theorem q59xDone  : Solved pMidNine .small 1 6 q59xInput := Mixed.refined q59xLeafValid q59xPayValid q59xCheck
end FreeOrder.FullInfo.Packed.GenMidNineSmall
