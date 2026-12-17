import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MidFivePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFiveSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q67xRead1 : Source := (((Grid.page0.discount.pull 4 0x78603c180).append 4 (Grid.page512.discount.pull 7 0x40200a0502820100)).append 11 (Grid.page0.discount.slice 480 1))
private theorem q67xRead1Ok : q67xRead1.Valid 12 Sample.v :=
  (((Grid.verified0.1.pullFull 4 0x78603c180).append (Grid.verified512.1.pullFull 7 0x40200a0502820100)).append (Grid.verified0.1.slice (i:=480) (m:=1) (by decide +kernel)))
private def q67xRead2 : Source := (((Grid.page0.discount.slice 480 1).append 1 (Grid.page512.discount.slice 64 1)).append 2 ((Grid.page0.discount.pull 2 0x241e0).append 2 (Grid.page512.discount.pull 8 0x2070381008040381c0)))
private theorem q67xRead2Ok : q67xRead2.Valid 12 Sample.v :=
  (((Grid.verified0.1.slice (i:=480) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=64) (m:=1) (by decide +kernel))).append ((Grid.verified0.1.pullFull 2 0x241e0).append (Grid.verified512.1.pullFull 8 0x2070381008040381c0)))
private def q67xRead3 : Source := (Grid.page0.discount.pull 12 0x0)
private theorem q67xRead3Ok : q67xRead3.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x0)
private def q67xRead4 : Source := (Grid.page0.discount.pull 12 0x8040201008040201008040201)
private theorem q67xRead4Ok : q67xRead4.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x8040201008040201008040201)
private def q67xRead5 : Source := (((Grid.page0.discount.pull 4 0x3abf2acfc).append 4 (Grid.page512.discount.pull 7 0x188c40904824c462)).append 11 (Grid.page0.discount.slice 342 1))
private theorem q67xRead5Ok : q67xRead5.Valid 12 Sample.v :=
  (((Grid.verified0.1.pullFull 4 0x3abf2acfc).append (Grid.verified512.1.pullFull 7 0x188c40904824c462)).append (Grid.verified0.1.slice (i:=342) (m:=1) (by decide +kernel)))
private def q67xRead6 : Source := (((Grid.page0.discount.pull 4 0x3b3f6aefd).append 4 (Grid.page512.discount.pull 7 0x18cc60a05028c663)).append 11 (Grid.page0.discount.slice 343 1))
private theorem q67xRead6Ok : q67xRead6.Valid 12 Sample.v :=
  (((Grid.verified0.1.pullFull 4 0x3b3f6aefd).append (Grid.verified512.1.pullFull 7 0x18cc60a05028c663)).append (Grid.verified0.1.slice (i:=343) (m:=1) (by decide +kernel)))
private def q67xRead7 : Source := (((Grid.page0.discount.pull 4 0x5bd1f5d47).append 4 (Grid.page512.discount.pull 7 0x31d9c60339b980c7)).append 11 (Grid.page0.discount.slice 423 1))
private theorem q67xRead7Ok : q67xRead7.Valid 12 Sample.v :=
  (((Grid.verified0.1.pullFull 4 0x5bd1f5d47).append (Grid.verified512.1.pullFull 7 0x31d9c60339b980c7)).append (Grid.verified0.1.slice (i:=423) (m:=1) (by decide +kernel)))
private def q67xRead8 : Source := (((Grid.page0.discount.slice 442 1).append 1 (Grid.page512.discount.slice 31 1)).append 2 ((Grid.page0.discount.pull 2 0x1ffba).append 2 (Grid.page512.discount.pull 8 0xfe6b3ed46d37f299a)))
private theorem q67xRead8Ok : q67xRead8.Valid 12 Sample.v :=
  (((Grid.verified0.1.slice (i:=442) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=31) (m:=1) (by decide +kernel))).append ((Grid.verified0.1.pullFull 2 0x1ffba).append (Grid.verified512.1.pullFull 8 0xfe6b3ed46d37f299a)))
private def q67xRead9 : Source := (Grid.aux0.phi.pull 12 0x10094402b128805625100944025)
private theorem q67xRead9Ok : q67xRead9.Valid 12 Sample.phi :=
  (Grid.certified0.phi.short 12 0x10094402b128805625100944025 (by decide +kernel))
private def q67xRead10 : Source := (Grid.aux0.dphi.pull 12 0x10094402b128805625100944025)
private theorem q67xRead10Ok : q67xRead10.Valid 12 Sample.dphi :=
  (Grid.certified0.dphi.short 12 0x10094402b128805625100944025 (by decide +kernel))
private def q67xRead11 : Source := (Grid.aux0.dphi.pull 12 0x10898422c130845826108984226)
private theorem q67xRead11Ok : q67xRead11.Valid 12 Sample.dphi :=
  (Grid.certified0.dphi.short 12 0x10898422c130845826108984226 (by decide +kernel))
private def q67xRead12 : Source := (Grid.aux0.phi.pull 12 0x1c0e0623f1c0c47e381c0e06238)
private theorem q67xRead12Ok : q67xRead12.Valid 12 Sample.phi :=
  (Grid.certified0.phi.short 12 0x1c0e0623f1c0c47e381c0e06238 (by decide +kernel))
private def q67xRead13 : Source := (Grid.aux0.dphi.pull 12 0x1c0e0623f1c0c47e381c0e06238)
private theorem q67xRead13Ok : q67xRead13.Valid 12 Sample.dphi :=
  (Grid.certified0.dphi.short 12 0x1c0e0623f1c0c47e381c0e06238 (by decide +kernel))
private def q67xRead14 : Source := (Grid.aux0.dphi.pull 12 0x1c8e464401c8c880391c8e46439)
private theorem q67xRead14Ok : q67xRead14.Valid 12 Sample.dphi :=
  (Grid.certified0.dphi.short 12 0x1c8e464401c8c880391c8e46439 (by decide +kernel))
private def q67xRead15 : Source := (Grid.aux0.sinc.pull 12 0x10094402b128805625100944025)
private theorem q67xRead15Ok : q67xRead15.Valid 12 Sample.sinc :=
  (Grid.certified0.sinc.short 12 0x10094402b128805625100944025 (by decide +kernel))
private def q67xRead16 : Source := (Grid.aux0.sinc.pull 12 0x1c8e464401c8c880391c8e46439)
private theorem q67xRead16Ok : q67xRead16.Valid 12 Sample.sinc :=
  (Grid.certified0.sinc.short 12 0x1c8e464401c8c880391c8e46439 (by decide +kernel))
private def q67xRead17 : Source := (Grid.aux0.th.pull 12 0x10094402b128805625100944025)
private theorem q67xRead17Ok : q67xRead17.Valid 12 Sample.th :=
  (Grid.certified0.th.short 12 0x10094402b128805625100944025 (by decide +kernel))
private def q67xRead18 : Source := (Grid.aux0.th.pull 12 0x1c8e464401c8c880391c8e46439)
private theorem q67xRead18Ok : q67xRead18.Valid 12 Sample.th :=
  (Grid.certified0.th.short 12 0x1c8e464401c8c880391c8e46439 (by decide +kernel))
private def q67xRead19 : Source := (((Grid.page0.discount.slice 432 1).append 1 (Grid.page512.discount.slice 16 1)).append 2 ((Grid.page0.discount.pull 2 0x211b0).append 2 (Grid.page512.discount.pull 8 0x8582c0d068342c160)))
private theorem q67xRead19Ok : q67xRead19.Valid 12 Sample.v :=
  (((Grid.verified0.1.slice (i:=432) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=16) (m:=1) (by decide +kernel))).append ((Grid.verified0.1.pullFull 2 0x211b0).append (Grid.verified512.1.pullFull 8 0x8582c0d068342c160)))
private def q67xRead20 : Source := (((Grid.page0.price.pull 4 0x78603c180).append 4 (Grid.page512.price.pull 7 0x40200a0502820100)).append 11 (Grid.page0.price.slice 480 1))
private theorem q67xRead20Ok : q67xRead20.Valid 12 Sample.U :=
  (((Grid.verified0.2.pullFull 4 0x78603c180).append (Grid.verified512.2.pullFull 7 0x40200a0502820100)).append (Grid.verified0.2.slice (i:=480) (m:=1) (by decide +kernel)))
private def q67xRead21 : Source := (((Grid.page0.price.slice 481 1).append 1 (Grid.page512.price.slice 65 1)).append 2 ((Grid.page0.price.pull 2 0x243e1).append 2 (Grid.page512.price.pull 8 0x20f07830180c0783c1)))
private theorem q67xRead21Ok : q67xRead21.Valid 12 Sample.U :=
  (((Grid.verified0.2.slice (i:=481) (m:=1) (by decide +kernel)).append (Grid.verified512.2.slice (i:=65) (m:=1) (by decide +kernel))).append ((Grid.verified0.2.pullFull 2 0x243e1).append (Grid.verified512.2.pullFull 8 0x20f07830180c0783c1)))
private def q67xRead22 : Source := (((Grid.page0.price.slice 432 1).append 1 (Grid.page512.price.slice 16 1)).append 2 ((Grid.page0.price.pull 2 0x211b0).append 2 (Grid.page512.price.pull 8 0x8582c0d068342c160)))
private theorem q67xRead22Ok : q67xRead22.Valid 12 Sample.U :=
  (((Grid.verified0.2.slice (i:=432) (m:=1) (by decide +kernel)).append (Grid.verified512.2.slice (i:=16) (m:=1) (by decide +kernel))).append ((Grid.verified0.2.pullFull 2 0x211b0).append (Grid.verified512.2.pullFull 8 0x8582c0d068342c160)))
private def q67xRead23 : Source := (((Grid.page0.price.slice 433 1).append 1 (Grid.page512.price.slice 17 1)).append 2 ((Grid.page0.price.pull 2 0x213b1).append 2 (Grid.page512.price.pull 8 0x8d86c2d168b46c361)))
private theorem q67xRead23Ok : q67xRead23.Valid 12 Sample.U :=
  (((Grid.verified0.2.slice (i:=433) (m:=1) (by decide +kernel)).append (Grid.verified512.2.slice (i:=17) (m:=1) (by decide +kernel))).append ((Grid.verified0.2.pullFull 2 0x213b1).append (Grid.verified512.2.pullFull 8 0x8d86c2d168b46c361)))
private def q67xRead24 : Source := (Grid.page0.discount.pull 12 0x28200e07038181208010100803)
private theorem q67xRead24Ok : q67xRead24.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x28200e07038181208010100803)
private def q67xRead25 : Source := (Grid.page0.discount.pull 12 0x181408040180c0a04008080401)
private theorem q67xRead25Ok : q67xRead25.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x181408040180c0a04008080401)
private def q67xRead26 : Source := (Grid.page0.discount.pull 12 0x10094402b128805625100944025)
private theorem q67xRead26Ok : q67xRead26.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x10094402b128805625100944025)
private def q67xRead27 : Source := (Grid.page0.discount.pull 12 0x1c0e0623f1c0c47e381c0e06238)
private theorem q67xRead27Ok : q67xRead27.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x1c0e0623f1c0c47e381c0e06238)
private def q67xRead28 : Source := (Grid.page0.discount.pull 12 0x118a8482e1488c5e29108a04427)
private theorem q67xRead28Ok : q67xRead28.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x118a8482e1488c5e29108a04427)
private def q67xRead29 : Source := (Grid.page0.discount.pull 12 0x1e90470471f8dc90401d0f06a3c)
private theorem q67xRead29Ok : q67xRead29.Valid 12 Sample.v :=
  (Grid.verified0.1.pullFull 12 0x1e90470471f8dc90401d0f06a3c)
def q67xInput : Cubes := ⟨⟨⟨packedWord(12,38,288230440576221184,0x3c000000021000000008400000001b000000006c00000001b00000000840000000210000000000000000009000000003c00000000900000000),true⟩,⟨packedWord(12,38,288230453461123072,0x4800000002a00000000a800000001e000000007800000001e00000000a800000002a000000000000000000c000000004800000000c00000000),true⟩⟩,⟨⟨packedWord(12,0,288230422331200110,0x0),true⟩,⟨packedWord(12,0,288230436624851272,0x0),true⟩⟩,⟨⟨packedWord(12,37,288230582310141952,0x200000000000000000100000000040000000000000000020000000008000000000000000002000000000000000000800000000),true⟩,⟨packedWord(12,37,288230616669880320,0x400000000200000000000000000100000000040000000000000000020000000008000000004000000002000000000000000000800000000),true⟩⟩,⟨⟨packedWord(12,38,288230444871188480,0x400000000200000000080000000010000000004000000001000000000600000000180000000000000000008000000002000000000000000000),true⟩,⟨packedWord(12,38,288230479230926848,0xa000000002800000000a000000002800000000a000000002800000000600000000180000000020000000008000000002000000000000000000),true⟩⟩⟩
def q67xLeaf : LeafData := ⟨⟨⟨q67xRead1,q67xRead2⟩,⟨⟨packedWord(12,0,288230376151711744,0x0),true⟩,⟨q67xRead3,q67xRead4⟩⟩,⟨⟨packedWord(12,37,288230407558660096,0x7080000007b40000003da0000001940000000ca00000006500000003da0000001ed000000000000000021c0000001c20000000870000000),true⟩,⟨q67xRead5,q67xRead6⟩⟩,⟨packedWord(12,0,288250367272216656,0x0),packedWord(12,0,288256554999992461,0x0)⟩,⟨q67xRead7,q67xRead8⟩,⟨⟨q67xRead9,⟨q67xRead10,q67xRead11⟩⟩,⟨q67xRead12,⟨q67xRead13,q67xRead14⟩⟩⟩,⟨q67xRead15,q67xRead16⟩,⟨q67xRead17,q67xRead18⟩,⟨⟨packedWord(12,43,288233394450617602,0x3163f1564a800cf41d83cc000000000009bf2905c3b12d5c4f6f5a245f67b27dc0341f59b178033d0760f3b8bebafda5699c25f78028c58fc5592a267097de00a),packedWord(12,44,288234091066395270,0x1f8ed2ce42700724a4ac8800000000000082cb3445750790458e6c206f7680776600e6e3260fd00724a4ac88847529241e53627746e3611e4c60e93863627746e361)⟩,⟨packedWord(12,40,288240595793612768,0x441556e7dd95806aec66977c88ec6d786b26c7e37a684d92b87c65638fb59384398c0395806aec66000000000028de436ee64613f318c028de436ee6),packedWord(12,40,288243874078720993,0x6ae090ebc4f69690d5e4f89018d21eade67fdbd2afe2788c8eb1de65ce43f49cf986c9f69690d5e40000000000454cb75c016ae090ebc4454cb75c01)⟩,⟨packedWord(12,41,288234285526388280,0x38e38e38e41c71c71c7220820820822000000000038e38e38e441041041044000000000071c71c71c838e38e38e41c71c71c722082082082271c71c71c8),packedWord(12,41,288234774198222848,0xaaaaaaaaab2492492492aaaaaaaaaac00000000004924924925555555555580000000000924924924aaaaaaaaaab2492492492aaaaaaaaaac924924924a)⟩,⟨packedWord(12,0,288230376151711744,0x0),true⟩,⟨packedWord(12,36,288230739780079635,0x5d879f9a15d874e484000000000b55f291bf5d874e484000000000b55f291bf5d874e4845d879f9a15d874e4840000000005d874e484),true⟩⟩⟩,⟨⟨q67xRead19,none⟩,⟨⟨q67xRead20,q67xRead21⟩,⟨q67xRead22,q67xRead23⟩,q67xRead24,q67xRead25,⟨packedWord(12,44,288235638612307960,0x2d62e6d5be9000000000000000000000011011a314cf11011a314cf11011a314cf00000000000000000000009f1206c50f9441c549e61b2d62e6d5be9441c549e61b),packedWord(12,44,288236807139440889,0x331b3a8040500000000000000000000000c28c63990e0c28c63990e0c28c63990e0000000000000000000000bb8fc538c1455355dcfdf9331b3a8040555355dcfdf9)⟩,⟨packedWord(12,33,288231196781931599,0x5620a03cfff9f0083ffcf80417f7503d1bfba81e8dfdd40f47ffcf8041ffe7c0200000000016a918d81588280f25aa46360),packedWord(12,33,288231196782054098,0x5620a1ecfff9f28c7ffcf94637f750b58bfba85ac5fdd42d63ffcf9463ffe7ca310000000016a919499588287b25aa46526)⟩,⟨packedWord(12,34,288231197215826546,0x3d0c83e8b121838d6c4860e359e60b13de7982c4f79e60b13dec4860e35b121838d6000000000926490863d0c83e8892649086),packedWord(12,34,288231197215949174,0x3d0c851b312184859c48612165e60b1d6e7982c75b9e60b1d6ec4861216712184859000000000926493643d0c851b092649364)⟩⟩,⟨⟨packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩,⟨packedWord(12,32,288231458914354883,0x6d6b6c5f6d6b6c5fdb35fdc0000000006d6b6c5fdb35fdc0000000006d6b6c5f6d6b6c5f6d6b6c5fdb35fdc06d6b6c5f),packedWord(12,32,288231464238428990,0xa8ea0b3b5458e716a8ea0b3b000000005458e716a8ea0b3b000000005458e716a8ea0b3b5458e716a8ea0b3b5458e716),packedWord(12,32,288231461678698881,0x918d814160f663d8c23749f40000000060f663d8c23749f40000000060f663d8918d814160f663d8c23749f460f663d8),packedWord(12,32,288231461678698882,0x918d814160f663d8c23749f40000000060f663d8c23749f40000000060f663d8918d814160f663d8c23749f460f663d8)⟩,⟨packedWord(12,35,288230541279773406,0x3e867387519def890633bdf120b931444d97262889b2e4c51136633bdf120c677be2410000000004a6be05d0fa19ce1d129af8174),packedWord(12,35,288230542930999761,0x4bf2488036df9d9232dbf3b246405102dc480a205b8901440b712dbf3b2465b7e7648c0000000006471f9b092fc92200991c7e6c2),packedWord(12,35,288230542103697937,0x453271f23438774536870ee8a6bcbc18012797830024f2f06004a870ee8a6d0e1dd14d000000000575b4366514c9c7c895d6d0d99),packedWord(12,35,288230542103697938,0x453271f23438774536870ee8a6bcbc18012797830024f2f06004a870ee8a6d0e1dd14d000000000575b4366514c9c7c895d6d0d99)⟩,⟨packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩,⟨packedWord(12,36,288231263789681344,0x2c335ef2d561afa1d0a0829ee4a00000000048593f0c493ef164640ed3aa459561afa1d007d122c0f1dcec00a27a2aec0781dcec00a2),packedWord(12,36,288231286903418643,0x8167e699462f381138ae1ef07920000000004a67a4c4498257429f1ae26700b62f3811385dd3e84a4240ff1daa8167e6994240ff1daa),packedWord(12,36,288231275322190341,0x55b9749065ceaa8d84a7bb46fed0000000004960b576b960ad81d71537d2a105ceaa8d84313ab35bb20e55c0747dc2f2c0e20e55c074),packedWord(12,36,288231275322190342,0x55b9749065ceaa8d84a7bb46fed0000000004960b576b960ad81d71537d2a105ceaa8d84313ab35bb20e55c0747dc2f2c0e20e55c074)⟩⟩,⟨packedWord(12,33,288231196781931599,0x5620a03cfff9f0083ffcf80417f7503d1bfba81e8dfdd40f47ffcf8041ffe7c0200000000016a918d81588280f25aa46360),packedWord(12,34,288231197215949174,0x3d0c851b312184859c48612165e60b1d6e7982c75b9e60b1d6ec4861216712184859000000000926493643d0c851b092649364),packedWord(12,34,288231196989655768,0x33b2c1ebe82847d79a0a11f5e5b174860a6c5d21829b174860aa0a11f5e682847d79000000000750219c933b2c1ebc750219c9),packedWord(12,34,288231196989655769,0x33b2c1ebe82847d79a0a11f5e5b174860a6c5d21829b174860aa0a11f5e682847d79000000000750219c933b2c1ebc750219c9)⟩,⟨packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩,⟨⟨packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩,⟨packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩,packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q67xLeafValid : q67xLeaf.Valid 12 := ⟨⟨⟨q67xRead1Ok,q67xRead2Ok⟩,⟨q67xRead3Ok,q67xRead4Ok⟩,⟨q67xRead5Ok,q67xRead6Ok⟩,⟨q67xRead7Ok,q67xRead8Ok⟩,⟨⟨q67xRead9Ok,⟨q67xRead10Ok,q67xRead11Ok⟩⟩,⟨q67xRead12Ok,⟨q67xRead13Ok,q67xRead14Ok⟩⟩⟩,⟨q67xRead15Ok,q67xRead16Ok⟩,⟨q67xRead17Ok,q67xRead18Ok⟩⟩,⟨⟨q67xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q67xRead20Ok,q67xRead21Ok⟩,⟨q67xRead22Ok,q67xRead23Ok⟩,q67xRead24Ok,q67xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
def q67xPay : BasicRead := ⟨⟨q67xRead26,q67xRead27⟩,⟨q67xRead28,q67xRead29⟩,(.right ⟨packedWord(12,34,288231450593580074,0x8b8268c7000000000000000003d9e0b178f6782c5e3d9e0b17800000000000000000dcfad8189816e73e88b8268c71816e73e8),packedWord(12,36,288231490463774638,0x44ce81b96d1242ad32d1242ad325d3d7fa4b5d3d7fa4b5d3d7fa4bd1242ad32d1242ad320000000003b6267c0144ce81b963b6267c01)⟩ ⟨⟨packedWord(12,33,288231196781931599,0x5620a03cfff9f0083ffcf80417f7503d1bfba81e8dfdd40f47ffcf8041ffe7c0200000000016a918d81588280f25aa46360),packedWord(12,34,288231197215949174,0x3d0c851b312184859c48612165e60b1d6e7982c75b9e60b1d6ec4861216712184859000000000926493643d0c851b092649364)⟩,⟨packedWord(12,35,288231346731012309,0x73d479396beed32dff05ec48b59022eec787ce65078bb7d6aed68000000002fbb4cb7f6aa4e7892d99a866334f1a76813666a198c),packedWord(12,35,288231371504363265,0xabc66c006eb85d81e734ff6a5e80000000058de4fa6f67c8f9d48810978b6bae1760798cdb2151491911452aaf19b001a4644514a)⟩⟩),⟨packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩,⟨packedWord(12,0,288230376151711744,0x0),packedWord(12,0,288230376151711744,0x0)⟩⟩
theorem q67xPayValid : q67xPay.Valid 12 := ⟨⟨q67xRead26Ok,q67xRead27Ok⟩,⟨q67xRead28Ok,q67xRead29Ok⟩⟩
theorem q67xCheck : Mixed.ExactPayment.tiny q67xLeaf 12 pMidFive .small q67xInput q67xPay = true := by decide +kernel
theorem q67xDone  : Solved pMidFive .small 1 12 q67xInput := Mixed.ExactPayment.tiny_sound q67xLeafValid q67xPayValid q67xCheck
end FreeOrder.FullInfo.Packed.GenFiveSmall
