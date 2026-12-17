import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MiddleThree
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenThreeSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q40xRead1 : Source := (((Grid.page0.discount.pull 5 0x0).append 5 (Grid.page512.discount.slice 256 1)).append 6 (Grid.page0.discount.pull 5 0x0))
private theorem q40xRead1Ok : q40xRead1.Valid 11 Sample.v :=
  (((Grid.verified0.1.pullFull 5 0x0).append (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 5 0x0))
private def q40xRead2 : Source := (((Grid.page0.discount.pull 5 0xc060180c030).append 5 (Grid.page1024.discount.slice 128 1)).append 6 ((Grid.page0.discount.slice 384 1).append 1 (Grid.page512.discount.pull 4 0x804020100)))
private theorem q40xRead2Ok : q40xRead2.Valid 11 Sample.v :=
  (((Grid.verified0.1.pullFull 5 0xc060180c030).append (Grid.verified1024.1.slice (i:=128) (m:=1) (by decide +kernel))).append ((Grid.verified0.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 4 0x804020100)))
private def q40xRead3 : Source := (Grid.page0.discount.pull 11 0x0)
private theorem q40xRead3Ok : q40xRead3.Valid 11 Sample.v :=
  (Grid.verified0.1.pullFull 11 0x0)
private def q40xRead4 : Source := (Grid.page0.discount.pull 11 0x40201008040201008040201)
private theorem q40xRead4Ok : q40xRead4.Valid 11 Sample.v :=
  (Grid.verified0.1.pullFull 11 0x40201008040201008040201)
private def q40xRead5 : Source := (((Grid.page0.discount.pull 5 0x0).append 5 (Grid.page512.discount.slice 168 1)).append 6 (Grid.page0.discount.pull 5 0x0))
private theorem q40xRead5Ok : q40xRead5.Valid 11 Sample.v :=
  (((Grid.verified0.1.pullFull 5 0x0).append (Grid.verified512.1.slice (i:=168) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 5 0x0))
private def q40xRead6 : Source := (((Grid.page0.discount.pull 5 0x1008040201).append 5 (Grid.page512.discount.slice 169 1)).append 6 (Grid.page0.discount.pull 5 0x1008040201))
private theorem q40xRead6Ok : q40xRead6.Valid 11 Sample.v :=
  (((Grid.verified0.1.pullFull 5 0x1008040201).append (Grid.verified512.1.slice (i:=169) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 5 0x1008040201))
private def q40xRead7 : Source := (((Grid.page0.discount.pull 5 0x0).append 5 (Grid.page512.discount.slice 133 1)).append 6 (Grid.page0.discount.pull 5 0x0))
private theorem q40xRead7Ok : q40xRead7.Valid 11 Sample.v :=
  (((Grid.verified0.1.pullFull 5 0x0).append (Grid.verified512.1.slice (i:=133) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 5 0x0))
private def q40xRead8 : Source := (((Grid.page0.discount.pull 5 0x8c478c46604).append 5 (Grid.page1024.discount.slice 51 1)).append 6 ((Grid.page0.discount.slice 327 1).append 1 (Grid.page512.discount.pull 4 0x5c2f580c2)))
private theorem q40xRead8Ok : q40xRead8.Valid 11 Sample.v :=
  (((Grid.verified0.1.pullFull 5 0x8c478c46604).append (Grid.verified1024.1.slice (i:=51) (m:=1) (by decide +kernel))).append ((Grid.verified0.1.slice (i:=327) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 4 0x5c2f580c2)))
private def q40xRead9 : Source := (Grid.aux0.phi.pull 11 0x11c843f1e8e09833180b8582b)
private theorem q40xRead9Ok : q40xRead9.Valid 11 Sample.phi :=
  (Grid.certified0.phi.short 11 0x11c843f1e8e09833180b8582b (by decide +kernel))
private def q40xRead10 : Source := (Grid.aux0.dphi.pull 11 0x11c843f1e8e09833180b8582b)
private theorem q40xRead10Ok : q40xRead10.Valid 11 Sample.dphi :=
  (Grid.certified0.dphi.short 11 0x11c843f1e8e09833180b8582b (by decide +kernel))
private def q40xRead11 : Source := (Grid.aux0.dphi.pull 11 0x12086401f0e49a34188bc5a2c)
private theorem q40xRead11Ok : q40xRead11.Valid 11 Sample.dphi :=
  (Grid.certified0.dphi.short 11 0x12086401f0e49a34188bc5a2c (by decide +kernel))
private def q40xRead12 : Source := (Grid.aux0.phi.pull 11 0x1e8d66330170f454261208a30)
private theorem q40xRead12Ok : q40xRead12.Valid 11 Sample.phi :=
  (Grid.certified0.phi.short 11 0x1e8d66330170f454261208a30 (by decide +kernel))
private def q40xRead13 : Source := (Grid.aux0.dphi.pull 11 0x1e8d66330170f454261208a30)
private theorem q40xRead13Ok : q40xRead13.Valid 11 Sample.dphi :=
  (Grid.certified0.dphi.short 11 0x1e8d66330170f454261208a30 (by decide +kernel))
private def q40xRead14 : Source := (Grid.aux0.dphi.pull 11 0x1ecd86430974f655269248c31)
private theorem q40xRead14Ok : q40xRead14.Valid 11 Sample.dphi :=
  (Grid.certified0.dphi.short 11 0x1ecd86430974f655269248c31 (by decide +kernel))
private def q40xRead15 : Source := (Grid.aux0.sinc.pull 11 0x11c843f1e8e09833180b8582b)
private theorem q40xRead15Ok : q40xRead15.Valid 11 Sample.sinc :=
  (Grid.certified0.sinc.short 11 0x11c843f1e8e09833180b8582b (by decide +kernel))
private def q40xRead16 : Source := (Grid.aux0.sinc.pull 11 0x1ecd86430974f655269248c31)
private theorem q40xRead16Ok : q40xRead16.Valid 11 Sample.sinc :=
  (Grid.certified0.sinc.short 11 0x1ecd86430974f655269248c31 (by decide +kernel))
private def q40xRead17 : Source := (Grid.aux0.th.pull 11 0x11c843f1e8e09833180b8582b)
private theorem q40xRead17Ok : q40xRead17.Valid 11 Sample.th :=
  (Grid.certified0.th.short 11 0x11c843f1e8e09833180b8582b (by decide +kernel))
private def q40xRead18 : Source := (Grid.aux0.th.pull 11 0x1ecd86430974f655269248c31)
private theorem q40xRead18Ok : q40xRead18.Valid 11 Sample.th :=
  (Grid.certified0.th.short 11 0x1ecd86430974f655269248c31 (by decide +kernel))
def q40xInput : Cubes := ⟨⟨⟨packedWord(11,38,288230376151711744,0xc00000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(11,39,288230389036613632,0xb4000000016800000002d000000005a000000005400000002280000000090000000012000000000c000000001800000000000000000),true⟩⟩,⟨⟨packedWord(11,0,288230398141944299,0x0),true⟩,⟨packedWord(11,0,288230409137060578,0x0),true⟩⟩,⟨⟨packedWord(11,39,288230960267264000,0x1600000000240000000040000000007000000000a0000000034000000001800000000200000000020000000002000000000000000000),true⟩,⟨packedWord(11,39,288230977447133184,0x1d000000002a0000000044000000007800000000d000000003a000000002400000000280000000030000000002000000000000000000),true⟩⟩,⟨⟨packedWord(11,0,288230376151711744,0x0),true⟩,⟨packedWord(11,39,288230410511450112,0x1e000000003c000000007800000000f000000000e000000000c000000003800000000300000000060000000000000000000000000000),true⟩⟩⟩
def q40xContract : ContractData := ⟨⟨q40xRead1,q40xRead2⟩,⟨⟨packedWord(11,0,288230376151711744,0x0),true⟩,⟨q40xRead3,q40xRead4⟩⟩,⟨⟨packedWord(11,38,288230376151711744,0xaa0000000000000000000000000000000000000000000000000000000),true⟩,⟨q40xRead5,q40xRead6⟩⟩,⟨packedWord(11,0,288267026539303477,0x0),packedWord(11,0,288285351733101845,0x0)⟩,⟨q40xRead7,q40xRead8⟩,⟨⟨q40xRead9,⟨q40xRead10,q40xRead11⟩⟩,⟨q40xRead12,⟨q40xRead13,q40xRead14⟩⟩⟩,⟨q40xRead15,q40xRead16⟩,⟨q40xRead17,q40xRead18⟩,⟨⟨packedWord(11,41,288231475663339520,0x2e5892dd008000000000000000000000000000000000000000000000000000),packedWord(11,42,288231475663339520,0xacda11d370c0000000000000000000000000000000000000000000000000000)⟩,⟨packedWord(11,41,288248701345507332,0x29e9d414228000000000000000000000000000000000000000000000000000),packedWord(11,42,288257878974885740,0x21b3191f8d587ca89f385a212666d56888c8a8821e4fc5d13746acfed695f17c6a7d3cd8621b1f448f508237fe440a7091ff72d9940000000000)⟩,⟨packedWord(11,40,288231475663339520,0x24924924923b13b13b1347ae147ae155555555550000000000745d1745d19999999999af286bca1ac71c71c71cd41d41d41d),packedWord(11,40,288231548964114706,0x13813813812a02a02a02369d0369d04444444444634c0634c0000000000088888888889e175ab909b60b60b60bc30c30c30cd0d0d0d0d0)⟩,⟨packedWord(11,0,288230376151711744,0x0),true⟩,⟨packedWord(11,38,288230951097465928,0x2f26eebdba8dd8553f7dd4d519e686888bc9ba56e6b0a95bbc9b64591d03a334d2b24f85cfacc59e79a55b07986ead08000000000),true⟩⟩⟩
theorem q40xContractValid : q40xContract.Valid 11 := ⟨⟨q40xRead1Ok,q40xRead2Ok⟩,⟨q40xRead3Ok,q40xRead4Ok⟩,⟨q40xRead5Ok,q40xRead6Ok⟩,⟨q40xRead7Ok,q40xRead8Ok⟩,⟨⟨q40xRead9Ok,⟨q40xRead10Ok,q40xRead11Ok⟩⟩,⟨q40xRead12Ok,⟨q40xRead13Ok,q40xRead14Ok⟩⟩⟩,⟨q40xRead15Ok,q40xRead16Ok⟩,⟨q40xRead17Ok,q40xRead18Ok⟩⟩
theorem q40xCheck : Quick.ContractData.empty q40xContract 11 .small q40xInput = true := by decide +kernel
theorem q40xDone  : Solved pMiddleThree .small 1 11 q40xInput := Quick.empty q40xContractValid q40xCheck
end FreeOrder.FullInfo.Packed.GenThreeSmall
