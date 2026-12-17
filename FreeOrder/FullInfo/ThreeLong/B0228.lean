import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile66048
import FreeOrder.FullInfo.HighGrid.Tile72192
import FreeOrder.FullInfo.HighGrid.Tile78336
import FreeOrder.FullInfo.HighGrid.Tile84480
import FreeOrder.FullInfo.HighGrid.Tile90624
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page33
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.MiddleThree
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenThreeLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q228xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q228xRead1Ok : q228xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q228xRead2 : Source := (q228xRead1.block 15 0x80006000400020000000800060004000200000008000600040002000000)
private theorem q228xRead2Ok : q228xRead2.Valid 15 Sample.v := (q228xRead1Ok.block (m:=15) (code:=0x80006000400020000000800060004000200000008000600040002000000) (by decide +kernel))
private def q228xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q228xRead3Ok : q228xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q228xRead4 : Source := (q228xRead3.block 15 0x80006000400020000000800060004000200000008000600040002000000)
private theorem q228xRead4Ok : q228xRead4.Valid 15 Sample.v := (q228xRead3Ok.block (m:=15) (code:=0x80006000400020000000800060004000200000008000600040002000000) (by decide +kernel))
private def q228xRead5 : Source := (Grid.page0.discount.pull 15 0xa45229148a45229148a45229148a45229)
private theorem q228xRead5Ok : q228xRead5.Valid 15 Sample.v :=
  (Grid.verified0.1.pullFull 15 0xa45229148a45229148a45229148a45229)
private def q228xRead6 : Source := (Grid.page0.discount.pull 15 0xa8542a150a8542a150a8542a150a8542a)
private theorem q228xRead6Ok : q228xRead6.Valid 15 Sample.v :=
  (Grid.verified0.1.pullFull 15 0xa8542a150a8542a150a8542a150a8542a)
private def q228xRead7 : Source := (Grid.page7168.discount.pull 15 0x341a0d068341a0d068341a0d068341a0d)
private theorem q228xRead7Ok : q228xRead7.Valid 15 Sample.v :=
  (Grid.verified7168.1.pullFull 15 0x341a0d068341a0d068341a0d068341a0d)
private def q228xRead8 : Source := (Grid.page7168.discount.pull 15 0x381c0e070381c0e070381c0e070381c0e)
private theorem q228xRead8Ok : q228xRead8.Valid 15 Sample.v :=
  (Grid.verified7168.1.pullFull 15 0x381c0e070381c0e070381c0e070381c0e)
private def q228xRead9 : Source := (Grid.page1024.discount.pull 15 0x341a0d068341a0d068341a0d068341a0d)
private theorem q228xRead9Ok : q228xRead9.Valid 15 Sample.v :=
  (Grid.verified1024.1.pullFull 15 0x341a0d068341a0d068341a0d068341a0d)
private def q228xRead10 : Source := (((Grid.aux66304.phi.append 256 Grid.aux72448.phi).append 512 (Grid.aux78592.phi.append 256 Grid.aux84736.phi)).append 1024 Grid.aux90880.phi)
private theorem q228xRead10Ok : q228xRead10.Valid 1280 Sample.phi := (((Grid.certified66304.phi.append Grid.certified72448.phi).append (Grid.certified78592.phi.append Grid.certified84736.phi)).append Grid.certified90880.phi)
private def q228xRead11 : Source := (q228xRead10.block 15 0x4f303f302f301f300f304f303f302f301f300f304f303f302f301f300f3)
private theorem q228xRead11Ok : q228xRead11.Valid 15 Sample.phi := (q228xRead10Ok.block (m:=15) (code:=0x4f303f302f301f300f304f303f302f301f300f304f303f302f301f300f3) (by decide +kernel))
private def q228xRead12 : Source := (((Grid.aux66304.dphi.append 256 Grid.aux72448.dphi).append 512 (Grid.aux78592.dphi.append 256 Grid.aux84736.dphi)).append 1024 Grid.aux90880.dphi)
private theorem q228xRead12Ok : q228xRead12.Valid 1280 Sample.dphi := (((Grid.certified66304.dphi.append Grid.certified72448.dphi).append (Grid.certified78592.dphi.append Grid.certified84736.dphi)).append Grid.certified90880.dphi)
private def q228xRead13 : Source := (q228xRead12.block 15 0x4f303f302f301f300f304f303f302f301f300f304f303f302f301f300f3)
private theorem q228xRead13Ok : q228xRead13.Valid 15 Sample.dphi := (q228xRead12Ok.block (m:=15) (code:=0x4f303f302f301f300f304f303f302f301f300f304f303f302f301f300f3) (by decide +kernel))
private def q228xRead14 : Source := (q228xRead12.block 15 0x4f403f402f401f400f404f403f402f401f400f404f403f402f401f400f4)
private theorem q228xRead14Ok : q228xRead14.Valid 15 Sample.dphi := (q228xRead12Ok.block (m:=15) (code:=0x4f403f402f401f400f404f403f402f401f400f404f403f402f401f400f4) (by decide +kernel))
private def q228xRead15 : Source := (((Grid.aux66304.sinc.append 256 Grid.aux72448.sinc).append 512 (Grid.aux78592.sinc.append 256 Grid.aux84736.sinc)).append 1024 Grid.aux90880.sinc)
private theorem q228xRead15Ok : q228xRead15.Valid 1280 Sample.sinc := (((Grid.certified66304.sinc.append Grid.certified72448.sinc).append (Grid.certified78592.sinc.append Grid.certified84736.sinc)).append Grid.certified90880.sinc)
private def q228xRead16 : Source := (q228xRead15.block 15 0x4f303f302f301f300f304f303f302f301f300f304f303f302f301f300f3)
private theorem q228xRead16Ok : q228xRead16.Valid 15 Sample.sinc := (q228xRead15Ok.block (m:=15) (code:=0x4f303f302f301f300f304f303f302f301f300f304f303f302f301f300f3) (by decide +kernel))
private def q228xRead17 : Source := (q228xRead15.block 15 0x4f403f402f401f400f404f403f402f401f400f404f403f402f401f400f4)
private theorem q228xRead17Ok : q228xRead17.Valid 15 Sample.sinc := (q228xRead15Ok.block (m:=15) (code:=0x4f403f402f401f400f404f403f402f401f400f404f403f402f401f400f4) (by decide +kernel))
private def q228xRead18 : Source := (((Grid.aux66304.th.append 256 Grid.aux72448.th).append 512 (Grid.aux78592.th.append 256 Grid.aux84736.th)).append 1024 Grid.aux90880.th)
private theorem q228xRead18Ok : q228xRead18.Valid 1280 Sample.th := (((Grid.certified66304.th.append Grid.certified72448.th).append (Grid.certified78592.th.append Grid.certified84736.th)).append Grid.certified90880.th)
private def q228xRead19 : Source := (q228xRead18.block 15 0x4f303f302f301f300f304f303f302f301f300f304f303f302f301f300f3)
private theorem q228xRead19Ok : q228xRead19.Valid 15 Sample.th := (q228xRead18Ok.block (m:=15) (code:=0x4f303f302f301f300f304f303f302f301f300f304f303f302f301f300f3) (by decide +kernel))
private def q228xRead20 : Source := (q228xRead18.block 15 0x4f403f402f401f400f404f403f402f401f400f404f403f402f401f400f4)
private theorem q228xRead20Ok : q228xRead20.Valid 15 Sample.th := (q228xRead18Ok.block (m:=15) (code:=0x4f403f402f401f400f404f403f402f401f400f404f403f402f401f400f4) (by decide +kernel))
def q228xInput : Cubes := ⟨⟨⟨packedWord(15,43,288248518093570048,0x1800000000024000000000300000000003000000000000000000003000000000048000000000600000000006000000000000000000006000000000090000000000c0000000000c00000000000000000000),true⟩,⟨packedWord(15,43,288250167361011712,0x1800000000024000000000300000000003000000000000000000003000000000048000000000600000000006000000000000000000006000000000090000000000c0000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(15,0,288230398141944299,0x0),true⟩,⟨packedWord(15,0,288230409137060578,0x0),true⟩⟩,⟨⟨packedWord(15,53,289880605666050048,0x464e80000000023274000000001193a0000000008c9d000000000464e8000000000bb7c0000000005dbe0000000002edf000000000176f8000000000bb7c000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(15,54,291529735668760576,0x232740000000008c9d000000000232740000000008c9d000000000232740000000002edf0000000000bb7c0000000002edf0000000000bb7c0000000002edf00000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(15,0,288230376151711744,0x0),true⟩,⟨packedWord(15,0,288231475663339520,0x0),true⟩⟩⟩
def q228xContract : ContractData := ⟨⟨q228xRead2,q228xRead4⟩,⟨⟨packedWord(15,0,288230387157565440,0x0),true⟩,⟨q228xRead5,q228xRead6⟩⟩,⟨⟨packedWord(15,0,288232303786721280,0x0),true⟩,⟨q228xRead7,q228xRead8⟩⟩,⟨packedWord(15,0,288267026539303477,0x0),packedWord(15,0,288285351733101845,0x0)⟩,⟨q228xRead9,q228xRead7⟩,⟨⟨q228xRead11,⟨q228xRead13,q228xRead14⟩⟩,⟨q228xRead11,⟨q228xRead13,q228xRead14⟩⟩⟩,⟨q228xRead16,q228xRead17⟩,⟨q228xRead19,q228xRead20⟩,⟨⟨packedWord(15,0,288231509676224354,0x0),packedWord(15,0,288233143561048698,0x0)⟩,⟨packedWord(15,0,288251008763472229,0x0),packedWord(15,0,288277234735226492,0x0)⟩,⟨packedWord(15,29,288230377140177801,0x884fa8a92ef3fd7783edad7087ad000000004427d4549779febbc1f6d6b843d6800000002213ea2a4bbcff5de0fb6b5c21eb4),packedWord(15,30,288230376334948413,0x2bac26d0aeb09b42bac26d0aeb09b42bac26d20be520182f948060be520182f948060be5201)⟩,⟨packedWord(15,0,288230376151711744,0x0),true⟩,⟨packedWord(15,44,288239407197778460,0x835a74518b78cafd3ddd939717580c48fa2c9c8942d8b011e1c3d603667927a5fa3d014145ff6445ccd67ce04ca25e08b735606ccde9d10000000000004aafc37d2109df13860530fb8ab974e8165d24f6f0c),true⟩⟩⟩
theorem q228xContractValid : q228xContract.Valid 15 := ⟨⟨q228xRead2Ok,q228xRead4Ok⟩,⟨q228xRead5Ok,q228xRead6Ok⟩,⟨q228xRead7Ok,q228xRead8Ok⟩,⟨q228xRead9Ok,q228xRead7Ok⟩,⟨⟨q228xRead11Ok,⟨q228xRead13Ok,q228xRead14Ok⟩⟩,⟨q228xRead11Ok,⟨q228xRead13Ok,q228xRead14Ok⟩⟩⟩,⟨q228xRead16Ok,q228xRead17Ok⟩,⟨q228xRead19Ok,q228xRead20Ok⟩⟩
theorem q228xCheck : Wide.empty q228xContract 15 .long q228xInput = true := by decide +kernel
theorem q228xDone  : Solved pMiddleThree .long 1 15 q228xInput := Wide.empty_correct q228xContractValid q228xCheck
end FreeOrder.FullInfo.Packed.GenThreeLong
