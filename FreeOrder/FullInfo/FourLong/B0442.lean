import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile67072
import FreeOrder.FullInfo.HighGrid.Tile73216
import FreeOrder.FullInfo.HighGrid.Tile79360
import FreeOrder.FullInfo.HighGrid.Tile85504
import FreeOrder.FullInfo.HighGrid.Tile91648
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page33
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.MiddleFour
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFourLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q442xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q442xRead1Ok : q442xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q442xRead2 : Source := (q442xRead1.block 20 0x8000600040002000000080006000400020000000800060004000200000008000600040002000000)
private theorem q442xRead2Ok : q442xRead2.Valid 20 Sample.v := (q442xRead1Ok.block (m:=20) (code:=0x8000600040002000000080006000400020000000800060004000200000008000600040002000000) (by decide +kernel))
private def q442xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q442xRead3Ok : q442xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q442xRead4 : Source := (q442xRead3.block 20 0x8000600040002000000080006000400020000000800060004000200000008000600040002000000)
private theorem q442xRead4Ok : q442xRead4.Valid 20 Sample.v := (q442xRead3Ok.block (m:=20) (code:=0x8000600040002000000080006000400020000000800060004000200000008000600040002000000) (by decide +kernel))
private def q442xRead5 : Source := (Grid.page0.discount.pull 20 0x1f0f87c3e1f0f87c3e1f0f87c3e1f0f87c3e1f0f87c3e)
private theorem q442xRead5Ok : q442xRead5.Valid 20 Sample.v :=
  (Grid.verified0.1.pullFull 20 0x1f0f87c3e1f0f87c3e1f0f87c3e1f0f87c3e1f0f87c3e)
private def q442xRead6 : Source := (Grid.page0.discount.pull 20 0x1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f)
private theorem q442xRead6Ok : q442xRead6.Valid 20 Sample.v :=
  (Grid.verified0.1.pullFull 20 0x1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f)
private def q442xRead7 : Source := (Grid.page6144.discount.pull 20 0xae572b95cae572b95cae572b95cae572b95cae572b95c)
private theorem q442xRead7Ok : q442xRead7.Valid 20 Sample.v :=
  (Grid.verified6144.1.pullFull 20 0xae572b95cae572b95cae572b95cae572b95cae572b95c)
private def q442xRead8 : Source := (Grid.page6144.discount.pull 20 0xaed76bb5daed76bb5daed76bb5daed76bb5daed76bb5d)
private theorem q442xRead8Ok : q442xRead8.Valid 20 Sample.v :=
  (Grid.verified6144.1.pullFull 20 0xaed76bb5daed76bb5daed76bb5daed76bb5daed76bb5d)
private def q442xRead9 : Source := (Grid.page0.discount.pull 20 0xae572b95cae572b95cae572b95cae572b95cae572b95c)
private theorem q442xRead9Ok : q442xRead9.Valid 20 Sample.v :=
  (Grid.verified0.1.pullFull 20 0xae572b95cae572b95cae572b95cae572b95cae572b95c)
private def q442xRead10 : Source := (((Grid.aux67072.phi.append 256 Grid.aux73216.phi).append 512 (Grid.aux79360.phi.append 256 Grid.aux85504.phi)).append 1024 Grid.aux91648.phi)
private theorem q442xRead10Ok : q442xRead10.Valid 1280 Sample.phi := (((Grid.certified67072.phi.append Grid.certified73216.phi).append (Grid.certified79360.phi.append Grid.certified85504.phi)).append Grid.certified91648.phi)
private def q442xRead11 : Source := (q442xRead10.block 20 0x4a403a402a401a400a404a403a402a401a400a404a403a402a401a400a404a403a402a401a400a4)
private theorem q442xRead11Ok : q442xRead11.Valid 20 Sample.phi := (q442xRead10Ok.block (m:=20) (code:=0x4a403a402a401a400a404a403a402a401a400a404a403a402a401a400a404a403a402a401a400a4) (by decide +kernel))
private def q442xRead12 : Source := (((Grid.aux67072.dphi.append 256 Grid.aux73216.dphi).append 512 (Grid.aux79360.dphi.append 256 Grid.aux85504.dphi)).append 1024 Grid.aux91648.dphi)
private theorem q442xRead12Ok : q442xRead12.Valid 1280 Sample.dphi := (((Grid.certified67072.dphi.append Grid.certified73216.dphi).append (Grid.certified79360.dphi.append Grid.certified85504.dphi)).append Grid.certified91648.dphi)
private def q442xRead13 : Source := (q442xRead12.block 20 0x4a403a402a401a400a404a403a402a401a400a404a403a402a401a400a404a403a402a401a400a4)
private theorem q442xRead13Ok : q442xRead13.Valid 20 Sample.dphi := (q442xRead12Ok.block (m:=20) (code:=0x4a403a402a401a400a404a403a402a401a400a404a403a402a401a400a404a403a402a401a400a4) (by decide +kernel))
private def q442xRead14 : Source := (q442xRead12.block 20 0x4a503a502a501a500a504a503a502a501a500a504a503a502a501a500a504a503a502a501a500a5)
private theorem q442xRead14Ok : q442xRead14.Valid 20 Sample.dphi := (q442xRead12Ok.block (m:=20) (code:=0x4a503a502a501a500a504a503a502a501a500a504a503a502a501a500a504a503a502a501a500a5) (by decide +kernel))
private def q442xRead15 : Source := (((Grid.aux67072.sinc.append 256 Grid.aux73216.sinc).append 512 (Grid.aux79360.sinc.append 256 Grid.aux85504.sinc)).append 1024 Grid.aux91648.sinc)
private theorem q442xRead15Ok : q442xRead15.Valid 1280 Sample.sinc := (((Grid.certified67072.sinc.append Grid.certified73216.sinc).append (Grid.certified79360.sinc.append Grid.certified85504.sinc)).append Grid.certified91648.sinc)
private def q442xRead16 : Source := (q442xRead15.block 20 0x4a403a402a401a400a404a403a402a401a400a404a403a402a401a400a404a403a402a401a400a4)
private theorem q442xRead16Ok : q442xRead16.Valid 20 Sample.sinc := (q442xRead15Ok.block (m:=20) (code:=0x4a403a402a401a400a404a403a402a401a400a404a403a402a401a400a404a403a402a401a400a4) (by decide +kernel))
private def q442xRead17 : Source := (q442xRead15.block 20 0x4a503a502a501a500a504a503a502a501a500a504a503a502a501a500a504a503a502a501a500a5)
private theorem q442xRead17Ok : q442xRead17.Valid 20 Sample.sinc := (q442xRead15Ok.block (m:=20) (code:=0x4a503a502a501a500a504a503a502a501a500a504a503a502a501a500a504a503a502a501a500a5) (by decide +kernel))
private def q442xRead18 : Source := (((Grid.aux67072.th.append 256 Grid.aux73216.th).append 512 (Grid.aux79360.th.append 256 Grid.aux85504.th)).append 1024 Grid.aux91648.th)
private theorem q442xRead18Ok : q442xRead18.Valid 1280 Sample.th := (((Grid.certified67072.th.append Grid.certified73216.th).append (Grid.certified79360.th.append Grid.certified85504.th)).append Grid.certified91648.th)
private def q442xRead19 : Source := (q442xRead18.block 20 0x4a403a402a401a400a404a403a402a401a400a404a403a402a401a400a404a403a402a401a400a4)
private theorem q442xRead19Ok : q442xRead19.Valid 20 Sample.th := (q442xRead18Ok.block (m:=20) (code:=0x4a403a402a401a400a404a403a402a401a400a404a403a402a401a400a404a403a402a401a400a4) (by decide +kernel))
private def q442xRead20 : Source := (q442xRead18.block 20 0x4a503a502a501a500a504a503a502a501a500a504a503a502a501a500a504a503a502a501a500a5)
private theorem q442xRead20Ok : q442xRead20.Valid 20 Sample.th := (q442xRead18Ok.block (m:=20) (code:=0x4a503a502a501a500a504a503a502a501a500a504a503a502a501a500a504a503a502a501a500a5) (by decide +kernel))
def q442xInput : Cubes := ⟨⟨⟨packedWord(20,43,288248518093570048,0xc00000000012000000000180000000001800000000000000000001800000000024000000000300000000003000000000000000000003000000000048000000000600000000006000000000000000000006000000000090000000000c0000000000c00000000000000000000),true⟩,⟨packedWord(20,43,288250167361011712,0xc00000000012000000000180000000001800000000000000000001800000000024000000000300000000003000000000000000000003000000000048000000000600000000006000000000000000000006000000000090000000000c0000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(20,0,288230409137060577,0x0),true⟩,⟨packedWord(20,0,288230422331200111,0x0),true⟩⟩,⟨⟨packedWord(20,53,289056040664694784,0xa40c8000000005206400000000290320000000014819000000000a40c80000000023274000000001193a0000000008c9d000000000464e800000000232740000000005dbe0000000002edf000000000176f8000000000bb7c0000000005dbe000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(20,54,289880605666050048,0xa40c80000000029032000000000a40c80000000029032000000000a40c8000000001193a000000000464e8000000001193a000000000464e8000000001193a000000000176f80000000005dbe000000000176f80000000005dbe000000000176f80000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(20,0,288230376151711744,0x0),true⟩,⟨packedWord(20,0,288231475663339520,0x0),true⟩⟩⟩
def q442xContract : ContractData := ⟨⟨q442xRead2,q442xRead4⟩,⟨⟨packedWord(20,0,288230392794710016,0x0),true⟩,⟨q442xRead5,q442xRead6⟩⟩,⟨⟨packedWord(20,0,288232118834692096,0x0),true⟩,⟨q442xRead7,q442xRead8⟩⟩,⟨packedWord(20,0,288256554999991893,0x0),packedWord(20,0,288267026539304589,0x0)⟩,⟨q442xRead9,q442xRead7⟩,⟨⟨q442xRead11,⟨q442xRead13,q442xRead14⟩⟩,⟨q442xRead11,⟨q442xRead13,q442xRead14⟩⟩⟩,⟨q442xRead16,q442xRead17⟩,⟨q442xRead19,q442xRead20⟩,⟨⟨packedWord(20,0,288231523875639418,0x0),packedWord(20,0,288237412158513725,0x0)⟩,⟨packedWord(20,0,288244021286479805,0x0),packedWord(20,0,288260792526885643,0x0)⟩,⟨packedWord(20,30,288230377623283965,0x64a66d83636912d6083985803e01b8000000019299b60d8da44b5820e61600f806e0000000064a66d83636912d6083985803e01b8000000019299b60d8da44b5820e61600f806e),packedWord(20,31,288230376334948413,0x2bac26d057584da0aeb09b415d613682bac26d105f2900a0be5201417ca40282f9480505f2900cc59b97c98b372f93166e5f262cdcbe4c59b97c)⟩,⟨packedWord(20,0,288230376151711744,0x0),true⟩,⟨packedWord(20,44,288236740178113724,0xa92cfd6708ab2668fd2530bcacc80fbacc836c740ce5d54cf0bcafe5c842961fb2630a2f304c76a4e2f7b4d9727726957af7bb845394472650f2877192aee074b0e93011779008235d6d5aaac13c6255976c90000000000003436dbb23506e5e4dbabe0afae60943b0f9c0ce76b5),true⟩⟩⟩
theorem q442xContractValid : q442xContract.Valid 20 := ⟨⟨q442xRead2Ok,q442xRead4Ok⟩,⟨q442xRead5Ok,q442xRead6Ok⟩,⟨q442xRead7Ok,q442xRead8Ok⟩,⟨q442xRead9Ok,q442xRead7Ok⟩,⟨⟨q442xRead11Ok,⟨q442xRead13Ok,q442xRead14Ok⟩⟩,⟨q442xRead11Ok,⟨q442xRead13Ok,q442xRead14Ok⟩⟩⟩,⟨q442xRead16Ok,q442xRead17Ok⟩,⟨q442xRead19Ok,q442xRead20Ok⟩⟩
theorem q442xCheck : Wide.empty q442xContract 20 .long q442xInput = true := by decide +kernel
theorem q442xDone  : Solved pMiddleFour .long 1 20 q442xInput := Wide.empty_correct q442xContractValid q442xCheck
end FreeOrder.FullInfo.Packed.GenFourLong
