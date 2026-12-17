import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile68096
import FreeOrder.FullInfo.HighGrid.Tile74240
import FreeOrder.FullInfo.HighGrid.Tile80384
import FreeOrder.FullInfo.HighGrid.Tile86528
import FreeOrder.FullInfo.HighGrid.Tile92672
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page33
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.MidSixPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSixLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q842xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q842xRead1Ok : q842xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q842xRead2 : Source := (q842xRead1.block 23 0x8000600040002000000080006000400020000000800060004000200000008000600040002000000040002000000)
private theorem q842xRead2Ok : q842xRead2.Valid 23 Sample.v := (q842xRead1Ok.block (m:=23) (code:=0x8000600040002000000080006000400020000000800060004000200000008000600040002000000040002000000) (by decide +kernel))
private def q842xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q842xRead3Ok : q842xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q842xRead4 : Source := (q842xRead3.block 23 0x8000600040002000000080006000400020000000800060004000200000008000600040002000000040002000000)
private theorem q842xRead4Ok : q842xRead4.Valid 23 Sample.v := (q842xRead3Ok.block (m:=23) (code:=0x8000600040002000000080006000400020000000800060004000200000008000600040002000000040002000000) (by decide +kernel))
private def q842xRead5 : Source := (Grid.page0.discount.pull 23 0x1cce673399cce673399cce673399cce673399cce673399cce673)
private theorem q842xRead5Ok : q842xRead5.Valid 23 Sample.v :=
  (Grid.verified0.1.pullFull 23 0x1cce673399cce673399cce673399cce673399cce673399cce673)
private def q842xRead6 : Source := (Grid.page0.discount.pull 23 0x1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e874)
private theorem q842xRead6Ok : q842xRead6.Valid 23 Sample.v :=
  (Grid.verified0.1.pullFull 23 0x1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e874)
private def q842xRead7 : Source := (Grid.page5120.discount.pull 23 0x58ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763)
private theorem q842xRead7Ok : q842xRead7.Valid 23 Sample.v :=
  (Grid.verified5120.1.pullFull 23 0x58ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763)
private def q842xRead8 : Source := (Grid.page5120.discount.pull 23 0x592c964b2592c964b2592c964b2592c964b2592c964b2592c964)
private theorem q842xRead8Ok : q842xRead8.Valid 23 Sample.v :=
  (Grid.verified5120.1.pullFull 23 0x592c964b2592c964b2592c964b2592c964b2592c964b2592c964)
private def q842xRead9 : Source := (Grid.page0.discount.pull 23 0x0)
private theorem q842xRead9Ok : q842xRead9.Valid 23 Sample.v :=
  (Grid.verified0.1.pullFull 23 0x0)
private def q842xRead10 : Source := (((Grid.aux68096.phi.append 256 Grid.aux74240.phi).append 512 (Grid.aux80384.phi.append 256 Grid.aux86528.phi)).append 1024 Grid.aux92672.phi)
private theorem q842xRead10Ok : q842xRead10.Valid 1280 Sample.phi := (((Grid.certified68096.phi.append Grid.certified74240.phi).append (Grid.certified80384.phi.append Grid.certified86528.phi)).append Grid.certified92672.phi)
private def q842xRead11 : Source := (q842xRead10.block 23 0x49d039d029d019d009d049d039d029d019d009d049d039d029d019d009d049d039d029d019d009d029d019d009d)
private theorem q842xRead11Ok : q842xRead11.Valid 23 Sample.phi := (q842xRead10Ok.block (m:=23) (code:=0x49d039d029d019d009d049d039d029d019d009d049d039d029d019d009d049d039d029d019d009d029d019d009d) (by decide +kernel))
private def q842xRead12 : Source := (((Grid.aux68096.dphi.append 256 Grid.aux74240.dphi).append 512 (Grid.aux80384.dphi.append 256 Grid.aux86528.dphi)).append 1024 Grid.aux92672.dphi)
private theorem q842xRead12Ok : q842xRead12.Valid 1280 Sample.dphi := (((Grid.certified68096.dphi.append Grid.certified74240.dphi).append (Grid.certified80384.dphi.append Grid.certified86528.dphi)).append Grid.certified92672.dphi)
private def q842xRead13 : Source := (q842xRead12.block 23 0x49d039d029d019d009d049d039d029d019d009d049d039d029d019d009d049d039d029d019d009d029d019d009d)
private theorem q842xRead13Ok : q842xRead13.Valid 23 Sample.dphi := (q842xRead12Ok.block (m:=23) (code:=0x49d039d029d019d009d049d039d029d019d009d049d039d029d019d009d049d039d029d019d009d029d019d009d) (by decide +kernel))
private def q842xRead14 : Source := (q842xRead12.block 23 0x49e039e029e019e009e049e039e029e019e009e049e039e029e019e009e049e039e029e019e009e029e019e009e)
private theorem q842xRead14Ok : q842xRead14.Valid 23 Sample.dphi := (q842xRead12Ok.block (m:=23) (code:=0x49e039e029e019e009e049e039e029e019e009e049e039e029e019e009e049e039e029e019e009e029e019e009e) (by decide +kernel))
private def q842xRead15 : Source := (((Grid.aux68096.sinc.append 256 Grid.aux74240.sinc).append 512 (Grid.aux80384.sinc.append 256 Grid.aux86528.sinc)).append 1024 Grid.aux92672.sinc)
private theorem q842xRead15Ok : q842xRead15.Valid 1280 Sample.sinc := (((Grid.certified68096.sinc.append Grid.certified74240.sinc).append (Grid.certified80384.sinc.append Grid.certified86528.sinc)).append Grid.certified92672.sinc)
private def q842xRead16 : Source := (q842xRead15.block 23 0x49d039d029d019d009d049d039d029d019d009d049d039d029d019d009d049d039d029d019d009d029d019d009d)
private theorem q842xRead16Ok : q842xRead16.Valid 23 Sample.sinc := (q842xRead15Ok.block (m:=23) (code:=0x49d039d029d019d009d049d039d029d019d009d049d039d029d019d009d049d039d029d019d009d029d019d009d) (by decide +kernel))
private def q842xRead17 : Source := (q842xRead15.block 23 0x49e039e029e019e009e049e039e029e019e009e049e039e029e019e009e049e039e029e019e009e029e019e009e)
private theorem q842xRead17Ok : q842xRead17.Valid 23 Sample.sinc := (q842xRead15Ok.block (m:=23) (code:=0x49e039e029e019e009e049e039e029e019e009e049e039e029e019e009e049e039e029e019e009e029e019e009e) (by decide +kernel))
private def q842xRead18 : Source := (((Grid.aux68096.th.append 256 Grid.aux74240.th).append 512 (Grid.aux80384.th.append 256 Grid.aux86528.th)).append 1024 Grid.aux92672.th)
private theorem q842xRead18Ok : q842xRead18.Valid 1280 Sample.th := (((Grid.certified68096.th.append Grid.certified74240.th).append (Grid.certified80384.th.append Grid.certified86528.th)).append Grid.certified92672.th)
private def q842xRead19 : Source := (q842xRead18.block 23 0x49d039d029d019d009d049d039d029d019d009d049d039d029d019d009d049d039d029d019d009d029d019d009d)
private theorem q842xRead19Ok : q842xRead19.Valid 23 Sample.th := (q842xRead18Ok.block (m:=23) (code:=0x49d039d029d019d009d049d039d029d019d009d049d039d029d019d009d049d039d029d019d009d029d019d009d) (by decide +kernel))
private def q842xRead20 : Source := (q842xRead18.block 23 0x49e039e029e019e009e049e039e029e019e009e049e039e029e019e009e049e039e029e019e009e029e019e009e)
private theorem q842xRead20Ok : q842xRead20.Valid 23 Sample.th := (q842xRead18Ok.block (m:=23) (code:=0x49e039e029e019e009e049e039e029e019e009e049e039e029e019e009e049e039e029e019e009e029e019e009e) (by decide +kernel))
def q842xInput : Cubes := ⟨⟨⟨packedWord(23,43,288248518093570048,0x1800000000024000000000300000000003000000000000000000003000000000048000000000600000000006000000000000000000006000000000090000000000c0000000000c00000000000000000000c00000000012000000000180000000001800000000000000000000c0000000000c00000000000000000000),true⟩,⟨packedWord(23,43,288250167361011712,0x1800000000024000000000300000000003000000000000000000003000000000048000000000600000000006000000000000000000006000000000090000000000c0000000000c00000000000000000000c00000000012000000000180000000001800000000000000000000c0000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(23,0,288230436624851271,0x0),true⟩,⟨packedWord(23,0,288230452018014061,0x0),true⟩⟩,⟨⟨packedWord(23,53,288643758164017152,0x57e22000000002bf110000000015f88800000000afc440000000057e220000000014819000000000a40c8000000005206400000000290320000000014819000000000464e80000000023274000000001193a0000000008c9d000000000464e8000000000bb7c0000000005dbe0000000002edf000000000176f8000000000bb7c000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(23,54,289056040664694784,0x2bf11000000000afc44000000002bf11000000000afc44000000002bf11000000000520640000000014819000000000520640000000014819000000000520640000000008c9d000000000232740000000008c9d000000000232740000000008c9d0000000000bb7c0000000002edf0000000000bb7c0000000002edf0000000000bb7c0000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(23,0,288230376151711744,0x0),true⟩,⟨packedWord(23,0,288231475663339520,0x0),true⟩⟩⟩
def q842xContract : ContractData := ⟨⟨q842xRead2,q842xRead4⟩,⟨⟨packedWord(23,0,288230407021789184,0x0),true⟩,⟨q842xRead5,q842xRead6⟩⟩,⟨⟨packedWord(23,0,288231845835833344,0x0),true⟩,⟨q842xRead7,q842xRead8⟩⟩,⟨packedWord(23,0,288246311102838836,0x0),packedWord(23,0,288250367272216987,0x0)⟩,⟨q842xRead9,q842xRead7⟩,⟨⟨q842xRead11,⟨q842xRead13,q842xRead14⟩⟩,⟨q842xRead11,⟨q842xRead13,q842xRead14⟩⟩⟩,⟨q842xRead16,q842xRead17⟩,⟨q842xRead19,q842xRead20⟩,⟨⟨packedWord(23,0,288231475663339520,0x0),packedWord(23,0,288231475663339520,0x0)⟩,⟨packedWord(23,0,288238343627275237,0x0),packedWord(23,0,288246207955253259,0x0)⟩,⟨packedWord(23,30,288230378820037154,0x2d17326d843e13d9d9d4a1b9447bf500000000b45cc9b610f84f67675286e511efd400000002d17326d843e13d9d9d4a1b9447bf500000000b45cc9b610f84f67675286e511efd5843e13d9d9d4a1b9447bf5),packedWord(23,32,288230376334948413,0xaeb09b40aeb09b40aeb09b40aeb09b40aeb09b420be520120be520120be520120be520120be52014c59b97c4c59b97c4c59b97c4c59b97c4c59b97ca363fe92a363fe92a363fe92)⟩,⟨packedWord(23,0,288230376151711744,0x0),true⟩,⟨packedWord(23,44,288235183960254155,0xbe623c82f8dc773befa04cd18a11f4e4bdcda0347c4ee9a8aae4a3572253494694788ee5ba0a77fb10746fc387b0f09387490bf7dee9173c3e34cedd240c740503bb45d2bc6baa04b7b11bbb9251e2ce6f4da16232372b4d195865098ff1ce9eaa06a520ea6246e6625723d4498d0000000000002d4e3d7aac060993da3b1),true⟩⟩⟩
theorem q842xContractValid : q842xContract.Valid 23 := ⟨⟨q842xRead2Ok,q842xRead4Ok⟩,⟨q842xRead5Ok,q842xRead6Ok⟩,⟨q842xRead7Ok,q842xRead8Ok⟩,⟨q842xRead9Ok,q842xRead7Ok⟩,⟨⟨q842xRead11Ok,⟨q842xRead13Ok,q842xRead14Ok⟩⟩,⟨q842xRead11Ok,⟨q842xRead13Ok,q842xRead14Ok⟩⟩⟩,⟨q842xRead16Ok,q842xRead17Ok⟩,⟨q842xRead19Ok,q842xRead20Ok⟩⟩
theorem q842xCheck : Wide.empty q842xContract 23 .long q842xInput = true := by decide +kernel
theorem q842xDone  : Solved pMidSix .long 1 23 q842xInput := Wide.empty_correct q842xContractValid q842xCheck
end FreeOrder.FullInfo.Packed.GenSixLong
