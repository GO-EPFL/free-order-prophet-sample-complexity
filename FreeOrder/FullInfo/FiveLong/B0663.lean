import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile67584
import FreeOrder.FullInfo.HighGrid.Tile73728
import FreeOrder.FullInfo.HighGrid.Tile79872
import FreeOrder.FullInfo.HighGrid.Tile86016
import FreeOrder.FullInfo.HighGrid.Tile92160
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page33
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.MidFivePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFiveLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q663xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q663xRead1Ok : q663xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q663xRead2 : Source := (q663xRead1.block 20 0x8000600040002000000080006000400020000000800060004000200000008000600040002000000)
private theorem q663xRead2Ok : q663xRead2.Valid 20 Sample.v := (q663xRead1Ok.block (m:=20) (code:=0x8000600040002000000080006000400020000000800060004000200000008000600040002000000) (by decide +kernel))
private def q663xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q663xRead3Ok : q663xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q663xRead4 : Source := (q663xRead3.block 20 0x8000600040002000000080006000400020000000800060004000200000008000600040002000000)
private theorem q663xRead4Ok : q663xRead4.Valid 20 Sample.v := (q663xRead3Ok.block (m:=20) (code:=0x8000600040002000000080006000400020000000800060004000200000008000600040002000000) (by decide +kernel))
private def q663xRead5 : Source := (Grid.page0.discount.pull 20 0x2b95cae572b95cae572b95cae572b95cae572b95cae57)
private theorem q663xRead5Ok : q663xRead5.Valid 20 Sample.v :=
  (Grid.verified0.1.pullFull 20 0x2b95cae572b95cae572b95cae572b95cae572b95cae57)
private def q663xRead6 : Source := (Grid.page0.discount.pull 20 0x2c160b0582c160b0582c160b0582c160b0582c160b058)
private theorem q663xRead6Ok : q663xRead6.Valid 20 Sample.v :=
  (Grid.verified0.1.pullFull 20 0x2c160b0582c160b0582c160b0582c160b0582c160b058)
private def q663xRead7 : Source := (Grid.page5632.discount.pull 20 0x9a4d269349a4d269349a4d269349a4d269349a4d26934)
private theorem q663xRead7Ok : q663xRead7.Valid 20 Sample.v :=
  (Grid.verified5632.1.pullFull 20 0x9a4d269349a4d269349a4d269349a4d269349a4d26934)
private def q663xRead8 : Source := (Grid.page5632.discount.pull 20 0x9acd66b359acd66b359acd66b359acd66b359acd66b35)
private theorem q663xRead8Ok : q663xRead8.Valid 20 Sample.v :=
  (Grid.verified5632.1.pullFull 20 0x9acd66b359acd66b359acd66b359acd66b359acd66b35)
private def q663xRead9 : Source := (Grid.page0.discount.pull 20 0x0)
private theorem q663xRead9Ok : q663xRead9.Valid 20 Sample.v :=
  (Grid.verified0.1.pullFull 20 0x0)
private def q663xRead10 : Source := (((Grid.aux67584.phi.append 256 Grid.aux73728.phi).append 512 (Grid.aux79872.phi.append 256 Grid.aux86016.phi)).append 1024 Grid.aux92160.phi)
private theorem q663xRead10Ok : q663xRead10.Valid 1280 Sample.phi := (((Grid.certified67584.phi.append Grid.certified73728.phi).append (Grid.certified79872.phi.append Grid.certified86016.phi)).append Grid.certified92160.phi)
private def q663xRead11 : Source := (q663xRead10.block 20 0x4cc03cc02cc01cc00cc04cc03cc02cc01cc00cc04cc03cc02cc01cc00cc04cc03cc02cc01cc00cc)
private theorem q663xRead11Ok : q663xRead11.Valid 20 Sample.phi := (q663xRead10Ok.block (m:=20) (code:=0x4cc03cc02cc01cc00cc04cc03cc02cc01cc00cc04cc03cc02cc01cc00cc04cc03cc02cc01cc00cc) (by decide +kernel))
private def q663xRead12 : Source := (((Grid.aux67584.dphi.append 256 Grid.aux73728.dphi).append 512 (Grid.aux79872.dphi.append 256 Grid.aux86016.dphi)).append 1024 Grid.aux92160.dphi)
private theorem q663xRead12Ok : q663xRead12.Valid 1280 Sample.dphi := (((Grid.certified67584.dphi.append Grid.certified73728.dphi).append (Grid.certified79872.dphi.append Grid.certified86016.dphi)).append Grid.certified92160.dphi)
private def q663xRead13 : Source := (q663xRead12.block 20 0x4cc03cc02cc01cc00cc04cc03cc02cc01cc00cc04cc03cc02cc01cc00cc04cc03cc02cc01cc00cc)
private theorem q663xRead13Ok : q663xRead13.Valid 20 Sample.dphi := (q663xRead12Ok.block (m:=20) (code:=0x4cc03cc02cc01cc00cc04cc03cc02cc01cc00cc04cc03cc02cc01cc00cc04cc03cc02cc01cc00cc) (by decide +kernel))
private def q663xRead14 : Source := (q663xRead12.block 20 0x4cd03cd02cd01cd00cd04cd03cd02cd01cd00cd04cd03cd02cd01cd00cd04cd03cd02cd01cd00cd)
private theorem q663xRead14Ok : q663xRead14.Valid 20 Sample.dphi := (q663xRead12Ok.block (m:=20) (code:=0x4cd03cd02cd01cd00cd04cd03cd02cd01cd00cd04cd03cd02cd01cd00cd04cd03cd02cd01cd00cd) (by decide +kernel))
private def q663xRead15 : Source := (((Grid.aux67584.sinc.append 256 Grid.aux73728.sinc).append 512 (Grid.aux79872.sinc.append 256 Grid.aux86016.sinc)).append 1024 Grid.aux92160.sinc)
private theorem q663xRead15Ok : q663xRead15.Valid 1280 Sample.sinc := (((Grid.certified67584.sinc.append Grid.certified73728.sinc).append (Grid.certified79872.sinc.append Grid.certified86016.sinc)).append Grid.certified92160.sinc)
private def q663xRead16 : Source := (q663xRead15.block 20 0x4cc03cc02cc01cc00cc04cc03cc02cc01cc00cc04cc03cc02cc01cc00cc04cc03cc02cc01cc00cc)
private theorem q663xRead16Ok : q663xRead16.Valid 20 Sample.sinc := (q663xRead15Ok.block (m:=20) (code:=0x4cc03cc02cc01cc00cc04cc03cc02cc01cc00cc04cc03cc02cc01cc00cc04cc03cc02cc01cc00cc) (by decide +kernel))
private def q663xRead17 : Source := (q663xRead15.block 20 0x4cd03cd02cd01cd00cd04cd03cd02cd01cd00cd04cd03cd02cd01cd00cd04cd03cd02cd01cd00cd)
private theorem q663xRead17Ok : q663xRead17.Valid 20 Sample.sinc := (q663xRead15Ok.block (m:=20) (code:=0x4cd03cd02cd01cd00cd04cd03cd02cd01cd00cd04cd03cd02cd01cd00cd04cd03cd02cd01cd00cd) (by decide +kernel))
private def q663xRead18 : Source := (((Grid.aux67584.th.append 256 Grid.aux73728.th).append 512 (Grid.aux79872.th.append 256 Grid.aux86016.th)).append 1024 Grid.aux92160.th)
private theorem q663xRead18Ok : q663xRead18.Valid 1280 Sample.th := (((Grid.certified67584.th.append Grid.certified73728.th).append (Grid.certified79872.th.append Grid.certified86016.th)).append Grid.certified92160.th)
private def q663xRead19 : Source := (q663xRead18.block 20 0x4cc03cc02cc01cc00cc04cc03cc02cc01cc00cc04cc03cc02cc01cc00cc04cc03cc02cc01cc00cc)
private theorem q663xRead19Ok : q663xRead19.Valid 20 Sample.th := (q663xRead18Ok.block (m:=20) (code:=0x4cc03cc02cc01cc00cc04cc03cc02cc01cc00cc04cc03cc02cc01cc00cc04cc03cc02cc01cc00cc) (by decide +kernel))
private def q663xRead20 : Source := (q663xRead18.block 20 0x4cd03cd02cd01cd00cd04cd03cd02cd01cd00cd04cd03cd02cd01cd00cd04cd03cd02cd01cd00cd)
private theorem q663xRead20Ok : q663xRead20.Valid 20 Sample.th := (q663xRead18Ok.block (m:=20) (code:=0x4cd03cd02cd01cd00cd04cd03cd02cd01cd00cd04cd03cd02cd01cd00cd04cd03cd02cd01cd00cd) (by decide +kernel))
def q663xInput : Cubes := ⟨⟨⟨packedWord(20,43,288248518093570048,0xc00000000012000000000180000000001800000000000000000001800000000024000000000300000000003000000000000000000003000000000048000000000600000000006000000000000000000006000000000090000000000c0000000000c00000000000000000000),true⟩,⟨packedWord(20,43,288250167361011712,0xc00000000012000000000180000000001800000000000000000001800000000024000000000300000000003000000000000000000003000000000048000000000600000000006000000000000000000006000000000090000000000c0000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(20,0,288230422331200110,0x0),true⟩,⟨packedWord(20,0,288230436624851272,0x0),true⟩⟩,⟨⟨packedWord(20,53,289056040664694784,0xa40c8000000005206400000000290320000000014819000000000a40c80000000023274000000001193a0000000008c9d000000000464e800000000232740000000005dbe0000000002edf000000000176f8000000000bb7c0000000005dbe000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(20,54,289880605666050048,0xa40c80000000029032000000000a40c80000000029032000000000a40c8000000001193a000000000464e8000000001193a000000000464e8000000001193a000000000176f80000000005dbe000000000176f80000000005dbe000000000176f80000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(20,0,288230376151711744,0x0),true⟩,⟨packedWord(20,0,288231475663339520,0x0),true⟩⟩⟩
def q663xContract : ContractData := ⟨⟨q663xRead2,q663xRead4⟩,⟨⟨packedWord(20,0,288230399505596416,0x0),true⟩,⟨q663xRead5,q663xRead6⟩⟩,⟨⟨packedWord(20,0,288231970658320384,0x0),true⟩,⟨q663xRead7,q663xRead8⟩⟩,⟨packedWord(20,0,288250367272216656,0x0),packedWord(20,0,288256554999992461,0x0)⟩,⟨q663xRead9,q663xRead7⟩,⟨⟨q663xRead11,⟨q663xRead13,q663xRead14⟩⟩,⟨q663xRead11,⟨q663xRead13,q663xRead14⟩⟩⟩,⟨q663xRead16,q663xRead17⟩,⟨q663xRead19,q663xRead20⟩,⟨⟨packedWord(20,0,288231475663339520,0x0),packedWord(20,0,288231475663339520,0x0)⟩,⟨packedWord(20,0,288240371711964117,0x0),packedWord(20,0,288251581764714309,0x0)⟩,⟨packedWord(20,30,288230378199600362,0x8b2bd8b4aecbbede6e84f2b1034a6c000000022caf62d2bb2efb79ba13cac40d29b000000008b2bd8b4aecbbede6e84f2b1034a6c000000022caf62d2bb2efb79ba13cac40d29b),packedWord(20,31,288230376334948413,0x2bac26d057584da0aeb09b415d613682bac26d105f2900a0be5201417ca40282f9480505f2900cc59b97c98b372f93166e5f262cdcbe4c59b97c)⟩,⟨packedWord(20,0,288230376151711744,0x0),true⟩,⟨packedWord(20,44,288236721132777173,0xa8ab6187f4db1cf1103718bbfb1b95005c7655b28f7ed454630c76e5c3d487ab5362b3d414a1169e5512e77971f7d4b6d187b1d4741118263397b37542ac5ba4be9c2fdc12e48e23591902c9c93c097e0cacc00000000000033bafa37c506d4e3fc4770adea9f14c60f71f8fd876),true⟩⟩⟩
theorem q663xContractValid : q663xContract.Valid 20 := ⟨⟨q663xRead2Ok,q663xRead4Ok⟩,⟨q663xRead5Ok,q663xRead6Ok⟩,⟨q663xRead7Ok,q663xRead8Ok⟩,⟨q663xRead9Ok,q663xRead7Ok⟩,⟨⟨q663xRead11Ok,⟨q663xRead13Ok,q663xRead14Ok⟩⟩,⟨q663xRead11Ok,⟨q663xRead13Ok,q663xRead14Ok⟩⟩⟩,⟨q663xRead16Ok,q663xRead17Ok⟩,⟨q663xRead19Ok,q663xRead20Ok⟩⟩
theorem q663xCheck : Wide.empty q663xContract 20 .long q663xInput = true := by decide +kernel
theorem q663xDone  : Solved pMidFive .long 1 20 q663xInput := Wide.empty_correct q663xContractValid q663xCheck
end FreeOrder.FullInfo.Packed.GenFiveLong
