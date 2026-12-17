import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile64512
import FreeOrder.FullInfo.HighGrid.Tile70656
import FreeOrder.FullInfo.HighGrid.Tile76800
import FreeOrder.FullInfo.HighGrid.Tile82944
import FreeOrder.FullInfo.HighGrid.Tile88576
import FreeOrder.FullInfo.HighGrid.Tile89088
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page33
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOnePost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q28xRead1 : Source := (((Grid.page79872.discount.append 512 Grid.page92160.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page67584.discount)).append 2048 Grid.page73728.discount)
private theorem q28xRead1Ok : q28xRead1.Valid 2560 Sample.v := (((Grid.verified79872.1.append Grid.verified92160.1).append (Grid.verified86016.1.append Grid.verified67584.1)).append Grid.verified73728.1)
private def q28xRead2 : Source := (q28xRead1.block 11 0x2000400000008000600080006000200040002000000)
private theorem q28xRead2Ok : q28xRead2.Valid 11 Sample.v := (q28xRead1Ok.block (m:=11) (code:=0x2000400000008000600080006000200040002000000) (by decide +kernel))
private def q28xRead3 : Source := (((Grid.page86016.discount.append 512 Grid.page98304.discount).append 1024 (Grid.page92160.discount.append 512 Grid.page73728.discount)).append 2048 Grid.page79872.discount)
private theorem q28xRead3Ok : q28xRead3.Valid 2560 Sample.v := (((Grid.verified86016.1.append Grid.verified98304.1).append (Grid.verified92160.1.append Grid.verified73728.1)).append Grid.verified79872.1)
private def q28xRead4 : Source := (q28xRead3.block 11 0x2000400000008000600080006000200040002000000)
private theorem q28xRead4Ok : q28xRead4.Valid 11 Sample.v := (q28xRead3Ok.block (m:=11) (code:=0x2000400000008000600080006000200040002000000) (by decide +kernel))
private def q28xRead5 : Source := (Grid.page0.discount.pull 11 0x30180c06030180c090481e12)
private theorem q28xRead5Ok : q28xRead5.Valid 11 Sample.v :=
  (Grid.verified0.1.pullFull 11 0x30180c06030180c090481e12)
private def q28xRead6 : Source := (Grid.page0.discount.pull 11 0x341a0d068341a0d0984c2013)
private theorem q28xRead6Ok : q28xRead6.Valid 11 Sample.v :=
  (Grid.verified0.1.pullFull 11 0x341a0d068341a0d0984c2013)
private def q28xRead7 : Source := (((Grid.page8704.discount.slice 353 1).append 1 (Grid.page9216.discount.slice 431 1)).append 2 (Grid.page8704.discount.pull 9 0x161b0d86c361b0d86c361))
private theorem q28xRead7Ok : q28xRead7.Valid 11 Sample.v :=
  (((Grid.verified8704.1.slice (i:=353) (m:=1) (by decide +kernel)).append (Grid.verified9216.1.slice (i:=431) (m:=1) (by decide +kernel))).append (Grid.verified8704.1.pullFull 9 0x161b0d86c361b0d86c361))
private def q28xRead8 : Source := (((Grid.page8704.discount.slice 354 1).append 1 (Grid.page9216.discount.slice 432 1)).append 2 (Grid.page8704.discount.pull 9 0x162b158ac562b158ac562))
private theorem q28xRead8Ok : q28xRead8.Valid 11 Sample.v :=
  (((Grid.verified8704.1.slice (i:=354) (m:=1) (by decide +kernel)).append (Grid.verified9216.1.slice (i:=432) (m:=1) (by decide +kernel))).append (Grid.verified8704.1.pullFull 9 0x162b158ac562b158ac562))
private def q28xRead9 : Source := (((Grid.page2560.discount.slice 353 1).append 1 (Grid.page3072.discount.slice 431 1)).append 2 (Grid.page2560.discount.pull 9 0x161b0d86c361b0d86c361))
private theorem q28xRead9Ok : q28xRead9.Valid 11 Sample.v :=
  (((Grid.verified2560.1.slice (i:=353) (m:=1) (by decide +kernel)).append (Grid.verified3072.1.slice (i:=431) (m:=1) (by decide +kernel))).append (Grid.verified2560.1.pullFull 9 0x161b0d86c361b0d86c361))
private def q28xRead10 : Source := (((Grid.aux76800.phi.append 256 Grid.aux88576.phi).append 512 (Grid.aux82944.phi.append 256 Grid.aux89088.phi)).append 1024 (Grid.aux64512.phi.append 256 Grid.aux70656.phi))
private theorem q28xRead10Ok : q28xRead10.Valid 1536 Sample.phi := (((Grid.certified76800.phi.append Grid.certified88576.phi).append (Grid.certified82944.phi.append Grid.certified89088.phi)).append (Grid.certified64512.phi.append Grid.certified70656.phi))
private def q28xRead11 : Source := (q28xRead10.block 11 0x39f029f009f059f049f059f049f039f029f0151009f)
private theorem q28xRead11Ok : q28xRead11.Valid 11 Sample.phi := (q28xRead10Ok.block (m:=11) (code:=0x39f029f009f059f049f059f049f039f029f0151009f) (by decide +kernel))
private def q28xRead12 : Source := (((Grid.aux76800.dphi.append 256 Grid.aux88576.dphi).append 512 (Grid.aux82944.dphi.append 256 Grid.aux89088.dphi)).append 1024 (Grid.aux64512.dphi.append 256 Grid.aux70656.dphi))
private theorem q28xRead12Ok : q28xRead12.Valid 1536 Sample.dphi := (((Grid.certified76800.dphi.append Grid.certified88576.dphi).append (Grid.certified82944.dphi.append Grid.certified89088.dphi)).append (Grid.certified64512.dphi.append Grid.certified70656.dphi))
private def q28xRead13 : Source := (q28xRead12.block 11 0x39f029f009f059f049f059f049f039f029f0151009f)
private theorem q28xRead13Ok : q28xRead13.Valid 11 Sample.dphi := (q28xRead12Ok.block (m:=11) (code:=0x39f029f009f059f049f059f049f039f029f0151009f) (by decide +kernel))
private def q28xRead14 : Source := (q28xRead12.block 11 0x3a002a000a005a004a005a004a003a002a0015200a0)
private theorem q28xRead14Ok : q28xRead14.Valid 11 Sample.dphi := (q28xRead12Ok.block (m:=11) (code:=0x3a002a000a005a004a005a004a003a002a0015200a0) (by decide +kernel))
private def q28xRead15 : Source := (((Grid.aux76800.sinc.append 256 Grid.aux88576.sinc).append 512 (Grid.aux82944.sinc.append 256 Grid.aux89088.sinc)).append 1024 (Grid.aux64512.sinc.append 256 Grid.aux70656.sinc))
private theorem q28xRead15Ok : q28xRead15.Valid 1536 Sample.sinc := (((Grid.certified76800.sinc.append Grid.certified88576.sinc).append (Grid.certified82944.sinc.append Grid.certified89088.sinc)).append (Grid.certified64512.sinc.append Grid.certified70656.sinc))
private def q28xRead16 : Source := (q28xRead15.block 11 0x39f029f009f059f049f059f049f039f029f0151009f)
private theorem q28xRead16Ok : q28xRead16.Valid 11 Sample.sinc := (q28xRead15Ok.block (m:=11) (code:=0x39f029f009f059f049f059f049f039f029f0151009f) (by decide +kernel))
private def q28xRead17 : Source := (q28xRead15.block 11 0x3a002a000a005a004a005a004a003a002a0015200a0)
private theorem q28xRead17Ok : q28xRead17.Valid 11 Sample.sinc := (q28xRead15Ok.block (m:=11) (code:=0x3a002a000a005a004a005a004a003a002a0015200a0) (by decide +kernel))
private def q28xRead18 : Source := (((Grid.aux76800.th.append 256 Grid.aux88576.th).append 512 (Grid.aux82944.th.append 256 Grid.aux89088.th)).append 1024 (Grid.aux64512.th.append 256 Grid.aux70656.th))
private theorem q28xRead18Ok : q28xRead18.Valid 1536 Sample.th := (((Grid.certified76800.th.append Grid.certified88576.th).append (Grid.certified82944.th.append Grid.certified89088.th)).append (Grid.certified64512.th.append Grid.certified70656.th))
private def q28xRead19 : Source := (q28xRead18.block 11 0x39f029f009f059f049f059f049f039f029f0151009f)
private theorem q28xRead19Ok : q28xRead19.Valid 11 Sample.th := (q28xRead18Ok.block (m:=11) (code:=0x39f029f009f059f049f059f049f039f029f0151009f) (by decide +kernel))
private def q28xRead20 : Source := (q28xRead18.block 11 0x3a002a000a005a004a005a004a003a002a0015200a0)
private theorem q28xRead20Ok : q28xRead20.Valid 11 Sample.th := (q28xRead18Ok.block (m:=11) (code:=0x3a002a000a005a004a005a004a003a002a0015200a0) (by decide +kernel))
def q28xInput : Cubes := ⟨⟨⟨packedWord(11,43,288248518093570048,0x1800000000024000000000300000000003000000000000000000000c00000000000000000000c000000000120000000003000000000030000000000),true⟩,⟨packedWord(11,43,288250167361011712,0x1800000000024000000000300000000003000000000000000000000c00000000000000000000c000000000120000000003000000000030000000000),true⟩⟩,⟨⟨packedWord(11,32,288230382748781510,0xc49ba5e4c49ba5e4624dd2f2c49ba5e4),true⟩,⟨packedWord(11,32,288230386047316394,0xc49ba5e4c49ba5e4c49ba5e4c49ba5e4c49ba5e4c49ba5e4c49ba5e4c49ba5e4c49ba5e400000000c49ba5e4),true⟩⟩,⟨⟨packedWord(11,52,290705170667405312,0xea5b000000000ea5b000000000ea5b000000000ea5b000000000ea5b0000000002edf0000000002edf0000000002edf0000000002edf0000000002edf0000000000000000000000),true⟩,⟨packedWord(11,54,291529735668760576,0x232740000000008c9d000000000232740000000008c9d000000000232740000000002edf0000000000bb7c0000000002edf0000000000bb7c0000000002edf00000000000000000000000),true⟩⟩,⟨⟨packedWord(11,0,288231475663339520,0x0),true⟩,⟨packedWord(11,0,288256764430778368,0x0),true⟩⟩⟩
def q28xContract : ContractData := ⟨⟨q28xRead2,q28xRead4⟩,⟨⟨packedWord(11,31,288230379372937216,0xc000000180000001800000060000000),true⟩,⟨q28xRead5,q28xRead6⟩⟩,⟨⟨packedWord(11,38,288232807371636736,0x9380000000000000000),true⟩,⟨q28xRead7,q28xRead8⟩⟩,⟨packedWord(11,45,288322002120688299,0x378e38e3b20200000000000),packedWord(11,46,288352544110353325,0x378e38e3d62cde38e38f58b378e38e3d62cde38e38f58b378e38e3d62cde38e38f58b378e38e3d62c0000000000000000000000058e38e393f8800000000000)⟩,⟨q28xRead9,q28xRead7⟩,⟨⟨q28xRead11,⟨q28xRead13,q28xRead14⟩⟩,⟨q28xRead11,⟨q28xRead13,q28xRead14⟩⟩⟩,⟨q28xRead16,q28xRead17⟩,⟨q28xRead19,q28xRead20⟩,⟨⟨packedWord(11,32,288231485649634233,0xc92535f9c92535f9c92535f9c92535f9c92535f9c92535f9c92535f9c92535f9c92535f900000000c92535f9),packedWord(11,37,288231718303707060,0x636c15cadf1b60ae56f8db0572b7c6d82b95be36c15cadf1b60ae56f8db0572b7c6d82b95be36c15cadc0000000018db0572b7)⟩,⟨packedWord(11,45,288291826226027801,0x2c25d964e1d000000000000),packedWord(11,46,288340479919719745,0x3211c3fdf824c8470ff7e093211c3fdf824c8470ff7e093211c3fdf824c8470ff7e093211c3fdf82400000000000000000000000569067f02bec00000000000)⟩,⟨packedWord(11,28,288230376454484921,0x155905c2e1aa464b27fb56dba7974b27fb56dba797905f9ddb0652674a96b60d587946),packedWord(11,29,288230376334948413,0x15d61368aeb09b457584da2bac26d15d61369231e10d)⟩,⟨packedWord(11,0,288230376151711744,0x0),true⟩,⟨packedWord(11,44,288242410421648750,0x5a65e97f0be6409d09c5cf6ecfa5559b47af503934d688cb902376e23ab5dcdafc2d74891dfce0ca5117a7d7137648d39690d44bf27eaf00000000000),true⟩⟩⟩
theorem q28xContractValid : q28xContract.Valid 11 := ⟨⟨q28xRead2Ok,q28xRead4Ok⟩,⟨q28xRead5Ok,q28xRead6Ok⟩,⟨q28xRead7Ok,q28xRead8Ok⟩,⟨q28xRead9Ok,q28xRead7Ok⟩,⟨⟨q28xRead11Ok,⟨q28xRead13Ok,q28xRead14Ok⟩⟩,⟨q28xRead11Ok,⟨q28xRead13Ok,q28xRead14Ok⟩⟩⟩,⟨q28xRead16Ok,q28xRead17Ok⟩,⟨q28xRead19Ok,q28xRead20Ok⟩⟩
theorem q28xCheck : Wide.empty q28xContract 11 .post q28xInput = true := by decide +kernel
theorem q28xDone  : Solved pMiddleOne .post 1 11 q28xInput := Wide.empty_correct q28xContractValid q28xCheck
end FreeOrder.FullInfo.Packed.GenOnePost
