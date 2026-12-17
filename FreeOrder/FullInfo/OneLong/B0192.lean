import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile64512
import FreeOrder.FullInfo.HighGrid.Tile70656
import FreeOrder.FullInfo.HighGrid.Tile76800
import FreeOrder.FullInfo.HighGrid.Tile82944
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
namespace FreeOrder.FullInfo.Packed.GenOneLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q192xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q192xRead1Ok : q192xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q192xRead2 : Source := (q192xRead1.block 9 0x80006000400020000000200020000000000)
private theorem q192xRead2Ok : q192xRead2.Valid 9 Sample.v := (q192xRead1Ok.block (m:=9) (code:=0x80006000400020000000200020000000000) (by decide +kernel))
private def q192xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q192xRead3Ok : q192xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q192xRead4 : Source := (q192xRead3.block 9 0x80006000400020000000200020000000000)
private theorem q192xRead4Ok : q192xRead4.Valid 9 Sample.v := (q192xRead3Ok.block (m:=9) (code:=0x80006000400020000000200020000000000) (by decide +kernel))
private def q192xRead5 : Source := (Grid.page0.discount.pull 9 0xc06030180c06030180c)
private theorem q192xRead5Ok : q192xRead5.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0xc06030180c06030180c)
private def q192xRead6 : Source := (Grid.page0.discount.pull 9 0xd068341a0d068341a0d)
private theorem q192xRead6Ok : q192xRead6.Valid 9 Sample.v :=
  (Grid.verified0.1.pullFull 9 0xd068341a0d068341a0d)
private def q192xRead7 : Source := (Grid.page8704.discount.pull 9 0x161b0d86c361b0d86c361)
private theorem q192xRead7Ok : q192xRead7.Valid 9 Sample.v :=
  (Grid.verified8704.1.pullFull 9 0x161b0d86c361b0d86c361)
private def q192xRead8 : Source := (Grid.page8704.discount.pull 9 0x162b158ac562b158ac562)
private theorem q192xRead8Ok : q192xRead8.Valid 9 Sample.v :=
  (Grid.verified8704.1.pullFull 9 0x162b158ac562b158ac562)
private def q192xRead9 : Source := (Grid.page2560.discount.pull 9 0x161b0d86c361b0d86c361)
private theorem q192xRead9Ok : q192xRead9.Valid 9 Sample.v :=
  (Grid.verified2560.1.pullFull 9 0x161b0d86c361b0d86c361)
private def q192xRead10 : Source := (((Grid.aux64512.phi.append 256 Grid.aux70656.phi).append 512 (Grid.aux76800.phi.append 256 Grid.aux82944.phi)).append 1024 Grid.aux89088.phi)
private theorem q192xRead10Ok : q192xRead10.Valid 1280 Sample.phi := (((Grid.certified64512.phi.append Grid.certified70656.phi).append (Grid.certified76800.phi.append Grid.certified82944.phi)).append Grid.certified89088.phi)
private def q192xRead11 : Source := (q192xRead10.block 9 0x49f039f029f019f009f019f019f009f009f)
private theorem q192xRead11Ok : q192xRead11.Valid 9 Sample.phi := (q192xRead10Ok.block (m:=9) (code:=0x49f039f029f019f009f019f019f009f009f) (by decide +kernel))
private def q192xRead12 : Source := (((Grid.aux64512.dphi.append 256 Grid.aux70656.dphi).append 512 (Grid.aux76800.dphi.append 256 Grid.aux82944.dphi)).append 1024 Grid.aux89088.dphi)
private theorem q192xRead12Ok : q192xRead12.Valid 1280 Sample.dphi := (((Grid.certified64512.dphi.append Grid.certified70656.dphi).append (Grid.certified76800.dphi.append Grid.certified82944.dphi)).append Grid.certified89088.dphi)
private def q192xRead13 : Source := (q192xRead12.block 9 0x49f039f029f019f009f019f019f009f009f)
private theorem q192xRead13Ok : q192xRead13.Valid 9 Sample.dphi := (q192xRead12Ok.block (m:=9) (code:=0x49f039f029f019f009f019f019f009f009f) (by decide +kernel))
private def q192xRead14 : Source := (q192xRead12.block 9 0x4a003a002a001a000a001a001a000a000a0)
private theorem q192xRead14Ok : q192xRead14.Valid 9 Sample.dphi := (q192xRead12Ok.block (m:=9) (code:=0x4a003a002a001a000a001a001a000a000a0) (by decide +kernel))
private def q192xRead15 : Source := (((Grid.aux64512.sinc.append 256 Grid.aux70656.sinc).append 512 (Grid.aux76800.sinc.append 256 Grid.aux82944.sinc)).append 1024 Grid.aux89088.sinc)
private theorem q192xRead15Ok : q192xRead15.Valid 1280 Sample.sinc := (((Grid.certified64512.sinc.append Grid.certified70656.sinc).append (Grid.certified76800.sinc.append Grid.certified82944.sinc)).append Grid.certified89088.sinc)
private def q192xRead16 : Source := (q192xRead15.block 9 0x49f039f029f019f009f019f019f009f009f)
private theorem q192xRead16Ok : q192xRead16.Valid 9 Sample.sinc := (q192xRead15Ok.block (m:=9) (code:=0x49f039f029f019f009f019f019f009f009f) (by decide +kernel))
private def q192xRead17 : Source := (q192xRead15.block 9 0x4a003a002a001a000a001a001a000a000a0)
private theorem q192xRead17Ok : q192xRead17.Valid 9 Sample.sinc := (q192xRead15Ok.block (m:=9) (code:=0x4a003a002a001a000a001a001a000a000a0) (by decide +kernel))
private def q192xRead18 : Source := (((Grid.aux64512.th.append 256 Grid.aux70656.th).append 512 (Grid.aux76800.th.append 256 Grid.aux82944.th)).append 1024 Grid.aux89088.th)
private theorem q192xRead18Ok : q192xRead18.Valid 1280 Sample.th := (((Grid.certified64512.th.append Grid.certified70656.th).append (Grid.certified76800.th.append Grid.certified82944.th)).append Grid.certified89088.th)
private def q192xRead19 : Source := (q192xRead18.block 9 0x49f039f029f019f009f019f019f009f009f)
private theorem q192xRead19Ok : q192xRead19.Valid 9 Sample.th := (q192xRead18Ok.block (m:=9) (code:=0x49f039f029f019f009f019f019f009f009f) (by decide +kernel))
private def q192xRead20 : Source := (q192xRead18.block 9 0x4a003a002a001a000a001a001a000a000a0)
private theorem q192xRead20Ok : q192xRead20.Valid 9 Sample.th := (q192xRead18Ok.block (m:=9) (code:=0x4a003a002a001a000a001a001a000a000a0) (by decide +kernel))
def q192xInput : Cubes := ⟨⟨⟨packedWord(9,43,288248518093570048,0x6000000000090000000000c0000000000c000000000000000000003000000000060000000000000000000000000000000),true⟩,⟨packedWord(9,43,288250167361011712,0x6000000000090000000000c0000000000c000000000000000000003000000000060000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(9,0,288230382748781510,0x0),true⟩,⟨packedWord(9,0,288230389345851278,0x0),true⟩⟩,⟨⟨packedWord(9,52,291529735668760576,0xbb7c000000000bb7c000000000bb7c000000000bb7c000000000bb7c0000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(9,53,294827995674181632,0x176f8000000000bb7c0000000005dbe0000000002edf000000000176f800000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(9,40,288230376151711744,0x8000000000000000000080000000000000000000),true⟩,⟨packedWord(9,40,288230925907525632,0x800000000080000000008000000000800000000080000000008000000000000000000080000000000000000000),true⟩⟩⟩
def q192xContract : ContractData := ⟨⟨q192xRead2,q192xRead4⟩,⟨⟨packedWord(9,0,288230379372937216,0x0),true⟩,⟨q192xRead5,q192xRead6⟩⟩,⟨⟨packedWord(9,0,288232807371636736,0x0),true⟩,⟨q192xRead7,q192xRead8⟩⟩,⟨packedWord(9,0,288322002120688299,0x0),packedWord(9,0,288413628089692633,0x0)⟩,⟨q192xRead9,q192xRead7⟩,⟨⟨q192xRead11,⟨q192xRead13,q192xRead14⟩⟩,⟨q192xRead11,⟨q192xRead13,q192xRead14⟩⟩⟩,⟨q192xRead16,q192xRead17⟩,⟨q192xRead19,q192xRead20⟩,⟨⟨packedWord(9,0,288231489024293298,0x0),packedWord(9,0,288231825057489515,0x0)⟩,⟨packedWord(9,0,288291826226027801,0x0),packedWord(9,0,288395531803753829,0x0)⟩,⟨packedWord(9,27,288230376454484921,0x2ab20b8b86a91a593fdaedba797964ff6b2c9fed76dd3cbedba797),packedWord(9,28,288230376334948413,0xaeb09b4aeb09b4aeb09b4aeb09b4)⟩,⟨packedWord(9,0,288230376151711744,0x0),true⟩,⟨packedWord(9,43,288244861604157546,0x36ba8bb15c280bce59d5a72c911e1fae2ba4d2e2ced65203255c7200000000000000000000004e495a826909c92b504d2),true⟩⟩⟩
theorem q192xContractValid : q192xContract.Valid 9 := ⟨⟨q192xRead2Ok,q192xRead4Ok⟩,⟨q192xRead5Ok,q192xRead6Ok⟩,⟨q192xRead7Ok,q192xRead8Ok⟩,⟨q192xRead9Ok,q192xRead7Ok⟩,⟨⟨q192xRead11Ok,⟨q192xRead13Ok,q192xRead14Ok⟩⟩,⟨q192xRead11Ok,⟨q192xRead13Ok,q192xRead14Ok⟩⟩⟩,⟨q192xRead16Ok,q192xRead17Ok⟩,⟨q192xRead19Ok,q192xRead20Ok⟩⟩
theorem q192xCheck : Wide.empty q192xContract 9 .long q192xInput = true := by decide +kernel
theorem q192xDone  : Solved pMiddleOne .long 1 9 q192xInput := Wide.empty_correct q192xContractValid q192xCheck
end FreeOrder.FullInfo.Packed.GenOneLong
