import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile73728
import FreeOrder.FullInfo.HighGrid.Tile76800
import FreeOrder.FullInfo.HighGrid.Tile82944
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOneLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q194xRead1 : Source := ((Grid.page79872.discount.pull 2 0x0).append 2 (Grid.page86016.discount.pull 2 0x0))
private theorem q194xRead1Ok : q194xRead1.Valid 4 Sample.v :=
  ((Grid.verified79872.1.pullFull 2 0x0).append (Grid.verified86016.1.pullFull 2 0x0))
private def q194xRead2 : Source := ((Grid.page86016.discount.pull 2 0x0).append 2 (Grid.page92160.discount.pull 2 0x0))
private theorem q194xRead2Ok : q194xRead2.Valid 4 Sample.v :=
  ((Grid.verified86016.1.pullFull 2 0x0).append (Grid.verified92160.1.pullFull 2 0x0))
private def q194xRead3 : Source := (Grid.page0.discount.pull 4 0x6030180c)
private theorem q194xRead3Ok : q194xRead3.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x6030180c)
private def q194xRead4 : Source := (Grid.page0.discount.pull 4 0x68341a0d)
private theorem q194xRead4Ok : q194xRead4.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x68341a0d)
private def q194xRead5 : Source := (Grid.page8704.discount.pull 4 0xb0d86c361)
private theorem q194xRead5Ok : q194xRead5.Valid 4 Sample.v :=
  (Grid.verified8704.1.pullFull 4 0xb0d86c361)
private def q194xRead6 : Source := (Grid.page8704.discount.pull 4 0xb158ac562)
private theorem q194xRead6Ok : q194xRead6.Valid 4 Sample.v :=
  (Grid.verified8704.1.pullFull 4 0xb158ac562)
private def q194xRead7 : Source := (Grid.page2560.discount.pull 4 0xb0d86c361)
private theorem q194xRead7Ok : q194xRead7.Valid 4 Sample.v :=
  (Grid.verified2560.1.pullFull 4 0xb0d86c361)
private def q194xRead8 : Source := ((Grid.page11776.discount.pull 2 0x3dbed).append 2 (Grid.page17920.discount.pull 2 0x3dbed))
private theorem q194xRead8Ok : q194xRead8.Valid 4 Sample.v :=
  ((Grid.verified11776.1.pullFull 2 0x3dbed).append (Grid.verified17920.1.pullFull 2 0x3dbed))
private def q194xRead9 : Source := (Grid.aux73728.phi.pull 4 0x90482412)
private theorem q194xRead9Ok : q194xRead9.Valid 4 Sample.phi :=
  (Grid.certified73728.phi.short 4 0x90482412 (by decide +kernel))
private def q194xRead10 : Source := (Grid.aux73728.dphi.pull 4 0x90482412)
private theorem q194xRead10Ok : q194xRead10.Valid 4 Sample.dphi :=
  (Grid.certified73728.dphi.short 4 0x90482412 (by decide +kernel))
private def q194xRead11 : Source := (Grid.aux73728.dphi.pull 4 0x984c2613)
private theorem q194xRead11Ok : q194xRead11.Valid 4 Sample.dphi :=
  (Grid.certified73728.dphi.short 4 0x984c2613 (by decide +kernel))
private def q194xRead12 : Source := ((Grid.aux76800.phi.pull 2 0x13e9f).append 2 (Grid.aux82944.phi.pull 2 0x13e9f))
private theorem q194xRead12Ok : q194xRead12.Valid 4 Sample.phi :=
  ((Grid.certified76800.phi.short 2 0x13e9f (by decide +kernel)).append (Grid.certified82944.phi.short 2 0x13e9f (by decide +kernel)))
private def q194xRead13 : Source := ((Grid.aux76800.dphi.pull 2 0x13e9f).append 2 (Grid.aux82944.dphi.pull 2 0x13e9f))
private theorem q194xRead13Ok : q194xRead13.Valid 4 Sample.dphi :=
  ((Grid.certified76800.dphi.short 2 0x13e9f (by decide +kernel)).append (Grid.certified82944.dphi.short 2 0x13e9f (by decide +kernel)))
private def q194xRead14 : Source := ((Grid.aux76800.dphi.pull 2 0x140a0).append 2 (Grid.aux82944.dphi.pull 2 0x140a0))
private theorem q194xRead14Ok : q194xRead14.Valid 4 Sample.dphi :=
  ((Grid.certified76800.dphi.short 2 0x140a0 (by decide +kernel)).append (Grid.certified82944.dphi.short 2 0x140a0 (by decide +kernel)))
private def q194xRead15 : Source := (Grid.aux73728.sinc.pull 4 0x90482412)
private theorem q194xRead15Ok : q194xRead15.Valid 4 Sample.sinc :=
  (Grid.certified73728.sinc.short 4 0x90482412 (by decide +kernel))
private def q194xRead16 : Source := ((Grid.aux76800.sinc.pull 2 0x140a0).append 2 (Grid.aux82944.sinc.pull 2 0x140a0))
private theorem q194xRead16Ok : q194xRead16.Valid 4 Sample.sinc :=
  ((Grid.certified76800.sinc.short 2 0x140a0 (by decide +kernel)).append (Grid.certified82944.sinc.short 2 0x140a0 (by decide +kernel)))
private def q194xRead17 : Source := (Grid.aux73728.th.pull 4 0x90482412)
private theorem q194xRead17Ok : q194xRead17.Valid 4 Sample.th :=
  (Grid.certified73728.th.short 4 0x90482412 (by decide +kernel))
private def q194xRead18 : Source := ((Grid.aux76800.th.pull 2 0x140a0).append 2 (Grid.aux82944.th.pull 2 0x140a0))
private theorem q194xRead18Ok : q194xRead18.Valid 4 Sample.th :=
  ((Grid.certified76800.th.short 2 0x140a0 (by decide +kernel)).append (Grid.certified82944.th.short 2 0x140a0 (by decide +kernel)))
def q194xInput : Cubes := ⟨⟨⟨packedWord(4,41,288251816628453376,0xc0000000006000000000000000000000000000000),true⟩,⟨packedWord(4,41,288253465895895040,0xc0000000006000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(4,0,288230382748781510,0x0),true⟩,⟨packedWord(4,0,288230389345851278,0x0),true⟩⟩,⟨⟨packedWord(4,0,291529735668760576,0x0),true⟩,⟨packedWord(4,0,294827995674181632,0x0),true⟩⟩,⟨⟨packedWord(4,40,288230376151711744,0x8000000000000000000080000000000000000000),true⟩,⟨packedWord(4,40,288230925907525632,0x8000000000000000000080000000000000000000),true⟩⟩⟩
def q194xContract : ContractData := ⟨⟨q194xRead1,q194xRead2⟩,⟨⟨packedWord(4,0,288230379372937216,0x0),true⟩,⟨q194xRead3,q194xRead4⟩⟩,⟨⟨packedWord(4,0,288232807371636736,0x0),true⟩,⟨q194xRead5,q194xRead6⟩⟩,⟨packedWord(4,0,288322002120688299,0x0),packedWord(4,0,288413628089692633,0x0)⟩,⟨q194xRead7,q194xRead8⟩,⟨⟨q194xRead9,⟨q194xRead10,q194xRead11⟩⟩,⟨q194xRead12,⟨q194xRead13,q194xRead14⟩⟩⟩,⟨q194xRead15,q194xRead16⟩,⟨q194xRead17,q194xRead18⟩,⟨⟨packedWord(4,32,288231475800273802,0x9c2a4b289c2a4b28),packedWord(4,0,288231825057489515,0x0)⟩,⟨packedWord(4,0,288291826226027801,0x0),packedWord(4,43,288404899876600255,0xc32a81ea603865503d4c04000000000000000000000)⟩,⟨packedWord(4,25,288230376476869653,0x31833d58c19ea),packedWord(4,0,288230376518124017,0x0)⟩,⟨packedWord(4,0,288230376151711744,0x0),true⟩,⟨packedWord(4,40,288244876708157824,0x842e31d9d5842e31d9d500000000000000000000),true⟩⟩⟩
theorem q194xContractValid : q194xContract.Valid 4 := ⟨⟨q194xRead1Ok,q194xRead2Ok⟩,⟨q194xRead3Ok,q194xRead4Ok⟩,⟨q194xRead5Ok,q194xRead6Ok⟩,⟨q194xRead7Ok,q194xRead8Ok⟩,⟨⟨q194xRead9Ok,⟨q194xRead10Ok,q194xRead11Ok⟩⟩,⟨q194xRead12Ok,⟨q194xRead13Ok,q194xRead14Ok⟩⟩⟩,⟨q194xRead15Ok,q194xRead16Ok⟩,⟨q194xRead17Ok,q194xRead18Ok⟩⟩
theorem q194xCheck : Wide.empty q194xContract 4 .long q194xInput = true := by decide +kernel
theorem q194xDone  : Solved pMiddleOne .long 1 4 q194xInput := Wide.empty_correct q194xContractValid q194xCheck
end FreeOrder.FullInfo.Packed.GenOneLong
