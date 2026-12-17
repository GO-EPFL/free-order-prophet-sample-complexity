import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.MiddleThree
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenThreeSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q42xRead1 : Source := (((Grid.page9216.discount.slice 0 1).append 1 (Grid.page8704.discount.slice 320 1)).append 2 ((Grid.page12288.discount.slice 0 1).append 1 (Grid.page11264.discount.slice 256 1)))
private theorem q42xRead1Ok : q42xRead1.Valid 4 Sample.v :=
  (((Grid.verified9216.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified8704.1.slice (i:=320) (m:=1) (by decide +kernel))).append ((Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified11264.1.slice (i:=256) (m:=1) (by decide +kernel))))
private def q42xRead2 : Source := (((Grid.page9216.discount.pull 2 0x180).append 2 (Grid.page12800.discount.slice 256 1)).append 3 (Grid.page12288.discount.slice 0 1))
private theorem q42xRead2Ok : q42xRead2.Valid 4 Sample.v :=
  (((Grid.verified9216.1.pullFull 2 0x180).append (Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q42xRead3 : Source := (Grid.page0.discount.pull 4 0x108902012)
private theorem q42xRead3Ok : q42xRead3.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x108902012)
private def q42xRead4 : Source := (Grid.page0.discount.pull 4 0x110942213)
private theorem q42xRead4Ok : q42xRead4.Valid 4 Sample.v :=
  (Grid.verified0.1.pullFull 4 0x110942213)
private def q42xRead5 : Source := ((Grid.page6144.discount.pull 2 0x2a588).append 2 (Grid.page6656.discount.pull 2 0x2496a))
private theorem q42xRead5Ok : q42xRead5.Valid 4 Sample.v :=
  ((Grid.verified6144.1.pullFull 2 0x2a588).append (Grid.verified6656.1.pullFull 2 0x2496a))
private def q42xRead6 : Source := ((Grid.page6144.discount.pull 2 0x2a789).append 2 (Grid.page6656.discount.pull 2 0x24b6b))
private theorem q42xRead6Ok : q42xRead6.Valid 4 Sample.v :=
  ((Grid.verified6144.1.pullFull 2 0x2a789).append (Grid.verified6656.1.pullFull 2 0x24b6b))
private def q42xRead7 : Source := (((Grid.page8704.discount.pull 2 0x261ee).append 2 (Grid.page11776.discount.slice 476 1)).append 3 (Grid.page11264.discount.slice 223 1))
private theorem q42xRead7Ok : q42xRead7.Valid 4 Sample.v :=
  (((Grid.verified8704.1.pullFull 2 0x261ee).append (Grid.verified11776.1.slice (i:=476) (m:=1) (by decide +kernel))).append (Grid.verified11264.1.slice (i:=223) (m:=1) (by decide +kernel)))
private def q42xRead8 : Source := (((Grid.page9216.discount.slice 366 1).append 1 (Grid.page8704.discount.slice 496 1)).append 2 ((Grid.page12800.discount.slice 220 1).append 1 (Grid.page11776.discount.slice 479 1)))
private theorem q42xRead8Ok : q42xRead8.Valid 4 Sample.v :=
  (((Grid.verified9216.1.slice (i:=366) (m:=1) (by decide +kernel)).append (Grid.verified8704.1.slice (i:=496) (m:=1) (by decide +kernel))).append ((Grid.verified12800.1.slice (i:=220) (m:=1) (by decide +kernel)).append (Grid.verified11776.1.slice (i:=479) (m:=1) (by decide +kernel))))
private def q42xRead9 : Source := (Grid.aux0.phi.pull 4 0x108902012)
private theorem q42xRead9Ok : q42xRead9.Valid 4 Sample.phi :=
  (Grid.certified0.phi.short 4 0x108902012 (by decide +kernel))
private def q42xRead10 : Source := (Grid.aux0.dphi.pull 4 0x108902012)
private theorem q42xRead10Ok : q42xRead10.Valid 4 Sample.dphi :=
  (Grid.certified0.dphi.short 4 0x108902012 (by decide +kernel))
private def q42xRead11 : Source := (Grid.aux0.dphi.pull 4 0x110942213)
private theorem q42xRead11Ok : q42xRead11.Valid 4 Sample.dphi :=
  (Grid.certified0.dphi.short 4 0x110942213 (by decide +kernel))
private def q42xRead12 : Source := (Grid.aux0.sinc.pull 4 0x108902012)
private theorem q42xRead12Ok : q42xRead12.Valid 4 Sample.sinc :=
  (Grid.certified0.sinc.short 4 0x108902012 (by decide +kernel))
private def q42xRead13 : Source := (Grid.aux0.sinc.pull 4 0x110942213)
private theorem q42xRead13Ok : q42xRead13.Valid 4 Sample.sinc :=
  (Grid.certified0.sinc.short 4 0x110942213 (by decide +kernel))
private def q42xRead14 : Source := (Grid.aux0.th.pull 4 0x108902012)
private theorem q42xRead14Ok : q42xRead14.Valid 4 Sample.th :=
  (Grid.certified0.th.short 4 0x108902012 (by decide +kernel))
private def q42xRead15 : Source := (Grid.aux0.th.pull 4 0x110942213)
private theorem q42xRead15Ok : q42xRead15.Valid 4 Sample.th :=
  (Grid.certified0.th.short 4 0x110942213 (by decide +kernel))
def q42xInput : Cubes := ⟨⟨⟨packedWord(4,40,288232798513266688,0x9c00000000cc0000000000000000000c00000000),true⟩,⟨packedWord(4,40,288232850052874240,0xc000000000f00000000000000000001800000000),true⟩⟩,⟨⟨packedWord(4,0,288230398141944299,0x0),true⟩,⟨packedWord(4,0,288230409137060578,0x0),true⟩⟩,⟨⟨packedWord(4,0,288230376151711744,0x0),true⟩,⟨packedWord(4,38,288230513590665216,0x80000000020000000000000000000000000000),true⟩⟩,⟨⟨packedWord(4,40,288230376151711744,0x80000000008000000000c000000000),true⟩,⟨packedWord(4,39,288231200785432576,0x800000000000000000020000000002000000000),true⟩⟩⟩
def q42xContract : ContractData := ⟨⟨q42xRead1,q42xRead2⟩,⟨⟨packedWord(4,33,288230380446679040,0x880000005000000000000000020000000),true⟩,⟨q42xRead3,q42xRead4⟩⟩,⟨⟨packedWord(4,38,288232116150337536,0x74800000021800000000000000000360000000),true⟩,⟨q42xRead5,q42xRead6⟩⟩,⟨packedWord(4,0,288267026539303477,0x0),packedWord(4,0,288285351733101845,0x0)⟩,⟨q42xRead7,q42xRead8⟩,⟨⟨q42xRead9,⟨q42xRead10,q42xRead11⟩⟩,⟨q42xRead9,⟨q42xRead10,q42xRead11⟩⟩⟩,⟨q42xRead12,q42xRead13⟩,⟨q42xRead14,q42xRead15⟩,⟨⟨packedWord(4,34,288231477573017843,0xceb5ba70000000009d0ed4ab1f4c74609),packedWord(4,34,288231478444102916,0x12d5861c400000000a289bf3d2410b5878)⟩,⟨packedWord(4,40,288246904402932869,0xbf72e5c04ce84911498d0000000000128defa322),packedWord(4,41,288255282378033424,0xa031c7e4c0dd185ffd868000000000033715f8e36)⟩,⟨packedWord(4,43,288234774198222848,0x2000000000040000000000),packedWord(4,43,288234129151401313,0x9ee009ee08000000000022222222256369d0369d61)⟩,⟨packedWord(4,33,288231465988229428,0x129daccf800000002813923171ca3649e),true⟩,⟨packedWord(4,38,288230656697623446,0x71f41900860a8dadb9e00000000003f658be52),true⟩⟩⟩
theorem q42xContractValid : q42xContract.Valid 4 := ⟨⟨q42xRead1Ok,q42xRead2Ok⟩,⟨q42xRead3Ok,q42xRead4Ok⟩,⟨q42xRead5Ok,q42xRead6Ok⟩,⟨q42xRead7Ok,q42xRead8Ok⟩,⟨⟨q42xRead9Ok,⟨q42xRead10Ok,q42xRead11Ok⟩⟩,⟨q42xRead9Ok,⟨q42xRead10Ok,q42xRead11Ok⟩⟩⟩,⟨q42xRead12Ok,q42xRead13Ok⟩,⟨q42xRead14Ok,q42xRead15Ok⟩⟩
theorem q42xCheck : Quick.ContractData.empty q42xContract 4 .small q42xInput = true := by decide +kernel
theorem q42xDone  : Solved pMiddleThree .small 1 4 q42xInput := Quick.empty q42xContractValid q42xCheck
end FreeOrder.FullInfo.Packed.GenThreeSmall
