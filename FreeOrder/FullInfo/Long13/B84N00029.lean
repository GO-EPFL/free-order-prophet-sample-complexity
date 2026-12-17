import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q311xRead1 : Source := (Grid.page3072.discount.pull 2 0x0)
private theorem q311xRead1Ok : q311xRead1.Valid 2 Sample.v :=
  (Grid.verified3072.1.pullFull 2 0x0)
private def q311xRead2 : Source := (Grid.page6144.discount.pull 2 0x0)
private theorem q311xRead2Ok : q311xRead2.Valid 2 Sample.v :=
  (Grid.verified6144.1.pullFull 2 0x0)
private def q311xRead3 : Source := (Grid.page512.discount.pull 2 0xc060)
private theorem q311xRead3Ok : q311xRead3.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0xc060)
private def q311xRead4 : Source := (Grid.page512.discount.pull 2 0xc261)
private theorem q311xRead4Ok : q311xRead4.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0xc261)
private def q311xRead5 : Source := (Grid.page0.discount.pull 2 0xee77)
private theorem q311xRead5Ok : q311xRead5.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0xee77)
private def q311xRead6 : Source := (Grid.page0.discount.pull 2 0xf078)
private theorem q311xRead6Ok : q311xRead6.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0xf078)
private def q311xRead7 : Source := (Grid.page0.discount.pull 2 0x0)
private theorem q311xRead7Ok : q311xRead7.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x0)
private def q311xRead8 : Source := (Grid.page4096.discount.pull 2 0xa251)
private theorem q311xRead8Ok : q311xRead8.Valid 2 Sample.v :=
  (Grid.verified4096.1.pullFull 2 0xa251)
private def q311xRead9 : Source := (Grid.aux1792.phi.pull 2 0x15cae)
private theorem q311xRead9Ok : q311xRead9.Valid 2 Sample.phi :=
  (Grid.certified1792.phi.short 2 0x15cae (by decide +kernel))
private def q311xRead10 : Source := (Grid.aux1792.dphi.pull 2 0x15cae)
private theorem q311xRead10Ok : q311xRead10.Valid 2 Sample.dphi :=
  (Grid.certified1792.dphi.short 2 0x15cae (by decide +kernel))
private def q311xRead11 : Source := (Grid.aux1792.dphi.pull 2 0x15eaf)
private theorem q311xRead11Ok : q311xRead11.Valid 2 Sample.dphi :=
  (Grid.certified1792.dphi.short 2 0x15eaf (by decide +kernel))
private def q311xRead12 : Source := (Grid.aux5888.phi.pull 2 0x11289)
private theorem q311xRead12Ok : q311xRead12.Valid 2 Sample.phi :=
  (Grid.certified5888.phi.short 2 0x11289 (by decide +kernel))
private def q311xRead13 : Source := (Grid.aux5888.dphi.pull 2 0x11289)
private theorem q311xRead13Ok : q311xRead13.Valid 2 Sample.dphi :=
  (Grid.certified5888.dphi.short 2 0x11289 (by decide +kernel))
private def q311xRead14 : Source := (Grid.aux5888.dphi.pull 2 0x1148a)
private theorem q311xRead14Ok : q311xRead14.Valid 2 Sample.dphi :=
  (Grid.certified5888.dphi.short 2 0x1148a (by decide +kernel))
private def q311xRead15 : Source := (Grid.aux1792.sinc.pull 2 0x15cae)
private theorem q311xRead15Ok : q311xRead15.Valid 2 Sample.sinc :=
  (Grid.certified1792.sinc.short 2 0x15cae (by decide +kernel))
private def q311xRead16 : Source := (Grid.aux5888.sinc.pull 2 0x1148a)
private theorem q311xRead16Ok : q311xRead16.Valid 2 Sample.sinc :=
  (Grid.certified5888.sinc.short 2 0x1148a (by decide +kernel))
private def q311xRead17 : Source := (Grid.aux1792.th.pull 2 0x15cae)
private theorem q311xRead17Ok : q311xRead17.Valid 2 Sample.th :=
  (Grid.certified1792.th.short 2 0x15cae (by decide +kernel))
private def q311xRead18 : Source := (Grid.aux5888.th.pull 2 0x1148a)
private theorem q311xRead18Ok : q311xRead18.Valid 2 Sample.th :=
  (Grid.certified5888.th.short 2 0x1148a (by decide +kernel))
def q311xInput : Cubes := ⟨⟨⟨0x040000c0000000000000000000000000040000c000000000,true⟩,⟨0x040001800000000000000000000000000400018000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040003108155555a0000000000000000040003108155555a,true⟩⟩,⟨⟨0x0400008818bba7f700000000000000000400001031774fef,true⟩,⟨0x040001000000000000000000000000000400008818bba7f7,true⟩⟩⟩
def q311xContract : ContractData := ⟨⟨q311xRead1,q311xRead2⟩,⟨⟨0x040000260000000000000000000000000400002600000000,true⟩,⟨q311xRead3,q311xRead4⟩⟩,⟨⟨0x040000077000000000000000000000000400000770000000,true⟩,⟨q311xRead5,q311xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d,0x040002155555555800000000000000000400021555555558⟩,⟨q311xRead7,q311xRead8⟩,⟨⟨q311xRead9,⟨q311xRead10,q311xRead11⟩⟩,⟨q311xRead12,⟨q311xRead13,q311xRead14⟩⟩⟩,⟨q311xRead15,q311xRead16⟩,⟨q311xRead17,q311xRead18⟩,⟨⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,⟨0x040000b1c71c71c50000000000000000040000b1c71c71c5,0x04000187fc427f0d000000000000000004000187fc427f0d⟩,⟨0x0400005389bab1be00000000000000000400005389bab1be,0x040001000000000000000000000000000400010000000000⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x04000139e5ffb5b4000000000000000004000139e5ffb5b4,true⟩⟩⟩
theorem q311xContractValid : q311xContract.Valid 2 := ⟨⟨q311xRead1Ok,q311xRead2Ok⟩,⟨q311xRead3Ok,q311xRead4Ok⟩,⟨q311xRead5Ok,q311xRead6Ok⟩,⟨q311xRead7Ok,q311xRead8Ok⟩,⟨⟨q311xRead9Ok,⟨q311xRead10Ok,q311xRead11Ok⟩⟩,⟨q311xRead12Ok,⟨q311xRead13Ok,q311xRead14Ok⟩⟩⟩,⟨q311xRead15Ok,q311xRead16Ok⟩,⟨q311xRead17Ok,q311xRead18Ok⟩⟩
def q311xLeft : Cubes := ⟨⟨⟨0x040000c0000000000000000000000000040000c000000000,true⟩,⟨0x040001200000000000000000000000000400012000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040003108155555a0000000000000000040003108155555a,true⟩⟩,⟨⟨0x0400008818bba7f700000000000000000400001031774fef,true⟩,⟨0x040001000000000000000000000000000400008818bba7f7,true⟩⟩⟩
def q311xRight : Cubes := ⟨⟨⟨0x040001200000000000000000000000000400012000000000,true⟩,⟨0x040001800000000000000000000000000400018000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040003108155555a0000000000000000040003108155555a,true⟩⟩,⟨⟨0x0400008818bba7f700000000000000000400001031774fef,true⟩,⟨0x040001000000000000000000000000000400008818bba7f7,true⟩⟩⟩
theorem q311xCheck : Quick.ContractData.branchTo q311xContract 2 .long q311xInput .r ⟨0x040000ac76454e410000000000000000040000ac76454e41,true⟩ ⟨0x040000800000000200000000000000000400008000000002,true⟩ q311xLeft q311xRight = true := by decide +kernel
theorem q311xDone (hl : Solved p13 .long 83 2 q311xLeft) (hr : Solved p13 .long 83 2 q311xRight) : Solved p13 .long 84 2 q311xInput := Quick.branchTo q311xContractValid q311xCheck hl hr
end FreeOrder.FullInfo.Packed.GenLong13
