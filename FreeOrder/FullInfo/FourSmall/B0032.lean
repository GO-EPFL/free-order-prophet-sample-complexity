import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.MiddleFour
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFourSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q32xRead1 : Source := ((Grid.page5120.discount.slice 256 1).append 1 (Grid.page4608.discount.slice 0 1))
private theorem q32xRead1Ok : q32xRead1.Valid 2 Sample.v :=
  ((Grid.verified5120.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified4608.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q32xRead2 : Source := ((Grid.page6144.discount.slice 0 1).append 1 (Grid.page5120.discount.slice 256 1))
private theorem q32xRead2Ok : q32xRead2.Valid 2 Sample.v :=
  ((Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q32xRead3 : Source := (Grid.page0.discount.pull 2 0x0)
private theorem q32xRead3Ok : q32xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x0)
private def q32xRead4 : Source := (Grid.page0.discount.pull 2 0x201)
private theorem q32xRead4Ok : q32xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x201)
private def q32xRead5 : Source := ((Grid.page4096.discount.slice 343 1).append 1 (Grid.page3584.discount.slice 337 1))
private theorem q32xRead5Ok : q32xRead5.Valid 2 Sample.v :=
  ((Grid.verified4096.1.slice (i:=343) (m:=1) (by decide +kernel)).append (Grid.verified3584.1.slice (i:=337) (m:=1) (by decide +kernel)))
private def q32xRead6 : Source := ((Grid.page4096.discount.slice 344 1).append 1 (Grid.page3584.discount.slice 338 1))
private theorem q32xRead6Ok : q32xRead6.Valid 2 Sample.v :=
  ((Grid.verified4096.1.slice (i:=344) (m:=1) (by decide +kernel)).append (Grid.verified3584.1.slice (i:=338) (m:=1) (by decide +kernel)))
private def q32xRead7 : Source := ((Grid.page5120.discount.slice 250 1).append 1 (Grid.page4096.discount.slice 501 1))
private theorem q32xRead7Ok : q32xRead7.Valid 2 Sample.v :=
  ((Grid.verified5120.1.slice (i:=250) (m:=1) (by decide +kernel)).append (Grid.verified4096.1.slice (i:=501) (m:=1) (by decide +kernel)))
private def q32xRead8 : Source := (Grid.aux0.phi.pull 2 0x0)
private theorem q32xRead8Ok : q32xRead8.Valid 2 Sample.phi :=
  (Grid.certified0.phi.short 2 0x0 (by decide +kernel))
private def q32xRead9 : Source := (Grid.aux0.dphi.pull 2 0x0)
private theorem q32xRead9Ok : q32xRead9.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x0 (by decide +kernel))
private def q32xRead10 : Source := (Grid.aux0.dphi.pull 2 0x201)
private theorem q32xRead10Ok : q32xRead10.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x201 (by decide +kernel))
private def q32xRead11 : Source := (Grid.aux0.phi.pull 2 0x1405)
private theorem q32xRead11Ok : q32xRead11.Valid 2 Sample.phi :=
  (Grid.certified0.phi.short 2 0x1405 (by decide +kernel))
private def q32xRead12 : Source := (Grid.aux0.dphi.pull 2 0x1405)
private theorem q32xRead12Ok : q32xRead12.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x1405 (by decide +kernel))
private def q32xRead13 : Source := (Grid.aux0.dphi.pull 2 0x1606)
private theorem q32xRead13Ok : q32xRead13.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x1606 (by decide +kernel))
private def q32xRead14 : Source := (Grid.aux0.sinc.pull 2 0x0)
private theorem q32xRead14Ok : q32xRead14.Valid 2 Sample.sinc :=
  (Grid.certified0.sinc.short 2 0x0 (by decide +kernel))
private def q32xRead15 : Source := (Grid.aux0.sinc.pull 2 0x1606)
private theorem q32xRead15Ok : q32xRead15.Valid 2 Sample.sinc :=
  (Grid.certified0.sinc.short 2 0x1606 (by decide +kernel))
private def q32xRead16 : Source := (Grid.aux0.th.pull 2 0x0)
private theorem q32xRead16Ok : q32xRead16.Valid 2 Sample.th :=
  (Grid.certified0.th.short 2 0x0 (by decide +kernel))
private def q32xRead17 : Source := (Grid.aux0.th.pull 2 0x1606)
private theorem q32xRead17Ok : q32xRead17.Valid 2 Sample.th :=
  (Grid.certified0.th.short 2 0x1606 (by decide +kernel))
private def q32xRead18 : Source := ((Grid.page5632.discount.slice 128 1).append 1 (Grid.page4608.discount.slice 384 1))
private theorem q32xRead18Ok : q32xRead18.Valid 2 Sample.v :=
  ((Grid.verified5632.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified4608.1.slice (i:=384) (m:=1) (by decide +kernel)))
private def q32xRead19 : Source := (Grid.aux0.phi.pull 2 0x802)
private theorem q32xRead19Ok : q32xRead19.Valid 2 Sample.phi :=
  (Grid.certified0.phi.short 2 0x802 (by decide +kernel))
private def q32xRead20 : Source := (Grid.aux0.dphi.pull 2 0x802)
private theorem q32xRead20Ok : q32xRead20.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x802 (by decide +kernel))
private def q32xRead21 : Source := (Grid.aux0.dphi.pull 2 0xa03)
private theorem q32xRead21Ok : q32xRead21.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0xa03 (by decide +kernel))
private def q32xRead22 : Source := ((Grid.page5120.price.slice 256 1).append 1 (Grid.page4608.price.slice 0 1))
private theorem q32xRead22Ok : q32xRead22.Valid 2 Sample.U :=
  ((Grid.verified5120.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified4608.2.slice (i:=0) (m:=1) (by decide +kernel)))
private def q32xRead23 : Source := ((Grid.page6144.price.slice 1 1).append 1 (Grid.page5120.price.slice 257 1))
private theorem q32xRead23Ok : q32xRead23.Valid 2 Sample.U :=
  ((Grid.verified6144.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified5120.2.slice (i:=257) (m:=1) (by decide +kernel)))
private def q32xRead24 : Source := ((Grid.page5632.price.slice 128 1).append 1 (Grid.page4608.price.slice 384 1))
private theorem q32xRead24Ok : q32xRead24.Valid 2 Sample.U :=
  ((Grid.verified5632.2.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified4608.2.slice (i:=384) (m:=1) (by decide +kernel)))
private def q32xRead25 : Source := ((Grid.page5632.price.slice 129 1).append 1 (Grid.page4608.price.slice 385 1))
private theorem q32xRead25Ok : q32xRead25.Valid 2 Sample.U :=
  ((Grid.verified5632.2.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.verified4608.2.slice (i:=385) (m:=1) (by decide +kernel)))
private def q32xRead26 : Source := (Grid.page0.discount.pull 2 0xe03)
private theorem q32xRead26Ok : q32xRead26.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0xe03)
private def q32xRead27 : Source := (Grid.aux0.psi.pull 2 0x802)
private theorem q32xRead27Ok : q32xRead27.Valid 2 Sample.psi :=
  (Grid.certified0.psi.short 2 0x802 (by decide +kernel))
private def q32xRead28 : Source := (Grid.aux0.psi.pull 2 0xa03)
private theorem q32xRead28Ok : q32xRead28.Valid 2 Sample.psi :=
  (Grid.certified0.psi.short 2 0xa03 (by decide +kernel))
private def q32xRead29 : Source := (Grid.aux0.psi.pull 2 0x0)
private theorem q32xRead29Ok : q32xRead29.Valid 2 Sample.psi :=
  (Grid.certified0.psi.short 2 0x0 (by decide +kernel))
private def q32xRead30 : Source := (Grid.aux0.psi.pull 2 0x1606)
private theorem q32xRead30Ok : q32xRead30.Valid 2 Sample.psi :=
  (Grid.certified0.psi.short 2 0x1606 (by decide +kernel))
def q32xInput : Cubes := ⟨⟨⟨0x040001200000000000000000000000000400015000000000,true⟩,⟨0x040001500000000000000000000000000400018000000000,true⟩⟩,⟨⟨0x04000007ae147ae1000000000000000004000007ae147ae1,true⟩,⟨0x0400000ac083126f00000000000000000400000ac083126f,true⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040000100000000000000000000000000400000800000000,true⟩⟩,⟨⟨0x040000800000000000000000000000000400008000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q32xLeaf : LeafData := ⟨⟨⟨q32xRead1,q32xRead2⟩,⟨⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨q32xRead3,q32xRead4⟩⟩,⟨⟨0x040000f51000000000000000000000000400011570000000,true⟩,⟨q32xRead5,q32xRead6⟩⟩,⟨0x040017cf3cf3ce550000000000000000040017cf3cf3ce55,0x040021555555568d0000000000000000040021555555568d⟩,⟨q32xRead7,q32xRead2⟩,⟨⟨q32xRead8,⟨q32xRead9,q32xRead10⟩⟩,⟨q32xRead11,⟨q32xRead12,q32xRead13⟩⟩⟩,⟨q32xRead14,q32xRead15⟩,⟨q32xRead16,q32xRead17⟩,⟨⟨0x04000113fe2bbf9700000000000000000400010d69cde6a9,0x0400011e56b7e5eb0000000000000000040001140cad7a3c⟩,⟨0x040011f66c9e82af0000000000000000040012c14a7bb5aa,0x04001a43adf6d4fc000000000000000004001b40a2b2daaf⟩,⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x0400002d413cccfe00000000000000000400002000000000,true⟩⟩⟩,⟨⟨q32xRead18,(some ⟨⟨q32xRead19,⟨q32xRead20,q32xRead21⟩⟩,⟨q32xRead9,q32xRead13⟩,⟨⟨q32xRead8,⟨q32xRead9,q32xRead10⟩⟩,⟨q32xRead11,⟨q32xRead12,q32xRead13⟩⟩⟩⟩)⟩,⟨⟨q32xRead22,q32xRead23⟩,⟨q32xRead24,q32xRead25⟩,q32xRead26,q32xRead3,⟨0x0400015e467b9cbe000000000000000004000149870c3255,0x0400017b10689ad800000000000000000400015e467bd782⟩,⟨0x040000f836523daa00000000000000000400010997286289,0x040000f836556532000000000000000004000109972bff1a⟩,⟨0x040001099728b0a900000000000000000400011ca9488662,0x04000109972c4d3a00000000000000000400011ca94cac7f⟩⟩,⟨⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000ff546b1c5f0000000000000000040000ffaa18c479,0x040001000000000000000000000000000400010000000000,0x040000ffb65ad7800000000000000000040000ffdb281f16,0x040000ffb65ad7810000000000000000040000ffdb281f17⟩,⟨0x04000056d74e9d55000000000000000004000061e6bc6875,0x04000061e6bc840000000000000000000400006d756f8aa7,0x0400005c4c86aa95000000000000000004000067a0e461bc,0x0400005c4c86aa96000000000000000004000067a0e461bd⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000fae8ab484f0000000000000000040000fddd62c011,0x040001000000000000000000000000000400010000000000,0x040000fda82746e10000000000000000040000ff0603e52e,0x040000fda82746e20000000000000000040000ff0603e52f⟩⟩,⟨0x040000f836523daa00000000000000000400010997286289,0x04000109972c4d3a00000000000000000400011ca94cac7f,0x04000100ae1d865b000000000000000004000112ec950a84,0x04000100ae1d865c000000000000000004000112ec950a85⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩⟩,(some ⟨⟨⟨q32xRead27,q32xRead28⟩,⟨q32xRead9,q32xRead13⟩,⟨⟨q32xRead8,⟨q32xRead9,q32xRead10⟩⟩,⟨q32xRead11,⟨q32xRead12,q32xRead13⟩⟩⟩,⟨q32xRead29,q32xRead30⟩,⟨0x040000ffaa05637f0000000000000000040000ffd500379a,0x040001000000000000000000000000000400010000000000⟩⟩,⟨0x040000f6ab36bcf10000000000000000040001081de8c8b8,0x0400010b6cd977b600000000000000000400011e9767d63c,0x04000100a0c3709d000000000000000004000112e541a1bc,0x04000100a0c3709e000000000000000004000112e541a1bd⟩⟩)⟩
theorem q32xLeafValid : q32xLeaf.Valid 2 := ⟨⟨⟨q32xRead1Ok,q32xRead2Ok⟩,⟨q32xRead3Ok,q32xRead4Ok⟩,⟨q32xRead5Ok,q32xRead6Ok⟩,⟨q32xRead7Ok,q32xRead2Ok⟩,⟨⟨q32xRead8Ok,⟨q32xRead9Ok,q32xRead10Ok⟩⟩,⟨q32xRead11Ok,⟨q32xRead12Ok,q32xRead13Ok⟩⟩⟩,⟨q32xRead14Ok,q32xRead15Ok⟩,⟨q32xRead16Ok,q32xRead17Ok⟩⟩,⟨⟨q32xRead18Ok,(by intro t ht; cases ht; exact ⟨⟨q32xRead19Ok,⟨q32xRead20Ok,q32xRead21Ok⟩⟩,⟨q32xRead9Ok,q32xRead13Ok⟩,⟨⟨q32xRead8Ok,⟨q32xRead9Ok,q32xRead10Ok⟩⟩,⟨q32xRead11Ok,⟨q32xRead12Ok,q32xRead13Ok⟩⟩⟩⟩)⟩,⟨⟨q32xRead22Ok,q32xRead23Ok⟩,⟨q32xRead24Ok,q32xRead25Ok⟩,q32xRead26Ok,q32xRead3Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q32xRead27Ok,q32xRead28Ok⟩,⟨q32xRead9Ok,q32xRead13Ok⟩,⟨⟨q32xRead8Ok,⟨q32xRead9Ok,q32xRead10Ok⟩⟩,⟨q32xRead11Ok,⟨q32xRead12Ok,q32xRead13Ok⟩⟩⟩,⟨q32xRead29Ok,q32xRead30Ok⟩⟩)⟩
theorem q32xCheck : Mixed.Tiny.direct q32xLeaf 2 pMiddleFour .small q32xInput = true := by decide +kernel
theorem q32xDone  : Solved pMiddleFour .small 1 2 q32xInput := Mixed.Tiny.direct_sound q32xLeafValid q32xCheck
end FreeOrder.FullInfo.Packed.GenFourSmall
