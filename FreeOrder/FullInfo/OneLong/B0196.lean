import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOneLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q196xRead1 : Source := ((Grid.page12800.discount.slice 256 1).append 1 (Grid.page14336.discount.slice 256 1))
private theorem q196xRead1Ok : q196xRead1.Valid 2 Sample.v :=
  ((Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified14336.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q196xRead2 : Source := ((Grid.page13824.discount.slice 0 1).append 1 (Grid.page15360.discount.slice 0 1))
private theorem q196xRead2Ok : q196xRead2.Valid 2 Sample.v :=
  ((Grid.verified13824.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified15360.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q196xRead3 : Source := (Grid.page0.discount.pull 2 0x1408)
private theorem q196xRead3Ok : q196xRead3.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x1408)
private def q196xRead4 : Source := (Grid.page0.discount.pull 2 0x1609)
private theorem q196xRead4Ok : q196xRead4.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x1609)
private def q196xRead5 : Source := (Grid.page8704.discount.pull 2 0x1ba52)
private theorem q196xRead5Ok : q196xRead5.Valid 2 Sample.v :=
  (Grid.verified8704.1.pullFull 2 0x1ba52)
private def q196xRead6 : Source := (Grid.page8704.discount.pull 2 0x1bc53)
private theorem q196xRead6Ok : q196xRead6.Valid 2 Sample.v :=
  (Grid.verified8704.1.pullFull 2 0x1bc53)
private def q196xRead7 : Source := ((Grid.page12800.discount.slice 62 1).append 1 (Grid.page14336.discount.slice 62 1))
private theorem q196xRead7Ok : q196xRead7.Valid 2 Sample.v :=
  ((Grid.verified12800.1.slice (i:=62) (m:=1) (by decide +kernel)).append (Grid.verified14336.1.slice (i:=62) (m:=1) (by decide +kernel)))
private def q196xRead8 : Source := ((Grid.page13312.discount.slice 451 1).append 1 (Grid.page14848.discount.slice 487 1))
private theorem q196xRead8Ok : q196xRead8.Valid 2 Sample.v :=
  ((Grid.verified13312.1.slice (i:=451) (m:=1) (by decide +kernel)).append (Grid.verified14848.1.slice (i:=487) (m:=1) (by decide +kernel)))
private def q196xRead9 : Source := (Grid.aux0.phi.pull 2 0x303c)
private theorem q196xRead9Ok : q196xRead9.Valid 2 Sample.phi :=
  (Grid.certified0.phi.short 2 0x303c (by decide +kernel))
private def q196xRead10 : Source := (Grid.aux0.dphi.pull 2 0x303c)
private theorem q196xRead10Ok : q196xRead10.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x303c (by decide +kernel))
private def q196xRead11 : Source := (Grid.aux0.dphi.pull 2 0x323d)
private theorem q196xRead11Ok : q196xRead11.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x323d (by decide +kernel))
private def q196xRead12 : Source := (Grid.aux0.phi.pull 2 0x182c1)
private theorem q196xRead12Ok : q196xRead12.Valid 2 Sample.phi :=
  (Grid.certified0.phi.short 2 0x182c1 (by decide +kernel))
private def q196xRead13 : Source := (Grid.aux0.dphi.pull 2 0x182c1)
private theorem q196xRead13Ok : q196xRead13.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x182c1 (by decide +kernel))
private def q196xRead14 : Source := (Grid.aux0.dphi.pull 2 0x184c2)
private theorem q196xRead14Ok : q196xRead14.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0x184c2 (by decide +kernel))
private def q196xRead15 : Source := (Grid.aux0.sinc.pull 2 0x303c)
private theorem q196xRead15Ok : q196xRead15.Valid 2 Sample.sinc :=
  (Grid.certified0.sinc.short 2 0x303c (by decide +kernel))
private def q196xRead16 : Source := (Grid.aux0.sinc.pull 2 0x184c2)
private theorem q196xRead16Ok : q196xRead16.Valid 2 Sample.sinc :=
  (Grid.certified0.sinc.short 2 0x184c2 (by decide +kernel))
private def q196xRead17 : Source := (Grid.aux0.th.pull 2 0x303c)
private theorem q196xRead17Ok : q196xRead17.Valid 2 Sample.th :=
  (Grid.certified0.th.short 2 0x303c (by decide +kernel))
private def q196xRead18 : Source := (Grid.aux0.th.pull 2 0x184c2)
private theorem q196xRead18Ok : q196xRead18.Valid 2 Sample.th :=
  (Grid.certified0.th.short 2 0x184c2 (by decide +kernel))
private def q196xRead19 : Source := ((Grid.page13312.discount.slice 128 1).append 1 (Grid.page14848.discount.slice 128 1))
private theorem q196xRead19Ok : q196xRead19.Valid 2 Sample.v :=
  ((Grid.verified13312.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified14848.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q196xRead20 : Source := (Grid.aux0.phi.pull 2 0xb475)
private theorem q196xRead20Ok : q196xRead20.Valid 2 Sample.phi :=
  (Grid.certified0.phi.short 2 0xb475 (by decide +kernel))
private def q196xRead21 : Source := (Grid.aux0.dphi.pull 2 0xb475)
private theorem q196xRead21Ok : q196xRead21.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0xb475 (by decide +kernel))
private def q196xRead22 : Source := (Grid.aux0.dphi.pull 2 0xb676)
private theorem q196xRead22Ok : q196xRead22.Valid 2 Sample.dphi :=
  (Grid.certified0.dphi.short 2 0xb676 (by decide +kernel))
private def q196xRead23 : Source := ((Grid.page12800.price.slice 256 1).append 1 (Grid.page14336.price.slice 256 1))
private theorem q196xRead23Ok : q196xRead23.Valid 2 Sample.U :=
  ((Grid.verified12800.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified14336.2.slice (i:=256) (m:=1) (by decide +kernel)))
private def q196xRead24 : Source := ((Grid.page13824.price.slice 1 1).append 1 (Grid.page15360.price.slice 1 1))
private theorem q196xRead24Ok : q196xRead24.Valid 2 Sample.U :=
  ((Grid.verified13824.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified15360.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q196xRead25 : Source := ((Grid.page13312.price.slice 128 1).append 1 (Grid.page14848.price.slice 128 1))
private theorem q196xRead25Ok : q196xRead25.Valid 2 Sample.U :=
  ((Grid.verified13312.2.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified14848.2.slice (i:=128) (m:=1) (by decide +kernel)))
private def q196xRead26 : Source := ((Grid.page13312.price.slice 129 1).append 1 (Grid.page14848.price.slice 129 1))
private theorem q196xRead26Ok : q196xRead26.Valid 2 Sample.U :=
  ((Grid.verified13312.2.slice (i:=129) (m:=1) (by decide +kernel)).append (Grid.verified14848.2.slice (i:=129) (m:=1) (by decide +kernel)))
private def q196xRead27 : Source := (Grid.page0.discount.pull 2 0xca5d)
private theorem q196xRead27Ok : q196xRead27.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0xca5d)
private def q196xRead28 : Source := (Grid.page0.discount.pull 2 0x2e15)
private theorem q196xRead28Ok : q196xRead28.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x2e15)
private def q196xRead29 : Source := (Grid.aux0.psi.pull 2 0xb475)
private theorem q196xRead29Ok : q196xRead29.Valid 2 Sample.psi :=
  (Grid.certified0.psi.short 2 0xb475 (by decide +kernel))
private def q196xRead30 : Source := (Grid.aux0.psi.pull 2 0xb676)
private theorem q196xRead30Ok : q196xRead30.Valid 2 Sample.psi :=
  (Grid.certified0.psi.short 2 0xb676 (by decide +kernel))
private def q196xRead31 : Source := (Grid.aux0.psi.pull 2 0x303c)
private theorem q196xRead31Ok : q196xRead31.Valid 2 Sample.psi :=
  (Grid.certified0.psi.short 2 0x303c (by decide +kernel))
private def q196xRead32 : Source := (Grid.aux0.psi.pull 2 0x184c2)
private theorem q196xRead32Ok : q196xRead32.Valid 2 Sample.psi :=
  (Grid.certified0.psi.short 2 0x184c2 (by decide +kernel))
private def q196xRead33 : Source := (Grid.page0.discount.pull 2 0x303c)
private theorem q196xRead33Ok : q196xRead33.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x303c)
private def q196xRead34 : Source := (Grid.page0.discount.pull 2 0x182c1)
private theorem q196xRead34Ok : q196xRead34.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x182c1)
private def q196xRead35 : Source := (Grid.page0.discount.pull 2 0x9266)
private theorem q196xRead35Ok : q196xRead35.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x9266)
private def q196xRead36 : Source := (Grid.page0.discount.pull 2 0x25f27)
private theorem q196xRead36Ok : q196xRead36.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x25f27)
def q196xInput : Cubes := ⟨⟨⟨0x040003900000000000000000000000000400033000000000,true⟩,⟨0x040003c00000000000000000000000000400036000000000,true⟩⟩,⟨⟨0x0400000189374bc600000000000000000400000189374bc6,true⟩,⟨0x04000003126e978e000000000000000004000003126e978e,true⟩⟩,⟨⟨0x0400010000000000000000000000000004000276f8000000,true⟩,⟨0x040003edf00000000000000000000000040003edf0000000,true⟩⟩,⟨⟨0x040000f0000000000000000000000000040000e000000000,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q196xLeaf : LeafData := ⟨⟨⟨q196xRead1,q196xRead2⟩,⟨⟨0x04000000a000000000000000000000000400000080000000,true⟩,⟨q196xRead3,q196xRead4⟩⟩,⟨⟨0x0400022dd000000000000000000000000400022520000000,true⟩,⟨q196xRead5,q196xRead6⟩⟩,⟨0x04005355555542ab000000000000000004005355555542ab,0x0400a6aaaaaaf1d900000000000000000400a6aaaaaaf1d9⟩,⟨q196xRead7,q196xRead8⟩,⟨⟨q196xRead9,⟨q196xRead10,q196xRead11⟩⟩,⟨q196xRead12,⟨q196xRead13,q196xRead14⟩⟩⟩,⟨q196xRead15,q196xRead16⟩,⟨q196xRead17,q196xRead18⟩,⟨⟨0x0400010024b47f220000000000000000040001004f223734,0x040001003a0188c90000000000000000040001007aeb9321⟩,⟨0x04002883ebb331400000000000000000040027fae0973322,0x040051830349ad7700000000000000000400509eb2734527⟩,⟨0x04000041263072c6000000000000000004000041263072c6,0x0400010000000000000000000000000004000067dd9d6226⟩,⟨0x040000ff580173030000000000000000040000ff7857cb29,true⟩,⟨0x04000166d4b77c13000000000000000004000166d406df3d,true⟩⟩⟩,⟨⟨q196xRead19,(some ⟨⟨q196xRead20,⟨q196xRead21,q196xRead22⟩⟩,⟨q196xRead10,q196xRead14⟩,⟨⟨q196xRead9,⟨q196xRead10,q196xRead11⟩⟩,⟨q196xRead12,⟨q196xRead13,q196xRead14⟩⟩⟩⟩)⟩,⟨⟨q196xRead23,q196xRead24⟩,⟨q196xRead25,q196xRead26⟩,q196xRead27,q196xRead28,⟨0x040001062a60fdd800000000000000000400010911f8d9d2,0x0400010779645ebb00000000000000000400010b0572f23c⟩,⟨0x0400021f9eb1f1880000000000000000040001f1bcaa551d,0x0400021f9ec113060000000000000000040001f1bcb70455⟩,⟨0x04000234dfc03fdb0000000000000000040002092dff6a2c,0x04000234dfd096270000000000000000040002092e0d5279⟩⟩,⟨⟨0x04000041263072c6000000000000000004000041263072c6,0x0400010000000000000000000000000004000067dd9d6226,0x04000067dd9d622500000000000000000400005012b05ca9,0x04000067dd9d622600000000000000000400005012b05caa⟩,⟨0x040000f478e9dcd00000000000000000040000f478e9dcd0,0x040000fe792114df0000000000000000040000fc44f49c85,0x040000fa71cbc8ca0000000000000000040000f8d7068980,0x040000fa71cbc8cb0000000000000000040000f8d7068981⟩,⟨0x040000dac3c573640000000000000000040000cd2f91b4a2,0x040000e057f9f6430000000000000000040000d464cad7e0,0x040000dda658b3d20000000000000000040000d0e57e47bd,0x040000dda658b3d30000000000000000040000d0e57e47be⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000e6535e74c40000000000000000040000dc463652ea,0x040000fa1e27b5a90000000000000000040000ec16b63106,0x040000f0ad92372f0000000000000000040000e48a6e5e33,0x040000f0ad9237300000000000000000040000e48a6e5e34⟩⟩,⟨0x0400021f9eb1f1880000000000000000040001f1bcaa551d,0x04000234dfd096270000000000000000040002092e0d5279,0x0400022a67b7f83f0000000000000000040001fd921571e8,0x0400022a67b7f8400000000000000000040001fd921571e9⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨⟨0x04005355555542ab000000000000000004005355555542ab,0x0400a6aaaaaaf1d900000000000000000400a6aaaaaaf1d9,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,⟨0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩,0x040000000000000000000000000000000400000000000000,0x040000000000000000000000000000000400000000000000⟩⟩,(some ⟨⟨⟨q196xRead29,q196xRead30⟩,⟨q196xRead10,q196xRead14⟩,⟨⟨q196xRead9,⟨q196xRead10,q196xRead11⟩⟩,⟨q196xRead12,⟨q196xRead13,q196xRead14⟩⟩⟩,⟨q196xRead31,q196xRead32⟩,⟨0x040000fa0305a3450000000000000000040000fa0305a345,0x040000ff3b96f22b0000000000000000040000fe1c9c8326⟩⟩,⟨0x0400021bd2036bd10000000000000000040001ed8e432e27,0x0400023723cf2b6500000000000000000400020ad0a397e3,0x04000229249bd3db0000000000000000040001fbc3a25d3c,0x04000229249bd3dc0000000000000000040001fbc3a25d3d⟩⟩)⟩
theorem q196xLeafValid : q196xLeaf.Valid 2 := ⟨⟨⟨q196xRead1Ok,q196xRead2Ok⟩,⟨q196xRead3Ok,q196xRead4Ok⟩,⟨q196xRead5Ok,q196xRead6Ok⟩,⟨q196xRead7Ok,q196xRead8Ok⟩,⟨⟨q196xRead9Ok,⟨q196xRead10Ok,q196xRead11Ok⟩⟩,⟨q196xRead12Ok,⟨q196xRead13Ok,q196xRead14Ok⟩⟩⟩,⟨q196xRead15Ok,q196xRead16Ok⟩,⟨q196xRead17Ok,q196xRead18Ok⟩⟩,⟨⟨q196xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q196xRead20Ok,⟨q196xRead21Ok,q196xRead22Ok⟩⟩,⟨q196xRead10Ok,q196xRead14Ok⟩,⟨⟨q196xRead9Ok,⟨q196xRead10Ok,q196xRead11Ok⟩⟩,⟨q196xRead12Ok,⟨q196xRead13Ok,q196xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q196xRead23Ok,q196xRead24Ok⟩,⟨q196xRead25Ok,q196xRead26Ok⟩,q196xRead27Ok,q196xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q196xRead29Ok,q196xRead30Ok⟩,⟨q196xRead10Ok,q196xRead14Ok⟩,⟨⟨q196xRead9Ok,⟨q196xRead10Ok,q196xRead11Ok⟩⟩,⟨q196xRead12Ok,⟨q196xRead13Ok,q196xRead14Ok⟩⟩⟩,⟨q196xRead31Ok,q196xRead32Ok⟩⟩)⟩
def q196xPay : BasicRead := ⟨⟨q196xRead33,q196xRead34⟩,⟨q196xRead35,q196xRead36⟩,(.right ⟨0x0400076bdad880fb000000000000000004000589abdabbd2,0x04000951d72a0d3a0000000000000000040006fa9b63f386⟩ ⟨⟨0x0400021f9eb1f1880000000000000000040001f1bcaa551d,0x04000234dfd096270000000000000000040002092e0d5279⟩,⟨0x0400001308d761fc000000000000000004000014ae58d88e,0x040000578ba71b81000000000000000004000030d84a3236⟩⟩),⟨0x040015b61a96823e0000000000000000040015b61a96823e,0x040015b61a96823f0000000000000000040015b61a96823f⟩,⟨0x040023404f84657000000000000000000400183a4fdcf5fb,0x040023404f84657100000000000000000400183a4fdcf5fc⟩⟩
theorem q196xPayValid : q196xPay.Valid 2 := ⟨⟨q196xRead33Ok,q196xRead34Ok⟩,⟨q196xRead35Ok,q196xRead36Ok⟩⟩
theorem q196xCheck : Mixed.Crossing.basic q196xLeaf 2 pMiddleOne .long q196xInput q196xPay = true := by decide +kernel
theorem q196xDone  : Solved pMiddleOne .long 1 2 q196xInput := Mixed.Crossing.basic_sound q196xLeafValid q196xPayValid q196xCheck
end FreeOrder.FullInfo.Packed.GenOneLong
