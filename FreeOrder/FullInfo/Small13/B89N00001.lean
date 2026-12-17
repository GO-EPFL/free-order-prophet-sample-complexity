import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.SourceRoute
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q202xRead1 : Source := ⟨0x0,0x0400010000000000,0x0400010000000000⟩
private theorem q202xRead1Ok : q202xRead1.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q202xRead2 : Source := ⟨0x0c000,0x0400000000671530,0x0400000000671533⟩
private theorem q202xRead2Ok : q202xRead2.Valid 1 Sample.v :=
  (Grid.verified49152.1.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q202xRead3 : Source := ⟨0x01,0x040000fff0007ffc,0x040000fff0008001⟩
private theorem q202xRead3Ok : q202xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q202xRead4 : Source := ⟨0x0,0x0400008000000000,0x0400008000000000⟩
private theorem q202xRead4Ok : q202xRead4.Valid 1 Sample.phi :=
  (Grid.certified0.phi.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q202xRead5 : Source := ⟨0x0,0x0400002aaaaaaaaa,0x0400002aaaaaaaab⟩
private theorem q202xRead5Ok : q202xRead5.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q202xRead6 : Source := ⟨0x01,0x0400002aaa555555,0x0400002ab4004001⟩
private theorem q202xRead6Ok : q202xRead6.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=1) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q202xRead7 : Source := ⟨0x0b85,0x040000a5267f196f,0x040000a526801dd4⟩
private theorem q202xRead7Ok : q202xRead7.Valid 1 Sample.phi :=
  (Grid.certified2816.phi.slice (i:=133) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q202xRead8 : Source := ⟨0x0b85,0x0400003df35e5f0f,0x0400003df3602e06⟩
private theorem q202xRead8Ok : q202xRead8.Valid 1 Sample.dphi :=
  (Grid.certified2816.dphi.slice (i:=133) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q202xRead9 : Source := ⟨0x0b86,0x0400003df571918a,0x0400003df5736037⟩
private theorem q202xRead9Ok : q202xRead9.Valid 1 Sample.dphi :=
  (Grid.certified2816.dphi.slice (i:=134) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q202xRead10 : Source := ⟨0x0,0x0400010000000000,0x0400010000000000⟩
private theorem q202xRead10Ok : q202xRead10.Valid 1 Sample.sinc :=
  (Grid.certified0.sinc.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q202xRead11 : Source := ⟨0x0b86,0x040000b6788757a6,0x040000b678878411⟩
private theorem q202xRead11Ok : q202xRead11.Valid 1 Sample.sinc :=
  (Grid.certified2816.sinc.slice (i:=134) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q202xRead12 : Source := ⟨0x0,0x0400008000000000,0x0400008000000000⟩
private theorem q202xRead12Ok : q202xRead12.Valid 1 Sample.th :=
  (Grid.certified0.th.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q202xRead13 : Source := ⟨0x0b86,0x0400007abd626520,0x0400007abd628d53⟩
private theorem q202xRead13Ok : q202xRead13.Valid 1 Sample.th :=
  (Grid.certified2816.th.slice (i:=134) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
def q202xInput : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x04000c0000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x040000ffffffffd7,true⟩⟩⟩
def q202xContract : ContractData := ⟨⟨q202xRead1,q202xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q202xRead1,q202xRead3⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q202xRead1,q202xRead3⟩⟩,⟨0x040001638e38e38d,0x0400021555555558⟩,⟨q202xRead1,q202xRead2⟩,⟨⟨q202xRead4,⟨q202xRead5,q202xRead6⟩⟩,⟨q202xRead7,⟨q202xRead8,q202xRead9⟩⟩⟩,⟨q202xRead10,q202xRead11⟩,⟨q202xRead12,q202xRead13⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040000b1c71c71c5,0x04000215547e9437⟩,⟨0x0400010000000000,0x0400010000000000⟩,⟨0x0400000000000000,true⟩,⟨0x040000b504f333f9,true⟩⟩⟩
theorem q202xContractValid : q202xContract.Valid 1 := ⟨⟨q202xRead1Ok,q202xRead2Ok⟩,⟨q202xRead1Ok,q202xRead3Ok⟩,⟨q202xRead1Ok,q202xRead3Ok⟩,⟨q202xRead1Ok,q202xRead2Ok⟩,⟨⟨q202xRead4Ok,⟨q202xRead5Ok,q202xRead6Ok⟩⟩,⟨q202xRead7Ok,⟨q202xRead8Ok,q202xRead9Ok⟩⟩⟩,⟨q202xRead10Ok,q202xRead11Ok⟩,⟨q202xRead12Ok,q202xRead13Ok⟩⟩
def q202xLeft : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x0400060000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x040000ffff98ead0,true⟩⟩⟩
def q202xRight : Cubes := ⟨⟨⟨0x0400060000000000,true⟩,⟨0x04000c0000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x040000ffff98ead0,true⟩⟩⟩
theorem q202xCheck : q202xContract.branchTo 1 .small q202xInput .r ⟨0x0400010000000000,true⟩ ⟨0x0400006000000001,true⟩ q202xLeft q202xRight = true := by decide +kernel
theorem q202xDone (hl : Solved p13 .small 88 1 q202xLeft) (hr : Solved p13 .small 88 1 q202xRight) : Solved p13 .small 89 1 q202xInput := q202xContractValid.branchTo q202xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall13
