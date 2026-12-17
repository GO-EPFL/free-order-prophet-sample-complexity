import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.SourceRoute
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q206xRead1 : Source := ⟨0x0,0x0400010000000000,0x0400010000000000⟩
private theorem q206xRead1Ok : q206xRead1.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q206xRead2 : Source := ⟨0x018000,0x0400000000000029,0x040000000000002a⟩
private theorem q206xRead2Ok : q206xRead2.Valid 1 Sample.v :=
  (Grid.verified98304.1.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q206xRead3 : Source := ⟨0x01,0x040000fff0007ffc,0x040000fff0008001⟩
private theorem q206xRead3Ok : q206xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q206xRead4 : Source := ⟨0x0,0x0400008000000000,0x0400008000000000⟩
private theorem q206xRead4Ok : q206xRead4.Valid 1 Sample.phi :=
  (Grid.certified0.phi.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q206xRead5 : Source := ⟨0x0,0x0400002aaaaaaaaa,0x0400002aaaaaaaab⟩
private theorem q206xRead5Ok : q206xRead5.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q206xRead6 : Source := ⟨0x01,0x0400002aaa555555,0x0400002ab4004001⟩
private theorem q206xRead6Ok : q206xRead6.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=1) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q206xRead7 : Source := ⟨0x0b85,0x040000a5267f196f,0x040000a526801dd4⟩
private theorem q206xRead7Ok : q206xRead7.Valid 1 Sample.phi :=
  (Grid.certified2816.phi.slice (i:=133) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q206xRead8 : Source := ⟨0x0b85,0x0400003df35e5f0f,0x0400003df3602e06⟩
private theorem q206xRead8Ok : q206xRead8.Valid 1 Sample.dphi :=
  (Grid.certified2816.dphi.slice (i:=133) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q206xRead9 : Source := ⟨0x0b86,0x0400003df571918a,0x0400003df5736037⟩
private theorem q206xRead9Ok : q206xRead9.Valid 1 Sample.dphi :=
  (Grid.certified2816.dphi.slice (i:=134) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q206xRead10 : Source := ⟨0x0,0x0400010000000000,0x0400010000000000⟩
private theorem q206xRead10Ok : q206xRead10.Valid 1 Sample.sinc :=
  (Grid.certified0.sinc.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q206xRead11 : Source := ⟨0x0b86,0x040000b6788757a6,0x040000b678878411⟩
private theorem q206xRead11Ok : q206xRead11.Valid 1 Sample.sinc :=
  (Grid.certified2816.sinc.slice (i:=134) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q206xRead12 : Source := ⟨0x0,0x0400008000000000,0x0400008000000000⟩
private theorem q206xRead12Ok : q206xRead12.Valid 1 Sample.th :=
  (Grid.certified0.th.slice (i:=0) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
private def q206xRead13 : Source := ⟨0x0b86,0x0400007abd626520,0x0400007abd628d53⟩
private theorem q206xRead13Ok : q206xRead13.Valid 1 Sample.th :=
  (Grid.certified2816.th.slice (i:=134) (m:=1) (by decide +kernel)).rewrite (by decide +kernel)
def q206xInput : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩⟩
def q206xContract : ContractData := ⟨⟨q206xRead1,q206xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q206xRead1,q206xRead3⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q206xRead1,q206xRead3⟩⟩,⟨0x040001638e38e38d,0x0400021555555558⟩,⟨q206xRead1,q206xRead2⟩,⟨⟨q206xRead4,⟨q206xRead5,q206xRead6⟩⟩,⟨q206xRead7,⟨q206xRead8,q206xRead9⟩⟩⟩,⟨q206xRead10,q206xRead11⟩,⟨q206xRead12,q206xRead13⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040000b1c71c71c5,0x0400021555555505⟩,⟨0x0400010000000000,0x0400010000000000⟩,⟨0x0400000000000000,true⟩,⟨0x040000b504f333f9,true⟩⟩⟩
theorem q206xContractValid : q206xContract.Valid 1 := ⟨⟨q206xRead1Ok,q206xRead2Ok⟩,⟨q206xRead1Ok,q206xRead3Ok⟩,⟨q206xRead1Ok,q206xRead3Ok⟩,⟨q206xRead1Ok,q206xRead2Ok⟩,⟨⟨q206xRead4Ok,⟨q206xRead5Ok,q206xRead6Ok⟩⟩,⟨q206xRead7Ok,⟨q206xRead8Ok,q206xRead9Ok⟩⟩⟩,⟨q206xRead10Ok,q206xRead11Ok⟩,⟨q206xRead12Ok,q206xRead13Ok⟩⟩
def q206xLeft : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x04000c0000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x040000ffffffffd7,true⟩⟩⟩
def q206xRight : Cubes := ⟨⟨⟨0x04000c0000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x040000ffffffffd7,true⟩⟩⟩
theorem q206xCheck : q206xContract.branchTo 1 .small q206xInput .r ⟨0x0400010000000000,true⟩ ⟨0x0400006000000001,true⟩ q206xLeft q206xRight = true := by decide +kernel
theorem q206xDone (hl : Solved p13 .small 89 1 q206xLeft) (hr : Solved p13 .small 89 1 q206xRight) : Solved p13 .small 90 1 q206xInput := q206xContractValid.branchTo q206xCheck hl hr
end FreeOrder.FullInfo.Packed.GenSmall13
