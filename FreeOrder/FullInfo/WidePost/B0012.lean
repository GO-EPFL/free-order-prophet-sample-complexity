import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page08
import FreeOrder.FullInfo.AuxGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WidePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenWidePost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q12xRead1 : Source := (Grid.page10752.discount.pull 2 0x0)
private theorem q12xRead1Ok : q12xRead1.Valid 2 Sample.v :=
  (Grid.verified10752.1.pullFull 2 0x0)
private def q12xRead2 : Source := (Grid.page11264.discount.pull 2 0x20100)
private theorem q12xRead2Ok : q12xRead2.Valid 2 Sample.v :=
  (Grid.verified11264.1.pullFull 2 0x20100)
private def q12xRead3 : Source := ((Grid.page512.discount.slice 22 1).append 1 (Grid.page1024.discount.slice 38 1))
private theorem q12xRead3Ok : q12xRead3.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=22) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=38) (m:=1) (by decide +kernel)))
private def q12xRead4 : Source := ((Grid.page512.discount.slice 23 1).append 1 (Grid.page1024.discount.slice 39 1))
private theorem q12xRead4Ok : q12xRead4.Valid 2 Sample.v :=
  ((Grid.verified512.1.slice (i:=23) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=39) (m:=1) (by decide +kernel)))
private def q12xRead5 : Source := ((Grid.page2560.discount.slice 82 1).append 1 (Grid.page1024.discount.slice 456 1))
private theorem q12xRead5Ok : q12xRead5.Valid 2 Sample.v :=
  ((Grid.verified2560.1.slice (i:=82) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=456) (m:=1) (by decide +kernel)))
private def q12xRead6 : Source := ((Grid.page2560.discount.slice 83 1).append 1 (Grid.page1024.discount.slice 457 1))
private theorem q12xRead6Ok : q12xRead6.Valid 2 Sample.v :=
  ((Grid.verified2560.1.slice (i:=83) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=457) (m:=1) (by decide +kernel)))
private def q12xRead7 : Source := ((Grid.page1536.discount.slice 338 1).append 1 (Grid.page512.discount.slice 200 1))
private theorem q12xRead7Ok : q12xRead7.Valid 2 Sample.v :=
  ((Grid.verified1536.1.slice (i:=338) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=200) (m:=1) (by decide +kernel)))
private def q12xRead8 : Source := ((Grid.aux8704.phi.slice 174 1).append 1 (Grid.aux9984.phi.slice 56 1))
private theorem q12xRead8Ok : q12xRead8.Valid 2 Sample.phi :=
  ((Grid.certified8704.phi.slice (i:=174) (m:=1) (by decide +kernel)).append (Grid.certified9984.phi.slice (i:=56) (m:=1) (by decide +kernel)))
private def q12xRead9 : Source := ((Grid.aux8704.dphi.slice 174 1).append 1 (Grid.aux9984.dphi.slice 56 1))
private theorem q12xRead9Ok : q12xRead9.Valid 2 Sample.dphi :=
  ((Grid.certified8704.dphi.slice (i:=174) (m:=1) (by decide +kernel)).append (Grid.certified9984.dphi.slice (i:=56) (m:=1) (by decide +kernel)))
private def q12xRead10 : Source := ((Grid.aux8704.dphi.slice 175 1).append 1 (Grid.aux9984.dphi.slice 57 1))
private theorem q12xRead10Ok : q12xRead10.Valid 2 Sample.dphi :=
  ((Grid.certified8704.dphi.slice (i:=175) (m:=1) (by decide +kernel)).append (Grid.certified9984.dphi.slice (i:=57) (m:=1) (by decide +kernel)))
private def q12xRead11 : Source := ((Grid.aux8704.sinc.slice 174 1).append 1 (Grid.aux9984.sinc.slice 56 1))
private theorem q12xRead11Ok : q12xRead11.Valid 2 Sample.sinc :=
  ((Grid.certified8704.sinc.slice (i:=174) (m:=1) (by decide +kernel)).append (Grid.certified9984.sinc.slice (i:=56) (m:=1) (by decide +kernel)))
private def q12xRead12 : Source := ((Grid.aux8704.sinc.slice 175 1).append 1 (Grid.aux9984.sinc.slice 57 1))
private theorem q12xRead12Ok : q12xRead12.Valid 2 Sample.sinc :=
  ((Grid.certified8704.sinc.slice (i:=175) (m:=1) (by decide +kernel)).append (Grid.certified9984.sinc.slice (i:=57) (m:=1) (by decide +kernel)))
private def q12xRead13 : Source := ((Grid.aux8704.th.slice 174 1).append 1 (Grid.aux9984.th.slice 56 1))
private theorem q12xRead13Ok : q12xRead13.Valid 2 Sample.th :=
  ((Grid.certified8704.th.slice (i:=174) (m:=1) (by decide +kernel)).append (Grid.certified9984.th.slice (i:=56) (m:=1) (by decide +kernel)))
private def q12xRead14 : Source := ((Grid.aux8704.th.slice 175 1).append 1 (Grid.aux9984.th.slice 57 1))
private theorem q12xRead14Ok : q12xRead14.Valid 2 Sample.th :=
  ((Grid.certified8704.th.slice (i:=175) (m:=1) (by decide +kernel)).append (Grid.certified9984.th.slice (i:=57) (m:=1) (by decide +kernel)))
def q12xInput : Cubes := ⟨⟨⟨0x040002a0000000000000000000000000040002a000000000,true⟩,⟨0x040002d0000000000000000000000000040002d000000000,true⟩⟩,⟨⟨0x04000068f5c28f5c00000000000000000400003c28f5c28f,true⟩,⟨0x0400007ae147ae150000000000000000040000451eb851eb,true⟩⟩,⟨⟨0x040006132d2d2d2b00000000000000000400093bc400000b,true⟩,⟨0x0400066f8f9c18fe000000000000000004000ad66000000e,true⟩⟩,⟨⟨0x0400010ab24da6d400000000000000000400010c707e106a,true⟩,⟨0x0400012d4cad1b21000000000000000004000182feeb63a7,true⟩⟩⟩
def q12xContract : ContractData := ⟨⟨q12xRead1,q12xRead2⟩,⟨⟨0x040000426000000000000000000000000400002160000000,true⟩,⟨q12xRead3,q12xRead4⟩⟩,⟨⟨0x0400005c800000000000000000000000040000a520000000,true⟩,⟨q12xRead5,q12xRead6⟩⟩,⟨0x04000215555555530000000000000000040003b425ed0982,0x0400027063e706400000000000000000040004415c9882c0⟩,⟨q12xRead7,q12xRead5⟩,⟨⟨q12xRead8,⟨q12xRead9,q12xRead10⟩⟩,⟨q12xRead8,⟨q12xRead9,q12xRead10⟩⟩⟩,⟨q12xRead11,q12xRead12⟩,⟨q12xRead13,q12xRead14⟩,⟨⟨0x040001f18863f8ca0000000000000000040001613aea4dcd,0x04000367c2e6964a0000000000000000040001ab05f1da49⟩,⟨0x04000121c91acc02000000000000000004000244ab907e5c,0x0400016ffde7df740000000000000000040002ca7f9a8333⟩,⟨0x0400002ad20173ce00000000000000000400001bc17770c5,0x0400002a23fb6dfb00000000000000000400001bb9aa2e56⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x04000171a7bf11f00000000000000000040001d6fe11d177,true⟩⟩⟩
theorem q12xContractValid : q12xContract.Valid 2 := ⟨⟨q12xRead1Ok,q12xRead2Ok⟩,⟨q12xRead3Ok,q12xRead4Ok⟩,⟨q12xRead5Ok,q12xRead6Ok⟩,⟨q12xRead7Ok,q12xRead5Ok⟩,⟨⟨q12xRead8Ok,⟨q12xRead9Ok,q12xRead10Ok⟩⟩,⟨q12xRead8Ok,⟨q12xRead9Ok,q12xRead10Ok⟩⟩⟩,⟨q12xRead11Ok,q12xRead12Ok⟩,⟨q12xRead13Ok,q12xRead14Ok⟩⟩
theorem q12xCheck : Quick.ContractData.empty q12xContract 2 .post q12xInput = true := by decide +kernel
theorem q12xDone  : Solved pWide .post 1 2 q12xInput := Quick.empty q12xContractValid q12xCheck
end FreeOrder.FullInfo.Packed.GenWidePost
