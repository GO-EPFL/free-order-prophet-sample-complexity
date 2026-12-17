import FreeOrder.FullInfo.AuxGrid.Page09
import FreeOrder.FullInfo.AuxGrid.Page19
import FreeOrder.FullInfo.AuxGrid.Page20
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page35
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page37
import FreeOrder.FullInfo.PriceGrid.Page41
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.PriceGrid.Page43
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.PriceGrid.Page46
import FreeOrder.FullInfo.PriceGrid.Page47
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q108xRead1 : Source := (((Grid.page92160.discount.slice 0 1).append 1 (Grid.page93696.discount.slice 0 1)).append 2 ((Grid.page95232.discount.slice 0 1).append 1 (Grid.page96768.discount.slice 0 1)))
private theorem q108xRead1Ok : q108xRead1.Valid 4 Sample.v :=
  (((Grid.verified92160.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified93696.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified95232.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified96768.1.slice (i:=0) (m:=1) (by decide +kernel))))
private def q108xRead2 : Source := (((Grid.page93696.discount.slice 0 1).append 1 (Grid.page95232.discount.slice 0 1)).append 2 ((Grid.page96768.discount.slice 0 1).append 1 (Grid.page98304.discount.slice 0 1)))
private theorem q108xRead2Ok : q108xRead2.Valid 4 Sample.v :=
  (((Grid.verified93696.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified95232.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified96768.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified98304.1.slice (i:=0) (m:=1) (by decide +kernel))))
private def q108xRead3 : Source := (Grid.page1536.discount.pull 4 0xaa552a954)
private theorem q108xRead3Ok : q108xRead3.Valid 4 Sample.v :=
  (Grid.verified1536.1.pullFull 4 0xaa552a954)
private def q108xRead4 : Source := (Grid.page1536.discount.pull 4 0xaad56ab55)
private theorem q108xRead4Ok : q108xRead4.Valid 4 Sample.v :=
  (Grid.verified1536.1.pullFull 4 0xaad56ab55)
private def q108xRead5 : Source := (Grid.page512.discount.pull 4 0x5028140a0)
private theorem q108xRead5Ok : q108xRead5.Valid 4 Sample.v :=
  (Grid.verified512.1.pullFull 4 0x5028140a0)
private def q108xRead6 : Source := (Grid.page512.discount.pull 4 0x50a8542a1)
private theorem q108xRead6Ok : q108xRead6.Valid 4 Sample.v :=
  (Grid.verified512.1.pullFull 4 0x50a8542a1)
private def q108xRead7 : Source := (((Grid.page71680.discount.slice 169 1).append 1 (Grid.page73216.discount.slice 169 1)).append 2 ((Grid.page74240.discount.slice 105 1).append 1 (Grid.page75776.discount.slice 105 1)))
private theorem q108xRead7Ok : q108xRead7.Valid 4 Sample.v :=
  (((Grid.verified71680.1.slice (i:=169) (m:=1) (by decide +kernel)).append (Grid.verified73216.1.slice (i:=169) (m:=1) (by decide +kernel))).append ((Grid.verified74240.1.slice (i:=105) (m:=1) (by decide +kernel)).append (Grid.verified75776.1.slice (i:=105) (m:=1) (by decide +kernel))))
private def q108xRead8 : Source := (((Grid.page83968.discount.slice 36 1).append 1 (Grid.page85504.discount.slice 36 1)).append 2 ((Grid.page86528.discount.slice 308 1).append 1 (Grid.page88064.discount.slice 308 1)))
private theorem q108xRead8Ok : q108xRead8.Valid 4 Sample.v :=
  (((Grid.verified83968.1.slice (i:=36) (m:=1) (by decide +kernel)).append (Grid.verified85504.1.slice (i:=36) (m:=1) (by decide +kernel))).append ((Grid.verified86528.1.slice (i:=308) (m:=1) (by decide +kernel)).append (Grid.verified88064.1.slice (i:=308) (m:=1) (by decide +kernel))))
private def q108xRead9 : Source := ((Grid.aux9472.phi.pull 2 0x1b6db).append 2 (Grid.aux9728.phi.pull 2 0x196cb))
private theorem q108xRead9Ok : q108xRead9.Valid 4 Sample.phi :=
  ((Grid.certified9472.phi.short 2 0x1b6db (by decide +kernel)).append (Grid.certified9728.phi.short 2 0x196cb (by decide +kernel)))
private def q108xRead10 : Source := ((Grid.aux9472.dphi.pull 2 0x1b6db).append 2 (Grid.aux9728.dphi.pull 2 0x196cb))
private theorem q108xRead10Ok : q108xRead10.Valid 4 Sample.dphi :=
  ((Grid.certified9472.dphi.short 2 0x1b6db (by decide +kernel)).append (Grid.certified9728.dphi.short 2 0x196cb (by decide +kernel)))
private def q108xRead11 : Source := ((Grid.aux9472.dphi.pull 2 0x1b8dc).append 2 (Grid.aux9728.dphi.pull 2 0x198cc))
private theorem q108xRead11Ok : q108xRead11.Valid 4 Sample.dphi :=
  ((Grid.certified9472.dphi.short 2 0x1b8dc (by decide +kernel)).append (Grid.certified9728.dphi.short 2 0x198cc (by decide +kernel)))
private def q108xRead12 : Source := ((Grid.aux20224.phi.pull 2 0xac56).append 2 (Grid.aux20736.phi.pull 2 0x12c96))
private theorem q108xRead12Ok : q108xRead12.Valid 4 Sample.phi :=
  ((Grid.certified20224.phi.short 2 0xac56 (by decide +kernel)).append (Grid.certified20736.phi.short 2 0x12c96 (by decide +kernel)))
private def q108xRead13 : Source := ((Grid.aux20224.dphi.pull 2 0xac56).append 2 (Grid.aux20736.dphi.pull 2 0x12c96))
private theorem q108xRead13Ok : q108xRead13.Valid 4 Sample.dphi :=
  ((Grid.certified20224.dphi.short 2 0xac56 (by decide +kernel)).append (Grid.certified20736.dphi.short 2 0x12c96 (by decide +kernel)))
private def q108xRead14 : Source := ((Grid.aux20224.dphi.pull 2 0xae57).append 2 (Grid.aux20736.dphi.pull 2 0x12e97))
private theorem q108xRead14Ok : q108xRead14.Valid 4 Sample.dphi :=
  ((Grid.certified20224.dphi.short 2 0xae57 (by decide +kernel)).append (Grid.certified20736.dphi.short 2 0x12e97 (by decide +kernel)))
private def q108xRead15 : Source := ((Grid.aux9472.sinc.pull 2 0x1b6db).append 2 (Grid.aux9728.sinc.pull 2 0x196cb))
private theorem q108xRead15Ok : q108xRead15.Valid 4 Sample.sinc :=
  ((Grid.certified9472.sinc.short 2 0x1b6db (by decide +kernel)).append (Grid.certified9728.sinc.short 2 0x196cb (by decide +kernel)))
private def q108xRead16 : Source := ((Grid.aux20224.sinc.pull 2 0xae57).append 2 (Grid.aux20736.sinc.pull 2 0x12e97))
private theorem q108xRead16Ok : q108xRead16.Valid 4 Sample.sinc :=
  ((Grid.certified20224.sinc.short 2 0xae57 (by decide +kernel)).append (Grid.certified20736.sinc.short 2 0x12e97 (by decide +kernel)))
private def q108xRead17 : Source := ((Grid.aux9472.th.pull 2 0x1b6db).append 2 (Grid.aux9728.th.pull 2 0x196cb))
private theorem q108xRead17Ok : q108xRead17.Valid 4 Sample.th :=
  ((Grid.certified9472.th.short 2 0x1b6db (by decide +kernel)).append (Grid.certified9728.th.short 2 0x196cb (by decide +kernel)))
private def q108xRead18 : Source := ((Grid.aux20224.th.pull 2 0xae57).append 2 (Grid.aux20736.th.pull 2 0x12e97))
private theorem q108xRead18Ok : q108xRead18.Valid 4 Sample.th :=
  ((Grid.certified20224.th.short 2 0xae57 (by decide +kernel)).append (Grid.certified20736.th.short 2 0x12e97 (by decide +kernel)))
def q108xInput : Cubes := ⟨⟨⟨0x040017a000000000000000000000000004001740000000000000000000000000040016e00000000000000000000000000400168000000000,true⟩,⟨0x04001800000000000000000000000000040017a000000000000000000000000004001740000000000000000000000000040016e000000000,true⟩⟩,⟨⟨0x0400009999999999000000000000000004000099999999990000000000000000040000999999999900000000000000000400009999999999,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x0400040a8800000400000000000000000400040a880000040000000000000000040003f1880000030000000000000000040003f188000003,true⟩,⟨0x0400071510000008000000000000000004000715100000080000000000000000040006e3100000070000000000000000040006e310000007,true⟩⟩,⟨⟨0x0400008000000005000000000000000004000080000000050000000000000000040000800000000c0000000000000000040000800000000c,true⟩,⟨0x0400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q108xContract : ContractData := ⟨⟨q108xRead1,q108xRead2⟩,⟨⟨0x0400007540000000000000000000000004000075400000000000000000000000040000754000000000000000000000000400007540000000,true⟩,⟨q108xRead3,q108xRead4⟩⟩,⟨⟨0x0400002a0000000000000000000000000400002a0000000000000000000000000400002a0000000000000000000000000400002a00000000,true⟩,⟨q108xRead5,q108xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d,0x040001aaaaaaaaad0000000000000000040001aaaaaaaaad0000000000000000040001aaaaaaaaad0000000000000000040001aaaaaaaaad⟩,⟨q108xRead7,q108xRead8⟩,⟨⟨q108xRead9,⟨q108xRead10,q108xRead11⟩⟩,⟨q108xRead12,⟨q108xRead13,q108xRead14⟩⟩⟩,⟨q108xRead15,q108xRead16⟩,⟨q108xRead17,q108xRead18⟩,⟨⟨0x0400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,0x0400010000000002000000000000000004000100000000020000000000000000040001000000000200000000000000000400010000000002⟩,⟨0x040000d9cddb47ca0000000000000000040000d9cddb38d10000000000000000040000d9cddb2c2d0000000000000000040000d9cddb10a6,0x040001055d6daefa0000000000000000040001055d6dae200000000000000000040001055d6dad1e0000000000000000040001055d6dab6a⟩,⟨0x040000242585f3cd0000000000000000040000242585f3cd0000000000000000040000252bf3675b0000000000000000040000252bf3675b,0x0400003f59371ce600000000000000000400003f59371ce6000000000000000004000040ead1615f000000000000000004000040ead1615f⟩,⟨0x040000a1e89b12430000000000000000040000a1e89b12430000000000000000040000a1e89b12430000000000000000040000a1e89b1243,true⟩,⟨0x040001905fe66ac00000000000000000040001905fe66ac000000000000000000400018d86fc562600000000000000000400018d86fc5626,true⟩⟩⟩
theorem q108xContractValid : q108xContract.Valid 4 := ⟨⟨q108xRead1Ok,q108xRead2Ok⟩,⟨q108xRead3Ok,q108xRead4Ok⟩,⟨q108xRead5Ok,q108xRead6Ok⟩,⟨q108xRead7Ok,q108xRead8Ok⟩,⟨⟨q108xRead9Ok,⟨q108xRead10Ok,q108xRead11Ok⟩⟩,⟨q108xRead12Ok,⟨q108xRead13Ok,q108xRead14Ok⟩⟩⟩,⟨q108xRead15Ok,q108xRead16Ok⟩,⟨q108xRead17Ok,q108xRead18Ok⟩⟩
def q108xLeft : Cubes := ⟨⟨⟨0x040017a000000000000000000000000004001740000000000000000000000000040016e00000000000000000000000000400168000000000,true⟩,⟨0x04001800000000000000000000000000040017a000000000000000000000000004001740000000000000000000000000040016e000000000,true⟩⟩,⟨⟨0x0400009999999999000000000000000004000099999999990000000000000000040000999999999900000000000000000400009999999999,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x0400040a8800000400000000000000000400040a880000040000000000000000040003f1880000030000000000000000040003f188000003,true⟩,⟨0x0400071510000008000000000000000004000715100000080000000000000000040006e3100000070000000000000000040006e310000007,true⟩⟩,⟨⟨0x04000082aeb6c6c2000000000000000004000082aeb6bec0000000000000000004000082aeb6b839000000000000000004000082aeb6a999,true⟩,⟨0x040000c1575b63610000000000000000040000c1575b5f600000000000000000040000c1575b5c1c0000000000000000040000c1575b54cc,true⟩⟩⟩
def q108xRight : Cubes := ⟨⟨⟨0x040017a000000000000000000000000004001740000000000000000000000000040016e00000000000000000000000000400168000000000,true⟩,⟨0x04001800000000000000000000000000040017a000000000000000000000000004001740000000000000000000000000040016e000000000,true⟩⟩,⟨⟨0x0400009999999999000000000000000004000099999999990000000000000000040000999999999900000000000000000400009999999999,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x0400040a8800000400000000000000000400040a880000040000000000000000040003f1880000030000000000000000040003f188000003,true⟩,⟨0x0400071510000008000000000000000004000715100000080000000000000000040006e3100000070000000000000000040006e310000007,true⟩⟩,⟨⟨0x040000c1575b63610000000000000000040000c1575b5f600000000000000000040000c1575b5c1c0000000000000000040000c1575b54cc,true⟩,⟨0x0400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩⟩⟩
theorem q108xCheck : Quick.ContractData.branchTo q108xContract 4 .long q108xInput .b ⟨0x0400006ded3d061900000000000000000400006ded3d061900000000000000000400006d6a064c5200000000000000000400006d6a064c52,true⟩ ⟨0x0400003333333334000000000000000004000033333333340000000000000000040000333333333400000000000000000400003333333334,true⟩ q108xLeft q108xRight = true := by decide +kernel
theorem q108xDone (hl : Solved p13 .long 77 4 q108xLeft) (hr : Solved p13 .long 77 4 q108xRight) : Solved p13 .long 78 4 q108xInput := Quick.branchTo q108xContractValid q108xCheck hl hr
end FreeOrder.FullInfo.Packed.GenLong13
