import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page07
import FreeOrder.FullInfo.AuxGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page13
import FreeOrder.FullInfo.PriceGrid.Page14
import FreeOrder.FullInfo.PriceGrid.Page15
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q183xRead1 : Source := (((Grid.page26112.discount.slice 0 1).append 1 (Grid.page27648.discount.slice 0 1)).append 2 (Grid.page29184.discount.slice 0 1))
private theorem q183xRead1Ok : q183xRead1.Valid 3 Sample.v :=
  (((Grid.verified26112.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified27648.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified29184.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q183xRead2 : Source := (((Grid.page27648.discount.slice 0 1).append 1 (Grid.page29184.discount.slice 0 1)).append 2 (Grid.page30720.discount.slice 0 1))
private theorem q183xRead2Ok : q183xRead2.Valid 3 Sample.v :=
  (((Grid.verified27648.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified29184.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified30720.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q183xRead3 : Source := (Grid.page1024.discount.pull 3 0x4ee773b)
private theorem q183xRead3Ok : q183xRead3.Valid 3 Sample.v :=
  (Grid.verified1024.1.pullFull 3 0x4ee773b)
private def q183xRead4 : Source := (Grid.page1024.discount.pull 3 0x4f2793c)
private theorem q183xRead4Ok : q183xRead4.Valid 3 Sample.v :=
  (Grid.verified1024.1.pullFull 3 0x4f2793c)
private def q183xRead5 : Source := (Grid.page512.discount.pull 3 0x28140a0)
private theorem q183xRead5Ok : q183xRead5.Valid 3 Sample.v :=
  (Grid.verified512.1.pullFull 3 0x28140a0)
private def q183xRead6 : Source := (Grid.page512.discount.pull 3 0x28542a1)
private theorem q183xRead6Ok : q183xRead6.Valid 3 Sample.v :=
  (Grid.verified512.1.pullFull 3 0x28542a1)
private def q183xRead7 : Source := (((Grid.page18432.discount.slice 41 1).append 1 (Grid.page18944.discount.slice 489 1)).append 2 (Grid.page20480.discount.slice 489 1))
private theorem q183xRead7Ok : q183xRead7.Valid 3 Sample.v :=
  (((Grid.verified18432.1.slice (i:=41) (m:=1) (by decide +kernel)).append (Grid.verified18944.1.slice (i:=489) (m:=1) (by decide +kernel))).append (Grid.verified20480.1.slice (i:=489) (m:=1) (by decide +kernel)))
private def q183xRead8 : Source := (((Grid.page25600.discount.slice 81 1).append 1 (Grid.page27136.discount.slice 81 1)).append 2 (Grid.page28672.discount.slice 81 1))
private theorem q183xRead8Ok : q183xRead8.Valid 3 Sample.v :=
  (((Grid.verified25600.1.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.verified27136.1.slice (i:=81) (m:=1) (by decide +kernel))).append (Grid.verified28672.1.slice (i:=81) (m:=1) (by decide +kernel)))
private def q183xRead9 : Source := (Grid.aux1792.phi.pull 3 0x2b95cae)
private theorem q183xRead9Ok : q183xRead9.Valid 3 Sample.phi :=
  (Grid.certified1792.phi.short 3 0x2b95cae (by decide +kernel))
private def q183xRead10 : Source := (Grid.aux1792.dphi.pull 3 0x2b95cae)
private theorem q183xRead10Ok : q183xRead10.Valid 3 Sample.dphi :=
  (Grid.certified1792.dphi.short 3 0x2b95cae (by decide +kernel))
private def q183xRead11 : Source := (Grid.aux1792.dphi.pull 3 0x2bd5eaf)
private theorem q183xRead11Ok : q183xRead11.Valid 3 Sample.dphi :=
  (Grid.certified1792.dphi.short 3 0x2bd5eaf (by decide +kernel))
private def q183xRead12 : Source := ((Grid.aux7424.phi.slice 214 1).append 1 (Grid.aux8192.phi.pull 2 0x2c16))
private theorem q183xRead12Ok : q183xRead12.Valid 3 Sample.phi :=
  ((Grid.certified7424.phi.slice (i:=214) (m:=1) (by decide +kernel)).append (Grid.certified8192.phi.short 2 0x2c16 (by decide +kernel)))
private def q183xRead13 : Source := ((Grid.aux7424.dphi.slice 214 1).append 1 (Grid.aux8192.dphi.pull 2 0x2c16))
private theorem q183xRead13Ok : q183xRead13.Valid 3 Sample.dphi :=
  ((Grid.certified7424.dphi.slice (i:=214) (m:=1) (by decide +kernel)).append (Grid.certified8192.dphi.short 2 0x2c16 (by decide +kernel)))
private def q183xRead14 : Source := ((Grid.aux7424.dphi.slice 215 1).append 1 (Grid.aux8192.dphi.pull 2 0x2e17))
private theorem q183xRead14Ok : q183xRead14.Valid 3 Sample.dphi :=
  ((Grid.certified7424.dphi.slice (i:=215) (m:=1) (by decide +kernel)).append (Grid.certified8192.dphi.short 2 0x2e17 (by decide +kernel)))
private def q183xRead15 : Source := (Grid.aux1792.sinc.pull 3 0x2b95cae)
private theorem q183xRead15Ok : q183xRead15.Valid 3 Sample.sinc :=
  (Grid.certified1792.sinc.short 3 0x2b95cae (by decide +kernel))
private def q183xRead16 : Source := ((Grid.aux7424.sinc.slice 215 1).append 1 (Grid.aux8192.sinc.pull 2 0x2e17))
private theorem q183xRead16Ok : q183xRead16.Valid 3 Sample.sinc :=
  ((Grid.certified7424.sinc.slice (i:=215) (m:=1) (by decide +kernel)).append (Grid.certified8192.sinc.short 2 0x2e17 (by decide +kernel)))
private def q183xRead17 : Source := (Grid.aux1792.th.pull 3 0x2b95cae)
private theorem q183xRead17Ok : q183xRead17.Valid 3 Sample.th :=
  (Grid.certified1792.th.short 3 0x2b95cae (by decide +kernel))
private def q183xRead18 : Source := ((Grid.aux7424.th.slice 215 1).append 1 (Grid.aux8192.th.pull 2 0x2e17))
private theorem q183xRead18Ok : q183xRead18.Valid 3 Sample.th :=
  ((Grid.certified7424.th.slice (i:=215) (m:=1) (by decide +kernel)).append (Grid.certified8192.th.short 2 0x2e17 (by decide +kernel)))
private def q183xRead19 : Source := (((Grid.page26624.discount.slice 256 1).append 1 (Grid.page28160.discount.slice 256 1)).append 2 (Grid.page29696.discount.slice 256 1))
private theorem q183xRead19Ok : q183xRead19.Valid 3 Sample.v :=
  (((Grid.verified26624.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified28160.1.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified29696.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q183xRead20 : Source := (((Grid.page26112.price.slice 0 1).append 1 (Grid.page27648.price.slice 0 1)).append 2 (Grid.page29184.price.slice 0 1))
private theorem q183xRead20Ok : q183xRead20.Valid 3 Sample.U :=
  (((Grid.verified26112.2.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified27648.2.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified29184.2.slice (i:=0) (m:=1) (by decide +kernel)))
private def q183xRead21 : Source := (((Grid.page27648.price.slice 1 1).append 1 (Grid.page29184.price.slice 1 1)).append 2 (Grid.page30720.price.slice 1 1))
private theorem q183xRead21Ok : q183xRead21.Valid 3 Sample.U :=
  (((Grid.verified27648.2.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified29184.2.slice (i:=1) (m:=1) (by decide +kernel))).append (Grid.verified30720.2.slice (i:=1) (m:=1) (by decide +kernel)))
private def q183xRead22 : Source := (((Grid.page26624.price.slice 256 1).append 1 (Grid.page28160.price.slice 256 1)).append 2 (Grid.page29696.price.slice 256 1))
private theorem q183xRead22Ok : q183xRead22.Valid 3 Sample.U :=
  (((Grid.verified26624.2.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified28160.2.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified29696.2.slice (i:=256) (m:=1) (by decide +kernel)))
private def q183xRead23 : Source := (((Grid.page26624.price.slice 257 1).append 1 (Grid.page28160.price.slice 257 1)).append 2 (Grid.page29696.price.slice 257 1))
private theorem q183xRead23Ok : q183xRead23.Valid 3 Sample.U :=
  (((Grid.verified26624.2.slice (i:=257) (m:=1) (by decide +kernel)).append (Grid.verified28160.2.slice (i:=257) (m:=1) (by decide +kernel))).append (Grid.verified29696.2.slice (i:=257) (m:=1) (by decide +kernel)))
private def q183xRead24 : Source := (Grid.page3584.discount.pull 3 0x41de4d5)
private theorem q183xRead24Ok : q183xRead24.Valid 3 Sample.v :=
  (Grid.verified3584.1.pullFull 3 0x41de4d5)
private def q183xRead25 : Source := (Grid.page512.discount.pull 3 0x38dc2de)
private theorem q183xRead25Ok : q183xRead25.Valid 3 Sample.v :=
  (Grid.verified512.1.pullFull 3 0x38dc2de)
private def q183xRead26 : Source := (Grid.page1536.discount.pull 3 0x6bb5dae)
private theorem q183xRead26Ok : q183xRead26.Valid 3 Sample.v :=
  (Grid.verified1536.1.pullFull 3 0x6bb5dae)
private def q183xRead27 : Source := ((Grid.page7168.discount.slice 470 1).append 1 (Grid.page8192.discount.pull 2 0x2c16))
private theorem q183xRead27Ok : q183xRead27.Valid 3 Sample.v :=
  ((Grid.verified7168.1.slice (i:=470) (m:=1) (by decide +kernel)).append (Grid.verified8192.1.pullFull 2 0x2c16))
private def q183xRead28 : Source := (Grid.page3584.discount.pull 3 0x602d752)
private theorem q183xRead28Ok : q183xRead28.Valid 3 Sample.v :=
  (Grid.verified3584.1.pullFull 3 0x602d752)
private def q183xRead29 : Source := ((Grid.page11264.discount.slice 308 1).append 1 (Grid.page11776.discount.pull 2 0x34f91))
private theorem q183xRead29Ok : q183xRead29.Valid 3 Sample.v :=
  ((Grid.verified11264.1.slice (i:=308) (m:=1) (by decide +kernel)).append (Grid.verified11776.1.pullFull 2 0x34f91))
def q183xInput : Cubes := ⟨⟨⟨0x04000720000000000000000000000000040006c00000000000000000000000000400066000000000,true⟩,⟨0x0400078000000000000000000000000004000720000000000000000000000000040006c000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x040002c9100000020000000000000000040002c91000000200000000000000000400029710000002,true⟩⟩,⟨⟨0x040000625424f41f0000000000000000040000625424f41f000000000000000004000061a0794962,true⟩,⟨0x040000800523464b0000000000000000040000800523464b0000000000000000040000800ae06fb3,true⟩⟩⟩
def q183xLeaf : LeafData := ⟨⟨⟨q183xRead1,q183xRead2⟩,⟨⟨0x04000053b0000000000000000000000004000053b0000000000000000000000004000053b0000000,true⟩,⟨q183xRead3,q183xRead4⟩⟩,⟨⟨0x0400002a0000000000000000000000000400002a0000000000000000000000000400002a00000000,true⟩,⟨q183xRead5,q183xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d,0x04000215555555580000000000000000040002155555555800000000000000000400021555555558⟩,⟨q183xRead7,q183xRead8⟩,⟨⟨q183xRead9,⟨q183xRead10,q183xRead11⟩⟩,⟨q183xRead12,⟨q183xRead13,q183xRead14⟩⟩⟩,⟨q183xRead15,q183xRead16⟩,⟨q183xRead17,q183xRead18⟩,⟨⟨0x04000100000d675a000000000000000004000100001c602f000000000000000004000100003c124e,0x040001000257c4e700000000000000000400010004f5c30f00000000000000000400010007ed2a68⟩,⟨0x040000cd5b0b33710000000000000000040000ccccd374120000000000000000040000cc552d65f2,0x040001359933cdf00000000000000000040001357859528c00000000000000000400013548cede32⟩,⟨0x0400005be865100a00000000000000000400005be865100a000000000000000004000062d69dc3d1,0x04000100000000000000000000000000040001000000000000000000000000000400010000000000⟩,⟨0x040000b89b86c1e60000000000000000040000b89c7851ed0000000000000000040000b89d8a1d0d,true⟩,⟨0x0400012b43ae8ac900000000000000000400012b43ae8ac900000000000000000400012094dc45d2,true⟩⟩⟩,⟨⟨q183xRead19,none⟩,⟨⟨q183xRead20,q183xRead21⟩,⟨q183xRead22,q183xRead23⟩,q183xRead24,q183xRead25,⟨0x04000100244459c100000000000000000400010034c80d770000000000000000040001004cd320a0,0x0400010034c80df30000000000000000040001004cd321480000000000000000040001006fd6c69c⟩,⟨0x040002df92ed91eb0000000000000000040002da40c6ebf30000000000000000040002d30e133b2f,0x040002df930945d90000000000000000040002da40e239a60000000000000000040002d30e2dffc5⟩,⟨0x040002e37a46e2700000000000000000040002df92edb1e90000000000000000040002da40c7151c,0x040002e37a62e1d70000000000000000040002df930965d70000000000000000040002da40e262cf⟩⟩,⟨⟨0x0400005be865100a00000000000000000400005be865100a000000000000000004000062d69dc3d1,0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,0x0400008741a9d8bc00000000000000000400008741a9d8bc00000000000000000400008e9d699ee4,0x0400008741a9d8bd00000000000000000400008741a9d8bd00000000000000000400008e9d699ee5⟩,⟨0x040000552d711e380000000000000000040000552d711e380000000000000000040000595bc9465d,0x040000acf914c1bc0000000000000000040000acf914c1bc0000000000000000040000acf914c1bc,0x04000077df1b06d5000000000000000004000077df1b06d500000000000000000400007b40cd19d5,0x04000077df1b06d6000000000000000004000077df1b06d600000000000000000400007b40cd19d6⟩,⟨0x040000fec5162b740000000000000000040000fe36cda4670000000000000000040000fd68e3350f,0x040000ff273cdab10000000000000000040000fec5162e4a0000000000000000040000fe36cda844,0x040000fefab685d50000000000000000040000fe84849caf0000000000000000040000fdd94ecd9a,0x040000fefab685d60000000000000000040000fe84849cb00000000000000000040000fdd94ecd9b⟩,⟨0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000⟩,⟨0x040000ff6d6de9510000000000000000040000ff2af52e6e0000000000000000040000fee01754fe,0x040000ffdbc5e9ee0000000000000000040000ffcb4dad560000000000000000040000ffb35adfd7,0x040000ffad59f77b0000000000000000040000ff87d0e5b90000000000000000040000ff5a4570d5,0x040000ffad59f77c0000000000000000040000ff87d0e5ba0000000000000000040000ff5a4570d6⟩⟩,⟨0x040002df92ed91eb0000000000000000040002da40c6ebf30000000000000000040002d30e133b2f,0x040002e37a62e1d70000000000000000040002df930965d70000000000000000040002da40e262cf,0x040002e1adb0b6420000000000000000040002dd1df9a0e80000000000000000040002d6ebff3493,0x040002e1adb0b6430000000000000000040002dd1df9a0e90000000000000000040002d6ebff3494⟩,⟨0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000⟩,⟨⟨0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000⟩,⟨0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000⟩,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,0x04000000000000000000000000000000040000000000000000000000000000000400000000000000⟩⟩,none⟩
theorem q183xLeafValid : q183xLeaf.Valid 3 := ⟨⟨⟨q183xRead1Ok,q183xRead2Ok⟩,⟨q183xRead3Ok,q183xRead4Ok⟩,⟨q183xRead5Ok,q183xRead6Ok⟩,⟨q183xRead7Ok,q183xRead8Ok⟩,⟨⟨q183xRead9Ok,⟨q183xRead10Ok,q183xRead11Ok⟩⟩,⟨q183xRead12Ok,⟨q183xRead13Ok,q183xRead14Ok⟩⟩⟩,⟨q183xRead15Ok,q183xRead16Ok⟩,⟨q183xRead17Ok,q183xRead18Ok⟩⟩,⟨⟨q183xRead19Ok,(by intro t ht; cases ht)⟩,⟨⟨q183xRead20Ok,q183xRead21Ok⟩,⟨q183xRead22Ok,q183xRead23Ok⟩,q183xRead24Ok,q183xRead25Ok⟩⟩,(by intro t ht; cases ht)⟩
def q183xPay : BasicRead := ⟨⟨q183xRead26,q183xRead27⟩,⟨q183xRead28,q183xRead29⟩,(.left ⟨0x040000247ff6e37c000000000000000004000026934bbe94000000000000000004000028e820d593,0x040000324e380cb60000000000000000040000366e3b127900000000000000000400003964651ee3⟩ ⟨⟨0x0400010ba630616100000000000000000400010b595fb2b000000000000000000400010b183a4317,0x0400013031bf9e5e0000000000000000040001302b25d1c100000000000000000400013029a56ff0⟩,⟨0x040000c9503a07240000000000000000040000c5dd511fb90000000000000000040000c374157c17,0x040000e7a66103bb0000000000000000040000e68be1b67d0000000000000000040000e54bc260ac⟩⟩ ⟨⟨0x0400011894f06cb30000000000000000040001187583641100000000000000000400011883b4856e,0x04000167b07569c000000000000000000400016ba3aaed7200000000000000000400016e3e5f7234⟩,⟨0x040000b46b4acd950000000000000000040000aead5b156f0000000000000000040000aab7fa4d0f,0x040000e4608f366e0000000000000000040000e316c1a5e60000000000000000040000e199097597⟩⟩ ⟨⟨0x0400014d0e77940200000000000000000400014aebed8aab0000000000000000040001496a249564,0x040001ecf20cc5ce0000000000000000040001f4bf1970e00000000000000000040001f9503060d9⟩,⟨0x04000088ac3ae5080000000000000000040000816b53f12400000000000000000400007cbe84278a,0x040000d69b6e09f00000000000000000040000d558147b2e0000000000000000040000d3bcede7d2⟩⟩),⟨0x04000127d0aa930b000000000000000004000127d0aa930b00000000000000000400012eedd0858d,0x04000127d0aa930c000000000000000004000127d0aa930c00000000000000000400012eedd0858e⟩,⟨0x0404daa5e62a8d3100000000000000000403560f05ca7ab4000000000000000004024afc41c4b001,0x0404daa5e62a8d3200000000000000000403560f05ca7ab5000000000000000004024afc41c4b002⟩⟩
theorem q183xPayValid : q183xPay.Valid 3 := ⟨⟨q183xRead26Ok,q183xRead27Ok⟩,⟨q183xRead28Ok,q183xRead29Ok⟩⟩
theorem q183xCheck : Tiny.basic q183xLeaf 3 p13 .long q183xInput q183xPay = true := by decide +kernel
theorem q183xDone  : Solved p13 .long 80 3 q183xInput := Tiny.basic_sound q183xLeafValid q183xPayValid q183xCheck
end FreeOrder.FullInfo.Packed.GenLong13
