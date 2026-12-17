import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MidEightPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenEightSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q83xRead1 : Source := (((Grid.page0.discount.pull 3 0x6024060).append 3 (Grid.page512.discount.slice 64 1)).append 4 (Grid.page1024.discount.slice 128 1))
private theorem q83xRead1Ok : q83xRead1.Valid 5 Sample.v :=
  (((Grid.verified0.1.pullFull 3 0x6024060).append (Grid.verified512.1.slice (i:=64) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q83xRead2 : Source := (((Grid.page0.discount.pull 3 0x78300c0).append 3 (Grid.page512.discount.slice 256 1)).append 4 (Grid.page1024.discount.slice 320 1))
private theorem q83xRead2Ok : q83xRead2.Valid 5 Sample.v :=
  (((Grid.verified0.1.pullFull 3 0x78300c0).append (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.slice (i:=320) (m:=1) (by decide +kernel)))
private def q83xRead3 : Source := (Grid.page0.discount.pull 5 0x0)
private theorem q83xRead3Ok : q83xRead3.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x0)
private def q83xRead4 : Source := (Grid.page0.discount.pull 5 0x1008040201)
private theorem q83xRead4Ok : q83xRead4.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x1008040201)
private def q83xRead5 : Source := ((Grid.page0.discount.pull 4 0x992246800).append 4 (Grid.page512.discount.slice 290 1))
private theorem q83xRead5Ok : q83xRead5.Valid 5 Sample.v :=
  ((Grid.verified0.1.pullFull 4 0x992246800).append (Grid.verified512.1.slice (i:=290) (m:=1) (by decide +kernel)))
private def q83xRead6 : Source := ((Grid.page0.discount.pull 4 0x99a286a01).append 4 (Grid.page512.discount.slice 291 1))
private theorem q83xRead6Ok : q83xRead6.Valid 5 Sample.v :=
  ((Grid.verified0.1.pullFull 4 0x99a286a01).append (Grid.verified512.1.slice (i:=291) (m:=1) (by decide +kernel)))
private def q83xRead7 : Source := ((Grid.page0.discount.pull 4 0xe2c154a0e).append 4 (Grid.page512.discount.slice 504 1))
private theorem q83xRead7Ok : q83xRead7.Valid 5 Sample.v :=
  ((Grid.verified0.1.pullFull 4 0xe2c154a0e).append (Grid.verified512.1.slice (i:=504) (m:=1) (by decide +kernel)))
private def q83xRead8 : Source := (((Grid.page0.discount.pull 3 0x6225084).append 3 (Grid.page512.discount.slice 168 1)).append 4 (Grid.page1024.discount.slice 232 1))
private theorem q83xRead8Ok : q83xRead8.Valid 5 Sample.v :=
  (((Grid.verified0.1.pullFull 3 0x6225084).append (Grid.verified512.1.slice (i:=168) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.slice (i:=232) (m:=1) (by decide +kernel)))
private def q83xRead9 : Source := (Grid.aux0.phi.pull 5 0x572b95cae3b)
private theorem q83xRead9Ok : q83xRead9.Valid 5 Sample.phi :=
  (Grid.certified0.phi.short 5 0x572b95cae3b (by decide +kernel))
private def q83xRead10 : Source := (Grid.aux0.dphi.pull 5 0x572b95cae3b)
private theorem q83xRead10Ok : q83xRead10.Valid 5 Sample.dphi :=
  (Grid.certified0.dphi.short 5 0x572b95cae3b (by decide +kernel))
private def q83xRead11 : Source := (Grid.aux0.dphi.pull 5 0x582c160b03c)
private theorem q83xRead11Ok : q83xRead11.Valid 5 Sample.dphi :=
  (Grid.certified0.dphi.short 5 0x582c160b03c (by decide +kernel))
private def q83xRead12 : Source := (Grid.aux0.phi.pull 5 0x873d1e8f451)
private theorem q83xRead12Ok : q83xRead12.Valid 5 Sample.phi :=
  (Grid.certified0.phi.short 5 0x873d1e8f451 (by decide +kernel))
private def q83xRead13 : Source := (Grid.aux0.dphi.pull 5 0x873d1e8f451)
private theorem q83xRead13Ok : q83xRead13.Valid 5 Sample.dphi :=
  (Grid.certified0.dphi.short 5 0x873d1e8f451 (by decide +kernel))
private def q83xRead14 : Source := (Grid.aux0.dphi.pull 5 0x883d9ecf652)
private theorem q83xRead14Ok : q83xRead14.Valid 5 Sample.dphi :=
  (Grid.certified0.dphi.short 5 0x883d9ecf652 (by decide +kernel))
private def q83xRead15 : Source := (Grid.aux0.sinc.pull 5 0x572b95cae3b)
private theorem q83xRead15Ok : q83xRead15.Valid 5 Sample.sinc :=
  (Grid.certified0.sinc.short 5 0x572b95cae3b (by decide +kernel))
private def q83xRead16 : Source := (Grid.aux0.sinc.pull 5 0x883d9ecf652)
private theorem q83xRead16Ok : q83xRead16.Valid 5 Sample.sinc :=
  (Grid.certified0.sinc.short 5 0x883d9ecf652 (by decide +kernel))
private def q83xRead17 : Source := (Grid.aux0.th.pull 5 0x572b95cae3b)
private theorem q83xRead17Ok : q83xRead17.Valid 5 Sample.th :=
  (Grid.certified0.th.short 5 0x572b95cae3b (by decide +kernel))
private def q83xRead18 : Source := (Grid.aux0.th.pull 5 0x883d9ecf652)
private theorem q83xRead18Ok : q83xRead18.Valid 5 Sample.th :=
  (Grid.certified0.th.short 5 0x883d9ecf652 (by decide +kernel))
private def q83xRead19 : Source := (((Grid.page0.discount.pull 3 0x6c2a090).append 3 (Grid.page512.discount.slice 160 1)).append 4 (Grid.page1024.discount.slice 224 1))
private theorem q83xRead19Ok : q83xRead19.Valid 5 Sample.v :=
  (((Grid.verified0.1.pullFull 3 0x6c2a090).append (Grid.verified512.1.slice (i:=160) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.slice (i:=224) (m:=1) (by decide +kernel)))
private def q83xRead20 : Source := (Grid.aux0.phi.pull 5 0x6e3399cce46)
private theorem q83xRead20Ok : q83xRead20.Valid 5 Sample.phi :=
  (Grid.certified0.phi.short 5 0x6e3399cce46 (by decide +kernel))
private def q83xRead21 : Source := (Grid.aux0.dphi.pull 5 0x6e3399cce46)
private theorem q83xRead21Ok : q83xRead21.Valid 5 Sample.dphi :=
  (Grid.certified0.dphi.short 5 0x6e3399cce46 (by decide +kernel))
private def q83xRead22 : Source := (Grid.aux0.dphi.pull 5 0x6f341a0d047)
private theorem q83xRead22Ok : q83xRead22.Valid 5 Sample.dphi :=
  (Grid.certified0.dphi.short 5 0x6f341a0d047 (by decide +kernel))
private def q83xRead23 : Source := (((Grid.page0.price.pull 3 0x6024060).append 3 (Grid.page512.price.slice 64 1)).append 4 (Grid.page1024.price.slice 128 1))
private theorem q83xRead23Ok : q83xRead23.Valid 5 Sample.U :=
  (((Grid.verified0.2.pullFull 3 0x6024060).append (Grid.verified512.2.slice (i:=64) (m:=1) (by decide +kernel))).append (Grid.verified1024.2.slice (i:=128) (m:=1) (by decide +kernel)))
private def q83xRead24 : Source := (((Grid.page0.price.pull 3 0x78702c1).append 3 (Grid.page512.price.slice 257 1)).append 4 (Grid.page1024.price.slice 321 1))
private theorem q83xRead24Ok : q83xRead24.Valid 5 Sample.U :=
  (((Grid.verified0.2.pullFull 3 0x78702c1).append (Grid.verified512.2.slice (i:=257) (m:=1) (by decide +kernel))).append (Grid.verified1024.2.slice (i:=321) (m:=1) (by decide +kernel)))
private def q83xRead25 : Source := (((Grid.page0.price.pull 3 0x6c2a090).append 3 (Grid.page512.price.slice 160 1)).append 4 (Grid.page1024.price.slice 224 1))
private theorem q83xRead25Ok : q83xRead25.Valid 5 Sample.U :=
  (((Grid.verified0.2.pullFull 3 0x6c2a090).append (Grid.verified512.2.slice (i:=160) (m:=1) (by decide +kernel))).append (Grid.verified1024.2.slice (i:=224) (m:=1) (by decide +kernel)))
private def q83xRead26 : Source := (((Grid.page0.price.pull 3 0x6c6a291).append 3 (Grid.page512.price.slice 161 1)).append 4 (Grid.page1024.price.slice 225 1))
private theorem q83xRead26Ok : q83xRead26.Valid 5 Sample.U :=
  (((Grid.verified0.2.pullFull 3 0x6c6a291).append (Grid.verified512.2.slice (i:=161) (m:=1) (by decide +kernel))).append (Grid.verified1024.2.slice (i:=225) (m:=1) (by decide +kernel)))
private def q83xRead27 : Source := (Grid.page0.discount.pull 5 0x1c070240e02)
private theorem q83xRead27Ok : q83xRead27.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x1c070240e02)
private def q83xRead28 : Source := (Grid.page0.discount.pull 5 0x10040100801)
private theorem q83xRead28Ok : q83xRead28.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x10040100801)
private def q83xRead29 : Source := (Grid.aux0.psi.pull 5 0x6e3399cce46)
private theorem q83xRead29Ok : q83xRead29.Valid 5 Sample.psi :=
  (Grid.certified0.psi.short 5 0x6e3399cce46 (by decide +kernel))
private def q83xRead30 : Source := (Grid.aux0.psi.pull 5 0x6f341a0d047)
private theorem q83xRead30Ok : q83xRead30.Valid 5 Sample.psi :=
  (Grid.certified0.psi.short 5 0x6f341a0d047 (by decide +kernel))
private def q83xRead31 : Source := (Grid.aux0.psi.pull 5 0x572b95cae3b)
private theorem q83xRead31Ok : q83xRead31.Valid 5 Sample.psi :=
  (Grid.certified0.psi.short 5 0x572b95cae3b (by decide +kernel))
private def q83xRead32 : Source := (Grid.aux0.psi.pull 5 0x883d9ecf652)
private theorem q83xRead32Ok : q83xRead32.Valid 5 Sample.psi :=
  (Grid.certified0.psi.short 5 0x883d9ecf652 (by decide +kernel))
private def q83xRead33 : Source := (Grid.page0.discount.pull 5 0x572b95cae3b)
private theorem q83xRead33Ok : q83xRead33.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x572b95cae3b)
private def q83xRead34 : Source := (Grid.page0.discount.pull 5 0x873d1e8f451)
private theorem q83xRead34Ok : q83xRead34.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x873d1e8f451)
private def q83xRead35 : Source := (Grid.page0.discount.pull 5 0x662f168b43c)
private theorem q83xRead35Ok : q83xRead35.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x662f168b43c)
private def q83xRead36 : Source := (Grid.page0.discount.pull 5 0xa3442090053)
private theorem q83xRead36Ok : q83xRead36.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0xa3442090053)
def q83xInput : Cubes := ⟨⟨⟨packedWord(5,39,288230401921515520,0x42000000003c0000000048000000006000000000000000000),true⟩,⟨packedWord(5,39,288230427691319296,0x4800000000480000000048000000006000000000000000000),true⟩⟩,⟨⟨packedWord(5,0,288230469610200104,0x0),true⟩,⟨packedWord(5,0,288230492699944289,0x0),true⟩⟩,⟨⟨packedWord(5,37,288230565130272768,0x1400000000a000000005000000002800000000000000000),true⟩,⟨packedWord(5,38,288230582310141952,0x200000000060000000018000000006000000000000000000),true⟩⟩,⟨⟨packedWord(5,38,288230410511450112,0x380000000060000000008000000002000000000000000000),true⟩,⟨packedWord(5,39,288230444871188480,0x5000000000400000000040000000008000000000000000000),true⟩⟩⟩
def q83xLeaf : LeafData := ⟨⟨⟨q83xRead1,q83xRead2⟩,⟨⟨packedWord(5,0,288230376151711744,0x0),true⟩,⟨q83xRead3,q83xRead4⟩⟩,⟨⟨packedWord(5,38,288230376151711744,0x32200000004c800000008900000000d00000000000000000),true⟩,⟨q83xRead5,q83xRead6⟩⟩,⟨packedWord(5,0,288240748902917111,0x0),packedWord(5,0,288243311582626889,0x0)⟩,⟨q83xRead7,q83xRead8⟩,⟨⟨q83xRead9,⟨q83xRead10,q83xRead11⟩⟩,⟨q83xRead12,⟨q83xRead13,q83xRead14⟩⟩⟩,⟨q83xRead15,q83xRead16⟩,⟨q83xRead17,q83xRead18⟩,⟨⟨packedWord(5,44,288232773257853633,0x15ae29d47de38c2c30fd2f53a7d32191edd253afd35b),packedWord(5,48,288233186831968560,0x2796a7f100205c6451379880a4bcf27472c8a4b908a6178)⟩,⟨packedWord(5,40,288235571765536033,0x92e57f403640afb3e50024708f470d164c6d91750000000000),packedWord(5,40,288236948200561938,0xccf870cfe76498d285522fe350bd4f1e45b88ae50000000000)⟩,⟨packedWord(5,42,288233894588920627,0x16c16c16c145b05b05b0516c16c16c162222222222),packedWord(5,41,288234774198222848,0x1d1745d1746)⟩,⟨packedWord(5,0,288230376151711744,0x0),true⟩,⟨packedWord(5,37,288230712804109331,0x16ced85cb78cebeeb52c675f75a9633afbad4a000000000),true⟩⟩⟩,⟨⟨q83xRead19,(some ⟨⟨q83xRead20,⟨q83xRead21,q83xRead22⟩⟩,⟨q83xRead10,q83xRead14⟩,⟨⟨q83xRead9,⟨q83xRead10,q83xRead11⟩⟩,⟨q83xRead12,⟨q83xRead13,q83xRead14⟩⟩⟩⟩)⟩,⟨⟨q83xRead23,q83xRead24⟩,⟨q83xRead25,q83xRead26⟩,q83xRead27,q83xRead28,⟨packedWord(5,45,288234306811043610,0x1231396d2d695df6b51dbe4f32fa11486b24327c2deec),packedWord(5,46,288234861018155078,0xe2ceaa484d471873bb2eac2a98b2aaf9e2716f3d63d99)⟩,⟨packedWord(5,35,288231195937203019,0x4c0eee243280d08ec2233f7b190261b1db7800000000),packedWord(5,35,288231195937325265,0x4c0eefa58280d09b54233f7bc9c261b1e76800000000)⟩,⟨packedWord(5,35,288231196423104352,0x63a0bc26842a961de0306922e603803d6a2000000000),packedWord(5,35,288231196423226743,0x63a0be21742a9632da306923d8c3803d7bb000000000)⟩⟩,⟨⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,⟨packedWord(5,34,288231440409790655,0x3302d8470cc0b611c3302d847338216909),packedWord(5,33,288231452784884598,0x1a402249b),packedWord(5,34,288231446903612681,0x1738317345ce0c5cd17383173660940330),packedWord(5,34,288231446903612682,0x1738317345ce0c5cd17383173660940330)⟩,⟨packedWord(5,36,288230536406776734,0x8fd1c71473e472006924c2388b4184dfbd56000000000),packedWord(5,36,288230539642030121,0xa0a3924ad4c919df6c255d1986a18b4d7d54000000000),packedWord(5,36,288230538017715919,0x9825b6e004558351f8250f830db188150039000000000),packedWord(5,36,288230538017715920,0x9825b6e004558351f8250f830db188150039000000000)⟩,⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,⟨packedWord(5,36,288231247290874737,0x44f8b91412e6bc0ce30fb098354000000000d8ade7e92),packedWord(5,36,288231271791103163,0x86780ded2384c3a2580e649eeda000000000b65ee603b),packedWord(5,36,288231259502735582,0x65ba824a833c0c2f8e0f0e1ca6d000000000c7bbc2c82),packedWord(5,36,288231259502735583,0x65ba824a833c0c2f8e0f0e1ca6d000000000c7bbc2c82)⟩⟩,⟨packedWord(5,35,288231195937203019,0x4c0eee243280d08ec2233f7b190261b1db7800000000),packedWord(5,35,288231196423226743,0x63a0be21742a9632da306923d8c3803d7bb000000000),packedWord(5,35,288231196141025028,0x57992ad1a34b52e0e629e5cb6742f27be10000000000),packedWord(5,35,288231196141025029,0x57992ad1a34b52e0e629e5cb6742f27be10000000000)⟩,⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,⟨⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,⟨packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩,packedWord(5,0,288230376151711744,0x0),packedWord(5,0,288230376151711744,0x0)⟩⟩,(some ⟨⟨⟨q83xRead29,q83xRead30⟩,⟨q83xRead10,q83xRead14⟩,⟨⟨q83xRead9,⟨q83xRead10,q83xRead11⟩⟩,⟨q83xRead12,⟨q83xRead13,q83xRead14⟩⟩⟩,⟨q83xRead31,q83xRead32⟩,⟨packedWord(5,33,288231457553206465,0x35b3e6611ad9f3308d6cf9985ae57437c),packedWord(5,32,288231464022419819,0xd84cae86)⟩⟩,⟨packedWord(5,35,288231195680515829,0x42d6619c51df65c10a19f14f0cc18f8594b000000000),packedWord(5,35,288231196287502708,0x5f5c8392a3e0c8b12e29a2c59bc2e1d78b3800000000),packedWord(5,35,288231195983896918,0x5106356492df3ba71021c7459242387bdaf000000000),packedWord(5,35,288231195983896919,0x5106356492df3ba71021c7459242387bdaf000000000)⟩⟩)⟩
theorem q83xLeafValid : q83xLeaf.Valid 5 := ⟨⟨⟨q83xRead1Ok,q83xRead2Ok⟩,⟨q83xRead3Ok,q83xRead4Ok⟩,⟨q83xRead5Ok,q83xRead6Ok⟩,⟨q83xRead7Ok,q83xRead8Ok⟩,⟨⟨q83xRead9Ok,⟨q83xRead10Ok,q83xRead11Ok⟩⟩,⟨q83xRead12Ok,⟨q83xRead13Ok,q83xRead14Ok⟩⟩⟩,⟨q83xRead15Ok,q83xRead16Ok⟩,⟨q83xRead17Ok,q83xRead18Ok⟩⟩,⟨⟨q83xRead19Ok,(by intro t ht; cases ht; exact ⟨⟨q83xRead20Ok,⟨q83xRead21Ok,q83xRead22Ok⟩⟩,⟨q83xRead10Ok,q83xRead14Ok⟩,⟨⟨q83xRead9Ok,⟨q83xRead10Ok,q83xRead11Ok⟩⟩,⟨q83xRead12Ok,⟨q83xRead13Ok,q83xRead14Ok⟩⟩⟩⟩)⟩,⟨⟨q83xRead23Ok,q83xRead24Ok⟩,⟨q83xRead25Ok,q83xRead26Ok⟩,q83xRead27Ok,q83xRead28Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q83xRead29Ok,q83xRead30Ok⟩,⟨q83xRead10Ok,q83xRead14Ok⟩,⟨⟨q83xRead9Ok,⟨q83xRead10Ok,q83xRead11Ok⟩⟩,⟨q83xRead12Ok,⟨q83xRead13Ok,q83xRead14Ok⟩⟩⟩,⟨q83xRead31Ok,q83xRead32Ok⟩⟩)⟩
def q83xPay : BasicRead := ⟨⟨q83xRead33,q83xRead34⟩,⟨q83xRead35,q83xRead36⟩,(.right ⟨packedWord(5,35,288231441861289390,0x739ef7eec000000000e27aa89917d082cd3a34dd4bb0),packedWord(5,36,288231502041952127,0xf4285b312895244fc710409843008c7f3a5c000000000)⟩ ⟨⟨packedWord(5,35,288231195937203019,0x4c0eee243280d08ec2233f7b190261b1db7800000000),packedWord(5,35,288231196423226743,0x63a0be21742a9632da306923d8c3803d7bb000000000)⟩,⟨packedWord(5,36,288231333165333639,0x30590a8e539d8a333534f9da5c7bddd6d79f),packedWord(5,35,288231367823889269,0x1d1c1b4c43522bb12612f3fa46c000000006b97b1789)⟩⟩),⟨packedWord(5,45,288264121732398277,0x1ad50fa97600d6a87d4bb006b543ea5d8141feb2707b4),packedWord(5,45,288264121732398278,0x1ad50fa97600d6a87d4bb006b543ea5d8141feb2707b4)⟩,⟨packedWord(5,39,288231501737505967,0x4d12f3bfed412aaa00224c5c4b2f54649dc8d4b8000000000),packedWord(5,39,288231501737505968,0x4d12f3bfed412aaa00224c5c4b2f54649dc8d4b8000000000)⟩⟩
theorem q83xPayValid : q83xPay.Valid 5 := ⟨⟨q83xRead33Ok,q83xRead34Ok⟩,⟨q83xRead35Ok,q83xRead36Ok⟩⟩
theorem q83xCheck : Mixed.Tiny.basic q83xLeaf 5 pMidEight .small q83xInput q83xPay = true := by decide +kernel
theorem q83xDone  : Solved pMidEight .small 1 5 q83xInput := Mixed.Tiny.basic_sound q83xLeafValid q83xPayValid q83xCheck
end FreeOrder.FullInfo.Packed.GenEightSmall
