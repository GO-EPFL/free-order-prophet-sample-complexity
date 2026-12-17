import FreeOrder.FullInfo.ZeroPostChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenZeroLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q97xRead1 : Source := ((Grid.page15360.discount.append 512 Grid.page16384.discount).append 1024 (Grid.page15872.discount.append 512 Grid.page6144.discount))
private theorem q97xRead1Ok : q97xRead1.Valid 2048 Sample.v := ((Grid.verified15360.1.append Grid.verified16384.1).append (Grid.verified15872.1.append Grid.verified6144.1))
private def q97xRead2 : Source := (q97xRead1.block 8 0x6000600050000000280000000000180)
private theorem q97xRead2Ok : q97xRead2.Valid 8 Sample.v := (q97xRead1Ok.block (m:=8) (code:=0x6000600050000000280000000000180) (by decide +kernel))
private def q97xRead3 : Source := ((Grid.page15872.discount.append 512 Grid.page15360.discount).append 1024 (Grid.page16896.discount.append 512 Grid.page6656.discount))
private theorem q97xRead3Ok : q97xRead3.Valid 2048 Sample.v := ((Grid.verified15872.1.append Grid.verified15360.1).append (Grid.verified16896.1.append Grid.verified6656.1))
private def q97xRead4 : Source := (q97xRead3.block 8 0x7000700040003800400010003800100)
private theorem q97xRead4Ok : q97xRead4.Valid 8 Sample.v := (q97xRead3Ok.block (m:=8) (code:=0x7000700040003800400010003800100) (by decide +kernel))
private def q97xRead5 : Source := (Grid.page0.discount.pull 8 0xa07018080403)
private theorem q97xRead5Ok : q97xRead5.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0xa07018080403)
private def q97xRead6 : Source := (Grid.page0.discount.pull 8 0x8040c080200c0604)
private theorem q97xRead6Ok : q97xRead6.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x8040c080200c0604)
private def q97xRead7 : Source := (((Grid.page11264.discount.pull 4 0xd647a3d55).append 4 (Grid.page10240.discount.slice 56 1)).append 5 ((Grid.page10752.discount.slice 370 1).append 1 (Grid.page5632.discount.pull 2 0x2c361)))
private theorem q97xRead7Ok : q97xRead7.Valid 8 Sample.v :=
  (((Grid.verified11264.1.pullFull 4 0xd647a3d55).append (Grid.verified10240.1.slice (i:=56) (m:=1) (by decide +kernel))).append ((Grid.verified10752.1.slice (i:=370) (m:=1) (by decide +kernel)).append (Grid.verified5632.1.pullFull 2 0x2c361)))
private def q97xRead8 : Source := (((Grid.page11264.discount.pull 4 0xd6c7e3f56).append 4 (Grid.page10240.discount.slice 57 1)).append 5 ((Grid.page10752.discount.slice 371 1).append 1 (Grid.page5632.discount.pull 2 0x2c562)))
private theorem q97xRead8Ok : q97xRead8.Valid 8 Sample.v :=
  (((Grid.verified11264.1.pullFull 4 0xd6c7e3f56).append (Grid.verified10240.1.slice (i:=57) (m:=1) (by decide +kernel))).append ((Grid.verified10752.1.slice (i:=371) (m:=1) (by decide +kernel)).append (Grid.verified5632.1.pullFull 2 0x2c562)))
private def q97xRead9 : Source := (((Grid.page15360.discount.append 512 Grid.page14848.discount).append 1024 (Grid.page16384.discount.append 512 Grid.page15872.discount)).append 2048 Grid.page5632.discount)
private theorem q97xRead9Ok : q97xRead9.Valid 2560 Sample.v := (((Grid.verified15360.1.append Grid.verified14848.1).append (Grid.verified16384.1.append Grid.verified15872.1)).append Grid.verified5632.1)
private def q97xRead10 : Source := (q97xRead9.block 8 0x9a709cb068f037b042b03bd03c60146)
private theorem q97xRead10Ok : q97xRead10.Valid 8 Sample.v := (q97xRead9Ok.block (m:=8) (code:=0x9a709cb068f037b042b03bd03c60146) (by decide +kernel))
private def q97xRead11 : Source := ((Grid.page15872.discount.append 512 Grid.page15360.discount).append 1024 (Grid.page16384.discount.append 512 Grid.page6656.discount))
private theorem q97xRead11Ok : q97xRead11.Valid 2048 Sample.v := ((Grid.verified15872.1.append Grid.verified15360.1).append (Grid.verified16384.1.append Grid.verified6656.1))
private def q97xRead12 : Source := (q97xRead11.block 8 0x6df06eb05bd033f05d300d9035f00df)
private theorem q97xRead12Ok : q97xRead12.Valid 8 Sample.v := (q97xRead11Ok.block (m:=8) (code:=0x6df06eb05bd033f05d300d9035f00df) (by decide +kernel))
private def q97xRead13 : Source := (Grid.aux0.phi.pull 8 0x100508440160984020)
private theorem q97xRead13Ok : q97xRead13.Valid 8 Sample.phi :=
  (Grid.certified0.phi.short 8 0x100508440160984020 (by decide +kernel))
private def q97xRead14 : Source := (Grid.aux0.dphi.pull 8 0x100508440160984020)
private theorem q97xRead14Ok : q97xRead14.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x100508440160984020 (by decide +kernel))
private def q97xRead15 : Source := (Grid.aux0.dphi.pull 8 0x1085486411689c4221)
private theorem q97xRead15Ok : q97xRead15.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x1085486411689c4221 (by decide +kernel))
private def q97xRead16 : Source := (Grid.aux0.phi.pull 8 0x2c0d0e0842a1087239)
private theorem q97xRead16Ok : q97xRead16.Valid 8 Sample.phi :=
  (Grid.certified0.phi.short 8 0x2c0d0e0842a1087239 (by decide +kernel))
private def q97xRead17 : Source := (Grid.aux0.dphi.pull 8 0x2c0d0e0842a1087239)
private theorem q97xRead17Ok : q97xRead17.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x2c0d0e0842a1087239 (by decide +kernel))
private def q97xRead18 : Source := (Grid.aux0.dphi.pull 8 0x2c8d4e2852a90c743a)
private theorem q97xRead18Ok : q97xRead18.Valid 8 Sample.dphi :=
  (Grid.certified0.dphi.short 8 0x2c8d4e2852a90c743a (by decide +kernel))
private def q97xRead19 : Source := (Grid.aux0.sinc.pull 8 0x100508440160984020)
private theorem q97xRead19Ok : q97xRead19.Valid 8 Sample.sinc :=
  (Grid.certified0.sinc.short 8 0x100508440160984020 (by decide +kernel))
private def q97xRead20 : Source := (Grid.aux0.sinc.pull 8 0x2c8d4e2852a90c743a)
private theorem q97xRead20Ok : q97xRead20.Valid 8 Sample.sinc :=
  (Grid.certified0.sinc.short 8 0x2c8d4e2852a90c743a (by decide +kernel))
private def q97xRead21 : Source := (Grid.aux0.th.pull 8 0x100508440160984020)
private theorem q97xRead21Ok : q97xRead21.Valid 8 Sample.th :=
  (Grid.certified0.th.short 8 0x100508440160984020 (by decide +kernel))
private def q97xRead22 : Source := (Grid.aux0.th.pull 8 0x2c8d4e2852a90c743a)
private theorem q97xRead22Ok : q97xRead22.Valid 8 Sample.th :=
  (Grid.certified0.th.short 8 0x2c8d4e2852a90c743a (by decide +kernel))
private def q97xRead23 : Source := ((Grid.page15872.discount.append 512 Grid.page15360.discount).append 1024 (Grid.page16384.discount.append 512 Grid.page6144.discount))
private theorem q97xRead23Ok : q97xRead23.Valid 2048 Sample.v := ((Grid.verified15872.1.append Grid.verified15360.1).append (Grid.verified16384.1.append Grid.verified6144.1))
private def q97xRead24 : Source := (q97xRead23.block 8 0x7800780048002c00540038002c00040)
private theorem q97xRead24Ok : q97xRead24.Valid 8 Sample.v := (q97xRead23Ok.block (m:=8) (code:=0x7800780048002c00540038002c00040) (by decide +kernel))
private def q97xRead25 : Source := ((Grid.page15360.price.append 512 Grid.page16384.price).append 1024 (Grid.page15872.price.append 512 Grid.page6144.price))
private theorem q97xRead25Ok : q97xRead25.Valid 2048 Sample.U := ((Grid.verified15360.2.append Grid.verified16384.2).append (Grid.verified15872.2.append Grid.verified6144.2))
private def q97xRead26 : Source := (q97xRead25.block 8 0x6000600050000000280000000000180)
private theorem q97xRead26Ok : q97xRead26.Valid 8 Sample.U := (q97xRead25Ok.block (m:=8) (code:=0x6000600050000000280000000000180) (by decide +kernel))
private def q97xRead27 : Source := ((Grid.page15872.price.append 512 Grid.page15360.price).append 1024 (Grid.page16896.price.append 512 Grid.page6656.price))
private theorem q97xRead27Ok : q97xRead27.Valid 2048 Sample.U := ((Grid.verified15872.2.append Grid.verified15360.2).append (Grid.verified16896.2.append Grid.verified6656.2))
private def q97xRead28 : Source := (q97xRead27.block 8 0x7010701040103810401010103810101)
private theorem q97xRead28Ok : q97xRead28.Valid 8 Sample.U := (q97xRead27Ok.block (m:=8) (code:=0x7010701040103810401010103810101) (by decide +kernel))
private def q97xRead29 : Source := ((Grid.page15872.price.append 512 Grid.page15360.price).append 1024 (Grid.page16384.price.append 512 Grid.page6144.price))
private theorem q97xRead29Ok : q97xRead29.Valid 2048 Sample.U := ((Grid.verified15872.2.append Grid.verified15360.2).append (Grid.verified16384.2.append Grid.verified6144.2))
private def q97xRead30 : Source := (q97xRead29.block 8 0x7800780048002c00540038002c00040)
private theorem q97xRead30Ok : q97xRead30.Valid 8 Sample.U := (q97xRead29Ok.block (m:=8) (code:=0x7800780048002c00540038002c00040) (by decide +kernel))
private def q97xRead31 : Source := (q97xRead29.block 8 0x7810781048102c10541038102c10041)
private theorem q97xRead31Ok : q97xRead31.Valid 8 Sample.U := (q97xRead29Ok.block (m:=8) (code:=0x7810781048102c10541038102c10041) (by decide +kernel))
private def q97xRead32 : Source := (Grid.page0.discount.pull 8 0x883c48330d8683219)
private theorem q97xRead32Ok : q97xRead32.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x883c48330d8683219)
private def q97xRead33 : Source := (Grid.page0.discount.pull 8 0x28141810040201008)
private theorem q97xRead33Ok : q97xRead33.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x28141810040201008)
private def q97xRead34 : Source := (Grid.page0.discount.pull 8 0x100508440160984020)
private theorem q97xRead34Ok : q97xRead34.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x100508440160984020)
private def q97xRead35 : Source := (Grid.page0.discount.pull 8 0x2c0d0e0842a1087239)
private theorem q97xRead35Ok : q97xRead35.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x2c0d0e0842a1087239)
private def q97xRead36 : Source := (Grid.page0.discount.pull 8 0x1386cb8621f0dc6231)
private theorem q97xRead36Ok : q97xRead36.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x1386cb8621f0dc6231)
private def q97xRead37 : Source := (Grid.page0.discount.pull 8 0x361152ebc38978aa54)
private theorem q97xRead37Ok : q97xRead37.Valid 8 Sample.v :=
  (Grid.verified0.1.pullFull 8 0x361152ebc38978aa54)
def q97xInput : Cubes := ⟨⟨⟨packedWord(8,42,288232025419153408,0x9c0000000024000000000a20000000024000000000900000000025800000000),true⟩,⟨packedWord(8,42,288232231577583616,0x9c00000000228000000009c00000000240000000008a0000000024000000000),true⟩⟩,⟨⟨packedWord(8,32,288230378350734999,0x4189374c83126e9800000000000000000000000000000000),true⟩,⟨packedWord(8,32,288230379450246627,0x4189374c4189374c4189374cc49ba5e400000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(8,42,288233086141857792,0x5dbe00000000000000000bb7c000000176f8000000bb7c000000232740000005dbe000000176f8000000),true⟩,⟨packedWord(8,42,288233891381116928,0x8c9d00000000000000000ea5b00000023274000000ea5b000000232740000005dbe000000176f8000000),true⟩⟩,⟨⟨packedWord(8,38,288231200785432576,0xc000000003000000000c000000003000000000c000000003000000000),true⟩,⟨packedWord(8,36,288231441303601152,0x800000000800000000800000000800000000800000000800000000800000000000000000),true⟩⟩⟩
def q97xLeaf : LeafData := ⟨⟨⟨q97xRead2,q97xRead4⟩,⟨⟨packedWord(8,31,288230376151711744,0x28000000700000006000000080000001000000030000000),true⟩,⟨q97xRead5,q97xRead6⟩⟩,⟨⟨packedWord(8,41,288231982737915904,0x282200000010d70000000b25800000056f40000002b7a00000015f40000000),true⟩,⟨q97xRead7,q97xRead8⟩⟩,⟨packedWord(8,48,288413628089664855,0x53555555940d53555555940d53555555940d000000000000a6aaaaab5e5aa6aaaaab5e5aa6aaaaab5e5aa6aaaaab5e5a),packedWord(8,48,288505254058662245,0xfa00000201acfa00000201ac53555555ca4d000000000000fa00000201acfa00000201acfa00000201acfa00000201ac)⟩,⟨q97xRead10,q97xRead12⟩,⟨⟨q97xRead13,⟨q97xRead14,q97xRead15⟩⟩,⟨q97xRead16,⟨q97xRead17,q97xRead18⟩⟩⟩,⟨q97xRead19,q97xRead20⟩,⟨q97xRead21,q97xRead22⟩,⟨⟨packedWord(8,36,288231475956940087,0x92694cd969184cfdcd000309b3e00d862cd4000000000007e4126000d0a4294007d10cfd),packedWord(8,36,288231476024513049,0xdf400f289db205f045004ccdca00112a803b00000000000feedbfd00fc4c9c3009639cba)⟩,⟨packedWord(8,47,288319905618345374,0xf45062b028bfe9f3fd603ad149946d9075e000000000000a4af2cdd559345a1832aaf928b5451be3add1c2a2dcaa1b),packedWord(8,49,288365004062131753,0x957e18cffe4e4acb73ba89ba45345d37b6be40000000000003dd1fc2b05151eb470c975a60f4b9bc70bfaa7ad51a1d4bcc)⟩,⟨packedWord(8,38,288230536456389873,0x288a157176abfc917b80000000000a22855c5d0000000000a22855c5d465cb13ed51972c4fb5),packedWord(8,38,288230579985228111,0x46c30f45e386830c0d700000000011b0c3d1780000000000774a6f35846c30f45e11b0c3d178)⟩,⟨packedWord(8,40,288230376151711744,0xffaac3d7c8ff901a1653ffc92ef07cffd123decdffd10edc9cffcddf4d90),true⟩,⟨packedWord(8,40,288231766300616520,0x60c0d5e82000000000009667e0980660c003b2a496689b522560c0b92a74432c23e1c8432c23e1c8),true⟩⟩⟩,⟨⟨q97xRead24,none⟩,⟨⟨q97xRead26,q97xRead28⟩,⟨q97xRead30,q97xRead31⟩,q97xRead32,q97xRead33,⟨packedWord(8,38,288231493727265531,0xd796f67fcb5e5bd9ff20000000000165587d8000000000000e2765027059561f6000e2765027),packedWord(8,39,288231495534769649,0x89cd3cdaab139a79b55403b5d01f38189f30fb000000000000627cc3ec00c4f987d800f99c31c6)⟩,⟨packedWord(8,41,288231598762502934,0x258480a5207183677691b9ac9b472f0c60d9dda46e306ceed2372259793fa0),packedWord(8,41,288231598762774834,0x25848250aff183683994b9ac9bb6a16c60da0e652e306d0732972259860744)⟩,⟨packedWord(8,41,288231687237739979,0x25418356a150dbff0ee1695060d5a8545e29f351ee1b7fe1dc2d178a7cd47b),packedWord(8,41,288231687238052655,0x254185124e30dbffd16729506144938c5e2a2646be1b7ffa2ce5178a8991af)⟩⟩,⟨⟨packedWord(8,38,288230536456389873,0x288a157176abfc917b80000000000a22855c5d0000000000a22855c5d465cb13ed51972c4fb5),packedWord(8,38,288230579985228111,0x46c30f45e386830c0d700000000011b0c3d1780000000000774a6f35846c30f45e11b0c3d178),packedWord(8,38,288230555619104767,0x3483f1f29f0a520a5a90000000000d20fc7ca700000000009212878ec473d77b7bd1cf5dedef),packedWord(8,38,288230555619104768,0x3483f1f29f0a520a5a90000000000d20fc7ca700000000009212878ec473d77b7bd1cf5dedef)⟩,⟨packedWord(8,35,288231441193279575,0x53cc9936132c3fafc4984936dc8000000005ba8113dafcbb6c71e3f55a7d047eab4fa0),packedWord(8,34,288231458153845280,0x8527e38d6d22d051c0000000001d81d84f560ad7279b64273ef8527e38d6149f8e35),packedWord(8,34,288231450618568985,0x933833b7face4c9761d4076698000000007e0a08cbea739de85c71dea9731c77aa5c),packedWord(8,34,288231450618568986,0x933833b7face4c9761d4076698000000007e0a08cbea739de85c71dea9731c77aa5c)⟩,⟨packedWord(8,39,288230846273382976,0x3bdd7df4a772e28a69cff3cc284d3fcb8a29a73f9714534e7f56532e6c4),packedWord(8,39,288230897274835504,0x38046520e4e985469f72e011948393af6c3e818f4c2a34fb96bdb0fa063),packedWord(8,39,288230871656235482,0x39fe924edeee40ad4327ea06c139a5bdf10d7de372056a193f0aca147e5),packedWord(8,39,288230871656235483,0x39fe924edeee40ad4327ea06c139a5bdf10d7de372056a193f0aca147e5)⟩,⟨packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0),packedWord(8,0,288230376151711744,0x0)⟩,⟨packedWord(8,39,288230875113030059,0x84f5cf24236d0b203866f01ba2971e01426cfb7bc06e8a5c794438ba4374974ece68),packedWord(8,39,288231012858081008,0x6e5a460f42b9ccc2733d7e3008b45ae73309ccf59b41670babf18045a2d989c95e53),packedWord(8,39,288230940842763732,0x7c31c7a4731b4a94a4d6447150427c8e80d13998e8ec64a63301dfd55767ddc90553),packedWord(8,39,288230940842763733,0x7c31c7a4731b4a94a4d6447150427c8e80d13998e8ec64a63301dfd55767ddc90553)⟩⟩,⟨packedWord(8,41,288231598762502934,0x258480a5207183677691b9ac9b472f0c60d9dda46e306ceed2372259793fa0),packedWord(8,41,288231687238052655,0x254185124e30dbffd16729506144938c5e2a2646be1b7ffa2ce5178a8991af),packedWord(8,41,288231642226523332,0x256e993df9b13343534169804d2db10c60eb66e5a626686a682d1d2b5deb03),packedWord(8,41,288231642226523333,0x256e993df9b13343534169804d2db10c60eb66e5a626686a682d1d2b5deb03)⟩,⟨packedWord(8,44,288231289670134191,0x922ace96666a5a7159f7e70d4cb332fd761cdfad76970d4cb332fd84a52a679fb92fd206b36b),packedWord(8,44,288231888809667995,0xd14ca92426a17f8d81009a824a8f2615a17f8d810099a060587d85a824a8f2615bad527f17f4),packedWord(8,44,288231537072599739,0xaed11660468238882ba20880c7a8a9418947ef7609883b72a91743951618cc436a5665140e04),packedWord(8,44,288231537072599740,0xaed11660468238882ba20880c7a8a9418947ef7609883b72a91743951618cc436a5665140e04)⟩,⟨⟨packedWord(8,48,288413628089664855,0x53555555940d53555555940d53555555940d000000000000a6aaaaab5e5aa6aaaaab5e5aa6aaaaab5e5aa6aaaaab5e5a),packedWord(8,48,288505254058662245,0xfa00000201acfa00000201ac53555555ca4d000000000000fa00000201acfa00000201acfa00000201acfa00000201ac),packedWord(8,48,288450278477262144,0x85555555f67185555555f67155b6db6e0e7c000000000000c800000125c0c800000125c0c800000125c0c800000125c0),packedWord(8,48,288450278477262145,0x85555555f67185555555f67155b6db6e0e7c000000000000c800000125c0c800000125c0c800000125c0c800000125c0)⟩,⟨packedWord(8,44,288231289670134191,0x922ace96666a5a7159f7e70d4cb332fd761cdfad76970d4cb332fd84a52a679fb92fd206b36b),packedWord(8,44,288231888809667995,0xd14ca92426a17f8d81009a824a8f2615a17f8d810099a060587d85a824a8f2615bad527f17f4),packedWord(8,44,288231537072599739,0xaed11660468238882ba20880c7a8a9418947ef7609883b72a91743951618cc436a5665140e04),packedWord(8,44,288231537072599740,0xaed11660468238882ba20880c7a8a9418947ef7609883b72a91743951618cc436a5665140e04)⟩,packedWord(8,44,288231289670134191,0x922ace96666a5a7159f7e70d4cb332fd761cdfad76970d4cb332fd84a52a679fb92fd206b36b),packedWord(8,44,288231888809667995,0xd14ca92426a17f8d81009a824a8f2615a17f8d810099a060587d85a824a8f2615bad527f17f4)⟩⟩,none⟩
theorem q97xLeafValid : q97xLeaf.Valid 8 := ⟨⟨⟨q97xRead2Ok,q97xRead4Ok⟩,⟨q97xRead5Ok,q97xRead6Ok⟩,⟨q97xRead7Ok,q97xRead8Ok⟩,⟨q97xRead10Ok,q97xRead12Ok⟩,⟨⟨q97xRead13Ok,⟨q97xRead14Ok,q97xRead15Ok⟩⟩,⟨q97xRead16Ok,⟨q97xRead17Ok,q97xRead18Ok⟩⟩⟩,⟨q97xRead19Ok,q97xRead20Ok⟩,⟨q97xRead21Ok,q97xRead22Ok⟩⟩,⟨⟨q97xRead24Ok,(by intro t ht; cases ht)⟩,⟨⟨q97xRead26Ok,q97xRead28Ok⟩,⟨q97xRead30Ok,q97xRead31Ok⟩,q97xRead32Ok,q97xRead33Ok⟩⟩,(by intro t ht; cases ht)⟩
def q97xPay : BasicRead := ⟨⟨q97xRead34,q97xRead35⟩,⟨q97xRead36,q97xRead37⟩,(.right ⟨packedWord(8,44,288232209703018498,0x8571a0b1f0071c669552b8952e8bb66ab6f1baf6187971c669552b87ca69d44e31),packedWord(8,44,288232753713216225,0xa5e28ca346d7ab546c1d0aa226353c0688a2b41b5bc87ab546c1d0a86d3394d6b7)⟩ ⟨⟨packedWord(8,41,288231598762502934,0x258480a5207183677691b9ac9b472f0c60d9dda46e306ceed2372259793fa0),packedWord(8,41,288231687238052655,0x254185124e30dbffd16729506144938c5e2a2646be1b7ffa2ce5178a8991af)⟩,⟨packedWord(8,38,288230421696917718,0x5177af8baa5a3c5885800000000004e158ab0604d206b6fc3175d249a1c93aa9a646de064a50),packedWord(8,39,288230455761054838,0x62377a79fb2aaf7684ec12a0f5b57077348dd83000000000018827e111c3b9a46ec18700ba2645)⟩⟩),⟨packedWord(8,46,288264901115380323,0x3dcaa46afc9af4c0c1aa5e316344c695e8c0000000000046ccfe5b8f31ee56faaab3fa26a735bc00289a9cd6f000),packedWord(8,46,288264901115380324,0x3dcaa46afc9af4c0c1aa5e316344c695e8c0000000000046ccfe5b8f31ee56faaab3fa26a735bc00289a9cd6f000)⟩,⟨packedWord(8,46,288235303820848651,0xbb3bed971a8a60a1583822ccf65fab4d6be60a1583822c9828560e08b2a37f4ecaa31),packedWord(8,46,288235303820848652,0xbb3bed971a8a60a1583822ccf65fab4d6be60a1583822c9828560e08b2a37f4ecaa31)⟩⟩
theorem q97xPayValid : q97xPay.Valid 8 := ⟨⟨q97xRead34Ok,q97xRead35Ok⟩,⟨q97xRead36Ok,q97xRead37Ok⟩⟩
theorem q97xCheck : Safe.LeafData.basic q97xLeaf 8 pMiddleZero .long q97xInput q97xPay = true := by decide +kernel
theorem q97xDone  : Solved pMiddleZero .long 1 8 q97xInput := Safe.basic q97xLeafValid q97xPayValid q97xCheck
end FreeOrder.FullInfo.Packed.GenZeroLong
