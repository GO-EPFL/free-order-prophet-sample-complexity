import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.MidFivePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFiveLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q666xRead1 : Source := (((Grid.page14336.discount.pull 3 0x4038100).append 3 (Grid.page14848.discount.pull 2 0x10080)).append 5 (Grid.page15360.discount.pull 2 0x0))
private theorem q666xRead1Ok : q666xRead1.Valid 7 Sample.v :=
  (((Grid.verified14336.1.pullFull 3 0x4038100).append (Grid.verified14848.1.pullFull 2 0x10080)).append (Grid.verified15360.1.pullFull 2 0x0))
private def q666xRead2 : Source := ((Grid.page14848.discount.append 512 Grid.page14336.discount).append 1024 Grid.page15360.discount)
private theorem q666xRead2Ok : q666xRead2.Valid 1536 Sample.v := ((Grid.verified14848.1.append Grid.verified14336.1).append Grid.verified15360.1)
private def q666xRead3 : Source := (q666xRead2.block 7 0x58005800140040003c000800080)
private theorem q666xRead3Ok : q666xRead3.Valid 7 Sample.v := (q666xRead2Ok.block (m:=7) (code:=0x58005800140040003c000800080) (by decide +kernel))
private def q666xRead4 : Source := (Grid.page0.discount.pull 7 0x190ac642b190ac56)
private theorem q666xRead4Ok : q666xRead4.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x190ac642b190ac56)
private def q666xRead5 : Source := (Grid.page0.discount.pull 7 0x194ae652b994ae57)
private theorem q666xRead5Ok : q666xRead5.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x194ae652b994ae57)
private def q666xRead6 : Source := (Grid.page6144.discount.append 512 Grid.page5632.discount)
private theorem q666xRead6Ok : q666xRead6.Valid 1024 Sample.v := (Grid.verified6144.1.append Grid.verified5632.1)
private def q666xRead7 : Source := (q666xRead6.block 7 0x31f00aa031b0019031600160013)
private theorem q666xRead7Ok : q666xRead7.Valid 7 Sample.v := (q666xRead6Ok.block (m:=7) (code:=0x31f00aa031b0019031600160013) (by decide +kernel))
private def q666xRead8 : Source := (q666xRead6.block 7 0x32000ab031c001a031700170014)
private theorem q666xRead8Ok : q666xRead8.Valid 7 Sample.v := (q666xRead6Ok.block (m:=7) (code:=0x32000ab031c001a031700170014) (by decide +kernel))
private def q666xRead9 : Source := (((Grid.page12800.discount.pull 3 0x3dbb7ad).append 3 (Grid.page13312.discount.slice 10 1)).append 4 ((Grid.page12800.discount.slice 300 1).append 1 (Grid.page13312.discount.pull 2 0x159f9)))
private theorem q666xRead9Ok : q666xRead9.Valid 7 Sample.v :=
  (((Grid.verified12800.1.pullFull 3 0x3dbb7ad).append (Grid.verified13312.1.slice (i:=10) (m:=1) (by decide +kernel))).append ((Grid.verified12800.1.slice (i:=300) (m:=1) (by decide +kernel)).append (Grid.verified13312.1.pullFull 2 0x159f9)))
private def q666xRead10 : Source := ((Grid.page13824.discount.append 512 Grid.page13312.discount).append 1024 Grid.page14336.discount)
private theorem q666xRead10Ok : q666xRead10.Valid 1536 Sample.v := ((Grid.verified13824.1.append Grid.verified13312.1).append Grid.verified14336.1)
private def q666xRead11 : Source := (q666xRead10.block 7 0x42d04e403ed016402fe03e40062)
private theorem q666xRead11Ok : q666xRead11.Valid 7 Sample.v := (q666xRead10Ok.block (m:=7) (code:=0x42d04e403ed016402fe03e40062) (by decide +kernel))
private def q666xRead12 : Source := (((Grid.aux1024.phi.pull 4 0x4db05361d).append 4 (Grid.aux1280.phi.slice 82 1)).append 5 ((Grid.aux1024.phi.slice 155 1).append 1 (Grid.aux1280.phi.slice 82 1)))
private theorem q666xRead12Ok : q666xRead12.Valid 7 Sample.phi :=
  (((Grid.certified1024.phi.short 4 0x4db05361d (by decide +kernel)).append (Grid.certified1280.phi.slice (i:=82) (m:=1) (by decide +kernel))).append ((Grid.certified1024.phi.slice (i:=155) (m:=1) (by decide +kernel)).append (Grid.certified1280.phi.slice (i:=82) (m:=1) (by decide +kernel))))
private def q666xRead13 : Source := (((Grid.aux1024.dphi.pull 4 0x4db05361d).append 4 (Grid.aux1280.dphi.slice 82 1)).append 5 ((Grid.aux1024.dphi.slice 155 1).append 1 (Grid.aux1280.dphi.slice 82 1)))
private theorem q666xRead13Ok : q666xRead13.Valid 7 Sample.dphi :=
  (((Grid.certified1024.dphi.short 4 0x4db05361d (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=82) (m:=1) (by decide +kernel))).append ((Grid.certified1024.dphi.slice (i:=155) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=82) (m:=1) (by decide +kernel))))
private def q666xRead14 : Source := (((Grid.aux1024.dphi.pull 4 0x4e309381e).append 4 (Grid.aux1280.dphi.slice 83 1)).append 5 ((Grid.aux1024.dphi.slice 156 1).append 1 (Grid.aux1280.dphi.slice 83 1)))
private theorem q666xRead14Ok : q666xRead14.Valid 7 Sample.dphi :=
  (((Grid.certified1024.dphi.short 4 0x4e309381e (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=83) (m:=1) (by decide +kernel))).append ((Grid.certified1024.dphi.slice (i:=156) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=83) (m:=1) (by decide +kernel))))
private def q666xRead15 : Source := ((Grid.aux1280.phi.append 256 Grid.aux1536.phi).append 512 Grid.aux1792.phi)
private theorem q666xRead15Ok : q666xRead15.Valid 768 Sample.phi := ((Grid.certified1280.phi.append Grid.certified1536.phi).append Grid.certified1792.phi)
private def q666xRead16 : Source := (q666xRead15.block 7 0x253010602530175010900e40052)
private theorem q666xRead16Ok : q666xRead16.Valid 7 Sample.phi := (q666xRead15Ok.block (m:=7) (code:=0x253010602530175010900e40052) (by decide +kernel))
private def q666xRead17 : Source := ((Grid.aux1280.dphi.append 256 Grid.aux1536.dphi).append 512 Grid.aux1792.dphi)
private theorem q666xRead17Ok : q666xRead17.Valid 768 Sample.dphi := ((Grid.certified1280.dphi.append Grid.certified1536.dphi).append Grid.certified1792.dphi)
private def q666xRead18 : Source := (q666xRead17.block 7 0x253010602530175010900e40052)
private theorem q666xRead18Ok : q666xRead18.Valid 7 Sample.dphi := (q666xRead17Ok.block (m:=7) (code:=0x253010602530175010900e40052) (by decide +kernel))
private def q666xRead19 : Source := (q666xRead17.block 7 0x254010702540176010a00e50053)
private theorem q666xRead19Ok : q666xRead19.Valid 7 Sample.dphi := (q666xRead17Ok.block (m:=7) (code:=0x254010702540176010a00e50053) (by decide +kernel))
private def q666xRead20 : Source := (((Grid.aux1024.sinc.pull 4 0x4db05361d).append 4 (Grid.aux1280.sinc.slice 82 1)).append 5 ((Grid.aux1024.sinc.slice 155 1).append 1 (Grid.aux1280.sinc.slice 82 1)))
private theorem q666xRead20Ok : q666xRead20.Valid 7 Sample.sinc :=
  (((Grid.certified1024.sinc.short 4 0x4db05361d (by decide +kernel)).append (Grid.certified1280.sinc.slice (i:=82) (m:=1) (by decide +kernel))).append ((Grid.certified1024.sinc.slice (i:=155) (m:=1) (by decide +kernel)).append (Grid.certified1280.sinc.slice (i:=82) (m:=1) (by decide +kernel))))
private def q666xRead21 : Source := ((Grid.aux1280.sinc.append 256 Grid.aux1536.sinc).append 512 Grid.aux1792.sinc)
private theorem q666xRead21Ok : q666xRead21.Valid 768 Sample.sinc := ((Grid.certified1280.sinc.append Grid.certified1536.sinc).append Grid.certified1792.sinc)
private def q666xRead22 : Source := (q666xRead21.block 7 0x254010702540176010a00e50053)
private theorem q666xRead22Ok : q666xRead22.Valid 7 Sample.sinc := (q666xRead21Ok.block (m:=7) (code:=0x254010702540176010a00e50053) (by decide +kernel))
private def q666xRead23 : Source := (((Grid.aux1024.th.pull 4 0x4db05361d).append 4 (Grid.aux1280.th.slice 82 1)).append 5 ((Grid.aux1024.th.slice 155 1).append 1 (Grid.aux1280.th.slice 82 1)))
private theorem q666xRead23Ok : q666xRead23.Valid 7 Sample.th :=
  (((Grid.certified1024.th.short 4 0x4db05361d (by decide +kernel)).append (Grid.certified1280.th.slice (i:=82) (m:=1) (by decide +kernel))).append ((Grid.certified1024.th.slice (i:=155) (m:=1) (by decide +kernel)).append (Grid.certified1280.th.slice (i:=82) (m:=1) (by decide +kernel))))
private def q666xRead24 : Source := ((Grid.aux1280.th.append 256 Grid.aux1536.th).append 512 Grid.aux1792.th)
private theorem q666xRead24Ok : q666xRead24.Valid 768 Sample.th := ((Grid.certified1280.th.append Grid.certified1536.th).append Grid.certified1792.th)
private def q666xRead25 : Source := (q666xRead24.block 7 0x254010702540176010a00e50053)
private theorem q666xRead25Ok : q666xRead25.Valid 7 Sample.th := (q666xRead24Ok.block (m:=7) (code:=0x254010702540176010a00e50053) (by decide +kernel))
private def q666xRead26 : Source := ((Grid.page14336.discount.append 512 Grid.page14848.discount).append 1024 Grid.page15360.discount)
private theorem q666xRead26Ok : q666xRead26.Valid 1536 Sample.v := ((Grid.verified14336.1.append Grid.verified14848.1).append Grid.verified15360.1)
private def q666xRead27 : Source := (q666xRead26.block 7 0x4c004c002e003400160022001c0)
private theorem q666xRead27Ok : q666xRead27.Valid 7 Sample.v := (q666xRead26Ok.block (m:=7) (code:=0x4c004c002e003400160022001c0) (by decide +kernel))
private def q666xRead28 : Source := ((Grid.aux1024.phi.append 256 Grid.aux1280.phi).append 512 Grid.aux1536.phi)
private theorem q666xRead28Ok : q666xRead28.Valid 768 Sample.phi := ((Grid.certified1024.phi.append Grid.certified1280.phi).append Grid.certified1536.phi)
private def q666xRead29 : Source := (q666xRead28.block 7 0x249014c0249017e0160013b00b3)
private theorem q666xRead29Ok : q666xRead29.Valid 7 Sample.phi := (q666xRead28Ok.block (m:=7) (code:=0x249014c0249017e0160013b00b3) (by decide +kernel))
private def q666xRead30 : Source := ((Grid.aux1024.dphi.append 256 Grid.aux1280.dphi).append 512 Grid.aux1536.dphi)
private theorem q666xRead30Ok : q666xRead30.Valid 768 Sample.dphi := ((Grid.certified1024.dphi.append Grid.certified1280.dphi).append Grid.certified1536.dphi)
private def q666xRead31 : Source := (q666xRead30.block 7 0x249014c0249017e0160013b00b3)
private theorem q666xRead31Ok : q666xRead31.Valid 7 Sample.dphi := (q666xRead30Ok.block (m:=7) (code:=0x249014c0249017e0160013b00b3) (by decide +kernel))
private def q666xRead32 : Source := (q666xRead30.block 7 0x24a014d024a017f0161013c00b4)
private theorem q666xRead32Ok : q666xRead32.Valid 7 Sample.dphi := (q666xRead30Ok.block (m:=7) (code:=0x24a014d024a017f0161013c00b4) (by decide +kernel))
private def q666xRead33 : Source := (((Grid.page14336.price.pull 3 0x4038100).append 3 (Grid.page14848.price.pull 2 0x10080)).append 5 (Grid.page15360.price.pull 2 0x0))
private theorem q666xRead33Ok : q666xRead33.Valid 7 Sample.U :=
  (((Grid.verified14336.2.pullFull 3 0x4038100).append (Grid.verified14848.2.pullFull 2 0x10080)).append (Grid.verified15360.2.pullFull 2 0x0))
private def q666xRead34 : Source := ((Grid.page14848.price.append 512 Grid.page14336.price).append 1024 Grid.page15360.price)
private theorem q666xRead34Ok : q666xRead34.Valid 1536 Sample.U := ((Grid.verified14848.2.append Grid.verified14336.2).append Grid.verified15360.2)
private def q666xRead35 : Source := (q666xRead34.block 7 0x58105810141040103c100810081)
private theorem q666xRead35Ok : q666xRead35.Valid 7 Sample.U := (q666xRead34Ok.block (m:=7) (code:=0x58105810141040103c100810081) (by decide +kernel))
private def q666xRead36 : Source := ((Grid.page14336.price.append 512 Grid.page14848.price).append 1024 Grid.page15360.price)
private theorem q666xRead36Ok : q666xRead36.Valid 1536 Sample.U := ((Grid.verified14336.2.append Grid.verified14848.2).append Grid.verified15360.2)
private def q666xRead37 : Source := (q666xRead36.block 7 0x4c004c002e003400160022001c0)
private theorem q666xRead37Ok : q666xRead37.Valid 7 Sample.U := (q666xRead36Ok.block (m:=7) (code:=0x4c004c002e003400160022001c0) (by decide +kernel))
private def q666xRead38 : Source := (q666xRead36.block 7 0x4c104c102e103410161022101c1)
private theorem q666xRead38Ok : q666xRead38.Valid 7 Sample.U := (q666xRead36Ok.block (m:=7) (code:=0x4c104c102e103410161022101c1) (by decide +kernel))
private def q666xRead39 : Source := (Grid.page0.discount.pull 7 0x5e66d6fa35a28140)
private theorem q666xRead39Ok : q666xRead39.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x5e66d6fa35a28140)
private def q666xRead40 : Source := (Grid.page0.discount.pull 7 0x25d0496442590488)
private theorem q666xRead40Ok : q666xRead40.Valid 7 Sample.v :=
  (Grid.verified0.1.pullFull 7 0x25d0496442590488)
private def q666xRead41 : Source := (Grid.page1024.discount.pull 7 0x54937524db05361d)
private theorem q666xRead41Ok : q666xRead41.Valid 7 Sample.v :=
  (Grid.verified1024.1.pullFull 7 0x54937524db05361d)
private def q666xRead42 : Source := ((Grid.page1024.discount.pull 2 0x3c952).append 2 (Grid.page1536.discount.pull 5 0x1530354cea09))
private theorem q666xRead42Ok : q666xRead42.Valid 7 Sample.v :=
  ((Grid.verified1024.1.pullFull 2 0x3c952).append (Grid.verified1536.1.pullFull 5 0x1530354cea09))
private def q666xRead43 : Source := ((Grid.page1024.discount.slice 480 1).append 1 (Grid.page1536.discount.pull 6 0x34271cbab95860))
private theorem q666xRead43Ok : q666xRead43.Valid 7 Sample.v :=
  ((Grid.verified1024.1.slice (i:=480) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.pullFull 6 0x34271cbab95860))
private def q666xRead44 : Source := (((Grid.page1024.discount.pull 4 0xccf7b2722).append 4 (Grid.page1536.discount.slice 105 1)).append 5 ((Grid.page1024.discount.slice 412 1).append 1 (Grid.page1536.discount.slice 111 1)))
private theorem q666xRead44Ok : q666xRead44.Valid 7 Sample.v :=
  (((Grid.verified1024.1.pullFull 4 0xccf7b2722).append (Grid.verified1536.1.slice (i:=105) (m:=1) (by decide +kernel))).append ((Grid.verified1024.1.slice (i:=412) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=111) (m:=1) (by decide +kernel))))
private def q666xRead45 : Source := (((Grid.page1536.discount.pull 4 0xe1dee589f).append 4 (Grid.page2048.discount.slice 197 1)).append 5 ((Grid.page1536.discount.slice 325 1).append 1 (Grid.page2048.discount.slice 210 1)))
private theorem q666xRead45Ok : q666xRead45.Valid 7 Sample.v :=
  (((Grid.verified1536.1.pullFull 4 0xe1dee589f).append (Grid.verified2048.1.slice (i:=197) (m:=1) (by decide +kernel))).append ((Grid.verified1536.1.slice (i:=325) (m:=1) (by decide +kernel)).append (Grid.verified2048.1.slice (i:=210) (m:=1) (by decide +kernel))))
private def q666xRead46 : Source := (((Grid.page1024.discount.pull 4 0xbf58276b3).append 4 (Grid.page1536.discount.slice 73 1)).append 5 ((Grid.page1024.discount.slice 332 1).append 1 (Grid.page1536.discount.slice 73 1)))
private theorem q666xRead46Ok : q666xRead46.Valid 7 Sample.v :=
  (((Grid.verified1024.1.pullFull 4 0xbf58276b3).append (Grid.verified1536.1.slice (i:=73) (m:=1) (by decide +kernel))).append ((Grid.verified1024.1.slice (i:=332) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.slice (i:=73) (m:=1) (by decide +kernel))))
private def q666xRead47 : Source := (((Grid.page13312.discount.pull 2 0x1c90c).append 2 (Grid.page12800.discount.slice 511 1)).append 3 ((Grid.page13312.discount.pull 2 0x12dc1).append 2 (Grid.page13824.discount.pull 2 0xed73)))
private theorem q666xRead47Ok : q666xRead47.Valid 7 Sample.v :=
  (((Grid.verified13312.1.pullFull 2 0x1c90c).append (Grid.verified12800.1.slice (i:=511) (m:=1) (by decide +kernel))).append ((Grid.verified13312.1.pullFull 2 0x12dc1).append (Grid.verified13824.1.pullFull 2 0xed73)))
def q666xInput : Cubes := ⟨⟨⟨packedWord(7,38,288234293161885696,0x3000000000c00000000180000000060000000000000000003000000000000000000),true⟩,⟨packedWord(7,38,288234344701493248,0x3c00000000f00000000180000000090000000000000000003000000000c00000000),true⟩⟩,⟨⟨packedWord(7,33,288230422331200110,0x6a7ef9db400000001a9fbe76d000000006a7ef9db40000000000000000),true⟩,⟨packedWord(7,34,288230425904612900,0x27ef9db240000000027ef9db24353f7cede7ef9db24353f7cedcd4fdf3b7),true⟩⟩,⟨⟨packedWord(7,40,288237112338153472,0xbb7c000000bb7c000000bb7c000000bb7c0000000000000000bb7c0000000000000000),true⟩,⟨packedWord(7,41,288237917577412608,0x5dbe0000002edf000000176f8000000bb7c0000000000000000176f80000000000000000),true⟩⟩,⟨⟨packedWord(7,36,288231200785432576,0x800000000000000000000000000800000000),true⟩,⟨packedWord(7,0,288231269504909312,0x0),true⟩⟩⟩
def q666xLeaf : LeafData := ⟨⟨⟨q666xRead1,q666xRead3⟩,⟨⟨packedWord(7,32,288230399237160960,0xe000000000000000e000000000000000e00000000000000000000000),true⟩,⟨q666xRead4,q666xRead5⟩⟩,⟨⟨packedWord(7,37,288231962605256704,0x2400000032800000000500000008180000000000000002000000000fd0000000),true⟩,⟨q666xRead7,q666xRead8⟩⟩,⟨packedWord(7,42,288250367272216656,0xfaba706134c00000000009bf3861e64000000000009bf3861e6426fce187990),packedWord(7,42,288253046494552545,0xcc38ce1bab00000000000cc38ce1bab00000000000cc38ce1bab330e3386eac)⟩,⟨q666xRead9,q666xRead11⟩,⟨⟨q666xRead12,⟨q666xRead13,q666xRead14⟩⟩,⟨q666xRead16,⟨q666xRead18,q666xRead19⟩⟩⟩,⟨q666xRead20,q666xRead22⟩,⟨q666xRead23,q666xRead25⟩,⟨⟨packedWord(7,30,288231476561042478,0x4fe9fe800000001804833a2c2ec85a19b119f617f42cd3b8eb4b),packedWord(7,30,288231476956492578,0xd9a14350000000205581a254626cda343877b5d6b3ab99aa54d4)⟩,⟨packedWord(7,41,288240089830073871,0x2555cb0553ebc2bd9ed80133ebd19798c89bb1788000000000260e88d5e5f2f54436736),packedWord(7,41,288241444091662851,0x429b6e797741e479a7260529c0f650cc47a96f75800000000031f45ce62d3929dc70b83)⟩,⟨packedWord(7,35,288230508247261551,0x1a45948e097bcbbf1ce91652382),packedWord(7,35,288230536456389874,0x11d8bf4c38000000004762fd30e)⟩,⟨packedWord(7,32,288231449410551067,0xd37aca5d09211038ddcc038c0a8e8f06dee6c396e0080638),true⟩,⟨packedWord(7,38,288232404872806175,0x2f84e9cd97c073e93bc2f84e9cd97c073e93bc000000000062c1f9aeb806eda1dc8),true⟩⟩⟩,⟨⟨q666xRead27,(some ⟨⟨q666xRead29,⟨q666xRead31,q666xRead32⟩⟩,⟨q666xRead13,q666xRead19⟩,⟨⟨q666xRead12,⟨q666xRead13,q666xRead14⟩⟩,⟨q666xRead16,⟨q666xRead18,q666xRead19⟩⟩⟩⟩)⟩,⟨⟨q666xRead33,q666xRead35⟩,⟨q666xRead37,q666xRead38⟩,q666xRead39,q666xRead40,⟨packedWord(7,33,288231499722530939,0xde005b02482b6eaee152d10fa5f2ad5272f956a93),packedWord(7,33,288231502144144801,0x9f3e8dd14f9f46e8d3c0d6469e9e8cf9b4f03591a)⟩,⟨packedWord(7,37,288232710981415304,0x5504368aa6a821b4552ac8fdd1755647ee8ba8000000000adca6ed8c000000000),packedWord(7,37,288232710982406918,0x55043b5ddea821daeeeac8fe6cad5647f36568000000000adca7891c000000000)⟩,⟨packedWord(7,37,288232734307260158,0x67d6eff38f3eb77f9c6aa11653867e95d146e8000000000ab554b39255aaa59c9),packedWord(7,37,288232734308271684,0x67d6f5ed773eb7af6baaa116edfe7e95d87f18000000000ab5554e7255aaaa739)⟩⟩,⟨⟨packedWord(7,35,288230508247261551,0x1a45948e097bcbbf1ce91652382),packedWord(7,35,288230536456389874,0x11d8bf4c38000000004762fd30e),packedWord(7,35,288230520991096744,0x16d2c0456cdac568d5db4b0115b),packedWord(7,35,288230520991096745,0x16d2c0456cdac568d5db4b0115b)⟩,⟨packedWord(7,37,288231130379169447,0x14b4621e560000000003625f600f29166e87e9701a7cac507d85a16c),packedWord(7,36,288231201204555797,0x6a61cd6490000000006a61cd6495429d1de66a61cd649b82d3ee09),packedWord(7,36,288231165550389058,0x8841e54c80000000006c014b3917d2278613921344942e1241e185),packedWord(7,36,288231165550389059,0x8841e54c80000000006c014b3917d2278613921344942e1241e185)⟩,⟨packedWord(7,35,288231315739079524,0x1650d182aeca1a3055ae2932e875c5265d0e000000000bbc2ee18000000000),packedWord(7,35,288231322039317546,0x1a7d5bf5e34fab7ebc2c9dd76268395d0432000000000b586a8c616b0d518c),packedWord(7,35,288231318915587367,0x1877c49f6b0ef893ed2d6297cab7081b774e000000000b8a12d480ba3044ba),packedWord(7,35,288231318915587368,0x1877c49f6b0ef893ed2d6297cab7081b774e000000000b8a12d480ba3044ba)⟩,⟨packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0),packedWord(7,0,288230376151711744,0x0)⟩,⟨packedWord(7,34,288231281105452006,0x363e1a4c0d8f869300000000000000000039a0f5d756a57538679a0f5d75),packedWord(7,35,288231310189653833,0x16f959022adf2b20451825942aa5f01372ee872acba4c0000000038d3ea344),packedWord(7,34,288231298921779596,0x3e35eb3c5f8d7acf140000000033649fad21d7e859205a9c9132e261bd21),packedWord(7,34,288231298921779597,0x3e35eb3c5f8d7acf140000000033649fad21d7e859205a9c9132e261bd21)⟩⟩,⟨packedWord(7,37,288232710981415304,0x5504368aa6a821b4552ac8fdd1755647ee8ba8000000000adca6ed8c000000000),packedWord(7,37,288232734308271684,0x67d6f5ed773eb7af6baaa116edfe7e95d87f18000000000ab5554e7255aaaa739),packedWord(7,37,288232722685429122,0x5e8f5aad62f47ad56b0ab52fb0916aaea89bb0000000000ac924ddb02b4be71c9),packedWord(7,37,288232722685429123,0x5e8f5aad62f47ad56b0ab52fb0916aaea89bb0000000000ac924ddb02b4be71c9)⟩,⟨packedWord(7,39,288235490347659984,0x1d420f846afa841f08d580000000000000000001f3e06bb93db8b31e8897cf81aee4f),packedWord(7,41,288236582489437531,0x4a8082f56fa540417ab7c4559256af34703244d0018a9e5a0a480000000000acbcc66b29),packedWord(7,40,288236116716748098,0xa62d5e3a83a62d5e3a8300000000001fb231856f564beddaac036e944803780a047f2a),packedWord(7,40,288236116716748099,0xa62d5e3a83a62d5e3a8300000000001fb231856f564beddaac036e944803780a047f2a)⟩,⟨⟨packedWord(7,42,288250367272216656,0xfaba706134c00000000009bf3861e64000000000009bf3861e6426fce187990),packedWord(7,42,288253046494552545,0xcc38ce1bab00000000000cc38ce1bab00000000000cc38ce1bab330e3386eac),packedWord(7,42,288251622753214814,0xe6556fa45140000000000b1a65072f140000000000b1a65072f16c69941cbc5),packedWord(7,42,288251622753214815,0xe6556fa45140000000000b1a65072f140000000000b1a65072f16c69941cbc5)⟩,⟨packedWord(7,0,288231475663339520,0x0),packedWord(7,0,288231475663339520,0x0),packedWord(7,0,288231475663339520,0x0),packedWord(7,0,288231475663339520,0x0)⟩,packedWord(7,39,288235490347659984,0x1d420f846afa841f08d580000000000000000001f3e06bb93db8b31e8897cf81aee4f),packedWord(7,41,288236582489437531,0x4a8082f56fa540417ab7c4559256af34703244d0018a9e5a0a480000000000acbcc66b29)⟩⟩,none⟩
theorem q666xLeafValid : q666xLeaf.Valid 7 := ⟨⟨⟨q666xRead1Ok,q666xRead3Ok⟩,⟨q666xRead4Ok,q666xRead5Ok⟩,⟨q666xRead7Ok,q666xRead8Ok⟩,⟨q666xRead9Ok,q666xRead11Ok⟩,⟨⟨q666xRead12Ok,⟨q666xRead13Ok,q666xRead14Ok⟩⟩,⟨q666xRead16Ok,⟨q666xRead18Ok,q666xRead19Ok⟩⟩⟩,⟨q666xRead20Ok,q666xRead22Ok⟩,⟨q666xRead23Ok,q666xRead25Ok⟩⟩,⟨⟨q666xRead27Ok,(by intro t ht; cases ht; exact ⟨⟨q666xRead29Ok,⟨q666xRead31Ok,q666xRead32Ok⟩⟩,⟨q666xRead13Ok,q666xRead19Ok⟩,⟨⟨q666xRead12Ok,⟨q666xRead13Ok,q666xRead14Ok⟩⟩,⟨q666xRead16Ok,⟨q666xRead18Ok,q666xRead19Ok⟩⟩⟩⟩)⟩,⟨⟨q666xRead33Ok,q666xRead35Ok⟩,⟨q666xRead37Ok,q666xRead38Ok⟩,q666xRead39Ok,q666xRead40Ok⟩⟩,(by intro t ht; cases ht)⟩
def q666xPay : RefinedRead := ⟨⟨q666xRead41,q666xRead42⟩,⟨q666xRead43,⟨q666xRead44,q666xRead45⟩,⟨q666xRead44,q666xRead45⟩⟩,⟨q666xRead46,⟨q666xRead41,q666xRead42⟩,⟨q666xRead41,q666xRead42⟩⟩,(.left ⟨q666xRead47,⟨q666xRead9,q666xRead11⟩,⟨q666xRead9,q666xRead11⟩⟩ ⟨packedWord(7,35,288230694470653875,0x42ad47d840000000048b0c1efa4748e947986385107e4d32e0943ce78c5a4),packedWord(7,35,288230713659510196,0x8b7ba6988000000004dcfeca8169558621950657c909cee2ea3b3f193bea1),packedWord(7,35,288230703640696540,0x62a3c9028000000004a91ef733562aba2316cba9797e116313883df0547cf),packedWord(7,35,288230703640696541,0x62a3c9028000000004a91ef733562aba2316cba9797e116313883df0547cf)⟩ ⟨⟨packedWord(7,38,288232069810021915,0x322b798fc270f34a8bc00000000064d641fbc89e6b8684724af36c3922cbb574d7),packedWord(7,35,288232348616868043,0xea19316370808d0ec000000000a21d682f07fc6efd84a1d3a432e6874a36d),packedWord(7,37,288232198611884753,0xd81ac84250745dfd8200000000083c6d55541a288e61ccb9c59a4516531f6f76),packedWord(7,37,288232198611884754,0xd81ac84250745dfd8200000000083c6d55541a288e61ccb9c59a4516531f6f76)⟩,⟨packedWord(7,34,288230751902983803,0x3291c209ac637ee8325e38f752738a6af3477ff4f1c77ede1c8400000000),packedWord(7,37,288230816509096320,0x50fb0ff1b23a5482c1f335c936c12ac51ef19b212354f21c358a2f3c000000000),packedWord(7,36,288230781648813312,0x9e15527d18f47503b78fb71c9fa34ba21771547ebd0906c779c7d5000000000),packedWord(7,36,288230781648813313,0x9e15527d18f47503b78fb71c9fa34ba21771547ebd0906c779c7d5000000000)⟩⟩ ⟨⟨packedWord(7,37,288232270144134448,0x170d379c71fc4a3ee26000000000af41aca39a2e0fd9d255ce589d09c4322908f),packedWord(7,37,288232524724264100,0x4c8982b9d29cbf1b5c26bac919a85ea3a22f00000000000772dd65cc58c4ccfd4),packedWord(7,36,288232402016929130,0x8a6817ccaf361472ad000000000e8f6c71091f29a2ba24d3b9f9eef2719458d),packedWord(7,36,288232402016929131,0x8a6817ccaf361472ad000000000e8f6c71091f29a2ba24d3b9f9eef2719458d)⟩,⟨packedWord(7,33,288230705898363254,0x99749c08e7d9263e74529c7d5993954ff31b50b93483baf65),packedWord(7,36,288230758257625932,0xf6657743abd5712974f033f7d124287aa1ed8f6834bdf9ad550168000000000),packedWord(7,35,288230733301392948,0x1541545f8e198f35235c554dd89319fb0868f276bc69e1885ccc7000000000),packedWord(7,35,288230733301392949,0x1541545f8e198f35235c554dd89319fb0868f276bc69e1885ccc7000000000)⟩⟩ ⟨⟨packedWord(7,37,288232363341893493,0x1ed2eb28fe5e9bd00a60000000007c750bb41971530dba1402c2831f332634058),packedWord(7,37,288232549616707050,0x620951c70f466cbc5b68e1342061886e52a088000000000a644edd20869a76b22),packedWord(7,37,288232465756331299,0x308e2aca0264f81aeb40e2316560691f6da5e000000000095ebfacdcb1ca5c4a4),packedWord(7,37,288232465756331300,0x308e2aca0264f81aeb40e2316560691f6da5e000000000095ebfacdcb1ca5c4a4)⟩,⟨packedWord(7,34,288230695478474310,0x1431a35b1873fae65362b54b227cc77129968cbc101b5ef5a1f),packedWord(7,36,288230742725140809,0xa652adec5706ebacbea8768106b32747598f6240f7e3363b524159000000000),packedWord(7,35,288230721627284257,0xd0e44322112767c80c46aade841bdf40c3ec5a64655985e8f32f000000000),packedWord(7,35,288230721627284258,0xd0e44322112767c80c46aade841bdf40c3ec5a64655985e8f32f000000000)⟩⟩),⟨⟨packedWord(7,40,288233369445213730,0x76c61b6d9a000000000049ccecde0675b6acf1fc863a115acfcfb784acac),packedWord(7,40,288234261582532238,0x76271260d2000000000076271260d25b3d38182976271260d2dfbaa23df7),packedWord(7,40,288233760638979340,0x780f926b4700000000005c8fe2699d6d0d6e504581fb59357ad99a2e805e),packedWord(7,40,288233760638979341,0x780f926b4700000000005c8fe2699d6d0d6e504581fb59357ad99a2e805e)⟩,⟨packedWord(7,43,288269135270667632,0x1d1457dc2b1fa28afb8563b76f4a3a7ba6ede9474f7400000000000d88af84dd880000000000),packedWord(7,44,288270995362475159,0x9c1df7ea3ac9c1df7ea3ac3a185873bfe594000eeeb1000000000001c5deb5b7871c5deb5b787),packedWord(7,44,288270054418070159,0x8797b4b4c3d8797b4b4c3d38bfd3cd0ad47c9a16b648000000000001bb5b2659d40db14923ef6),packedWord(7,44,288270054418070160,0x8797b4b4c3d8797b4b4c3d38bfd3cd0ad47c9a16b648000000000001bb5b2659d40db14923ef6)⟩⟩⟩
theorem q666xPayValid : q666xPay.Valid 7 := ⟨⟨q666xRead41Ok,q666xRead42Ok⟩,⟨q666xRead43Ok,⟨q666xRead44Ok,q666xRead45Ok⟩,⟨q666xRead44Ok,q666xRead45Ok⟩⟩,⟨q666xRead46Ok,⟨q666xRead41Ok,q666xRead42Ok⟩,⟨q666xRead41Ok,q666xRead42Ok⟩⟩,⟨q666xRead47Ok,⟨q666xRead9Ok,q666xRead11Ok⟩,⟨q666xRead9Ok,q666xRead11Ok⟩⟩⟩
theorem q666xCheck : Mixed.LeafData.refined q666xLeaf 7 pMidFive .long q666xInput q666xPay = true := by decide +kernel
theorem q666xDone  : Solved pMidFive .long 1 7 q666xInput := Mixed.refined q666xLeafValid q666xPayValid q666xCheck
end FreeOrder.FullInfo.Packed.GenFiveLong
