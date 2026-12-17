import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.MidTenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidTenLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q66xRead1 : Source := ((Grid.page6144.discount.append 512 Grid.page6656.discount).append 1024 (Grid.page5120.discount.append 512 Grid.page4608.discount))
private theorem q66xRead1Ok : q66xRead1.Valid 2048 Sample.v := ((Grid.verified6144.1.append Grid.verified6656.1).append (Grid.verified5120.1.append Grid.verified4608.1))
private def q66xRead2 : Source := (q66xRead1.block 10 0x600060000000000000005000300030000000000)
private theorem q66xRead2Ok : q66xRead2.Valid 10 Sample.v := (q66xRead1Ok.block (m:=10) (code:=0x600060000000000000005000300030000000000) (by decide +kernel))
private def q66xRead3 : Source := (((Grid.page6144.discount.append 512 Grid.page7168.discount).append 1024 (Grid.page5632.discount.append 512 Grid.page6656.discount)).append 2048 Grid.page5120.discount)
private theorem q66xRead3Ok : q66xRead3.Valid 2560 Sample.v := (((Grid.verified6144.1.append Grid.verified7168.1).append (Grid.verified5632.1.append Grid.verified6656.1)).append Grid.verified5120.1)
private def q66xRead4 : Source := (q66xRead3.block 10 0x900090007000700070004800280028001800180)
private theorem q66xRead4Ok : q66xRead4.Valid 10 Sample.v := (q66xRead3Ok.block (m:=10) (code:=0x900090007000700070004800280028001800180) (by decide +kernel))
private def q66xRead5 : Source := (Grid.page0.discount.pull 10 0x1108883419c68f72391c6e3)
private theorem q66xRead5Ok : q66xRead5.Valid 10 Sample.v :=
  (Grid.verified0.1.pullFull 10 0x1108883419c68f72391c6e3)
private def q66xRead6 : Source := (Grid.page0.discount.pull 10 0x1128983c1dc89072b95c8e4)
private theorem q66xRead6Ok : q66xRead6.Valid 10 Sample.v :=
  (Grid.verified0.1.pullFull 10 0x1128983c1dc89072b95c8e4)
private def q66xRead7 : Source := ((Grid.page3072.discount.append 512 Grid.page2560.discount).append 1024 Grid.page2048.discount)
private theorem q66xRead7Ok : q66xRead7.Valid 1536 Sample.v := ((Grid.verified3072.1.append Grid.verified2560.1).append Grid.verified2048.1)
private def q66xRead8 : Source := (q66xRead7.block 10 0x57d057d03180318001e03d801510151001e001e)
private theorem q66xRead8Ok : q66xRead8.Valid 10 Sample.v := (q66xRead7Ok.block (m:=10) (code:=0x57d057d03180318001e03d801510151001e001e) (by decide +kernel))
private def q66xRead9 : Source := (q66xRead7.block 10 0x57e057e03190319001f03d901520152001f001f)
private theorem q66xRead9Ok : q66xRead9.Valid 10 Sample.v := (q66xRead7Ok.block (m:=10) (code:=0x57e057e03190319001f03d901520152001f001f) (by decide +kernel))
private def q66xRead10 : Source := (((Grid.page2560.discount.pull 5 0x58e8f453c9e).append 5 (Grid.page2048.discount.pull 3 0x60311e)).append 8 (Grid.page1536.discount.pull 2 0xfa7d))
private theorem q66xRead10Ok : q66xRead10.Valid 10 Sample.v :=
  (((Grid.verified2560.1.pullFull 5 0x58e8f453c9e).append (Grid.verified2048.1.pullFull 3 0x60311e)).append (Grid.verified1536.1.pullFull 2 0xfa7d))
private def q66xRead11 : Source := (((Grid.aux3328.phi.append 256 Grid.aux3840.phi).append 512 (Grid.aux2560.phi.append 256 Grid.aux3584.phi)).append 1024 Grid.aux2816.phi)
private theorem q66xRead11Ok : q66xRead11.Valid 1280 Sample.phi := (((Grid.certified3328.phi.append Grid.certified3840.phi).append (Grid.certified2560.phi.append Grid.certified3584.phi)).append Grid.certified2816.phi)
private def q66xRead12 : Source := (q66xRead11.block 10 0x483048301e801e803e202a8012f012f00620062)
private theorem q66xRead12Ok : q66xRead12.Valid 10 Sample.phi := (q66xRead11Ok.block (m:=10) (code:=0x483048301e801e803e202a8012f012f00620062) (by decide +kernel))
private def q66xRead13 : Source := (((Grid.aux3328.dphi.append 256 Grid.aux3840.dphi).append 512 (Grid.aux2560.dphi.append 256 Grid.aux3584.dphi)).append 1024 Grid.aux2816.dphi)
private theorem q66xRead13Ok : q66xRead13.Valid 1280 Sample.dphi := (((Grid.certified3328.dphi.append Grid.certified3840.dphi).append (Grid.certified2560.dphi.append Grid.certified3584.dphi)).append Grid.certified2816.dphi)
private def q66xRead14 : Source := (q66xRead13.block 10 0x483048301e801e803e202a8012f012f00620062)
private theorem q66xRead14Ok : q66xRead14.Valid 10 Sample.dphi := (q66xRead13Ok.block (m:=10) (code:=0x483048301e801e803e202a8012f012f00620062) (by decide +kernel))
private def q66xRead15 : Source := (q66xRead13.block 10 0x484048401e901e903e302a90130013000630063)
private theorem q66xRead15Ok : q66xRead15.Valid 10 Sample.dphi := (q66xRead13Ok.block (m:=10) (code:=0x484048401e901e903e302a90130013000630063) (by decide +kernel))
private def q66xRead16 : Source := (((Grid.aux3328.sinc.append 256 Grid.aux3840.sinc).append 512 (Grid.aux2560.sinc.append 256 Grid.aux3584.sinc)).append 1024 Grid.aux2816.sinc)
private theorem q66xRead16Ok : q66xRead16.Valid 1280 Sample.sinc := (((Grid.certified3328.sinc.append Grid.certified3840.sinc).append (Grid.certified2560.sinc.append Grid.certified3584.sinc)).append Grid.certified2816.sinc)
private def q66xRead17 : Source := (q66xRead16.block 10 0x483048301e801e803e202a8012f012f00620062)
private theorem q66xRead17Ok : q66xRead17.Valid 10 Sample.sinc := (q66xRead16Ok.block (m:=10) (code:=0x483048301e801e803e202a8012f012f00620062) (by decide +kernel))
private def q66xRead18 : Source := (q66xRead16.block 10 0x484048401e901e903e302a90130013000630063)
private theorem q66xRead18Ok : q66xRead18.Valid 10 Sample.sinc := (q66xRead16Ok.block (m:=10) (code:=0x484048401e901e903e302a90130013000630063) (by decide +kernel))
private def q66xRead19 : Source := (((Grid.aux3328.th.append 256 Grid.aux3840.th).append 512 (Grid.aux2560.th.append 256 Grid.aux3584.th)).append 1024 Grid.aux2816.th)
private theorem q66xRead19Ok : q66xRead19.Valid 1280 Sample.th := (((Grid.certified3328.th.append Grid.certified3840.th).append (Grid.certified2560.th.append Grid.certified3584.th)).append Grid.certified2816.th)
private def q66xRead20 : Source := (q66xRead19.block 10 0x483048301e801e803e202a8012f012f00620062)
private theorem q66xRead20Ok : q66xRead20.Valid 10 Sample.th := (q66xRead19Ok.block (m:=10) (code:=0x483048301e801e803e202a8012f012f00620062) (by decide +kernel))
private def q66xRead21 : Source := (q66xRead19.block 10 0x484048401e901e903e302a90130013000630063)
private theorem q66xRead21Ok : q66xRead21.Valid 10 Sample.th := (q66xRead19Ok.block (m:=10) (code:=0x484048401e901e903e302a90130013000630063) (by decide +kernel))
def q66xInput : Cubes := ⟨⟨⟨packedWord(10,40,288231613102292992,0x60000000006000000000600000000030000000009000000000900000000060000000006000000000),true⟩,⟨packedWord(10,39,288231819260723200,0xc00000000180000000030000000001800000000f000000001e0000000024000000004800000000),true⟩⟩,⟨⟨packedWord(10,35,288230530083339632,0x3d70a3d717ae147ae2f5c28f5c5eb851eb89eb851eb8800000000000000000000000001eb851eb8bd70a3d71),true⟩,⟨packedWord(10,36,288230546576014049,0xb851eb853b851eb853b851eb853b851eb8533d70a3d710000000000000000000000000003d70a3d713d70a3d71),true⟩⟩,⟨⟨packedWord(10,42,288235127881110107,0x6f376db6dd5bcddb6db756f376db6dd4aa7c924929a45b6db6dea916db6db7a44e025c04ad138097012b),true⟩,⟨packedWord(10,42,288236242255941390,0x676696969699d9a5a5a5a53c560ce8d8177a1583548738ce8569e1ce33a15a72a9ed0e168caa7b4385a3),true⟩⟩,⟨⟨packedWord(10,39,288230881452792718,0x639213e2c00000000009d60b67a76f1d61af36d79b6d7fac89a65605089d60b67a770cae90031958be5c8479a8d739cb2),true⟩,⟨packedWord(10,39,288230928260150417,0x10d8c932b9018c52e355b6adc6e0e30f29ae90e12ef570e8000000000009a4dc27e9b0f29ae90e1783fedfbf2031dbf78c),true⟩⟩⟩
def q66xContract : ContractData := ⟨⟨q66xRead2,q66xRead4⟩,⟨⟨packedWord(10,35,288230412658933760,0xfc0000001f80000002d8000000070000000b80000001700000002d80000005b0000000),true⟩,⟨q66xRead5,q66xRead6⟩⟩,⟨⟨packedWord(10,38,288231028181434368,0x66c00000019b0000000a8400000025b0000000f500000003d40000000a840000002a10000000),true⟩,⟨q66xRead8,q66xRead9⟩⟩,⟨packedWord(10,41,288235873709850604,0x1c3c3c3c3e7739ce739eeb9ce739cf75ce739ce7b9c3c3c3c3e6e1e1e1e1f3),packedWord(10,41,288236843867169248,0x123760aaff742b06742d3a15833a169d0ac19d0b4d23760aaff691bb0557fb)⟩,⟨q66xRead10,q66xRead8⟩,⟨⟨q66xRead12,⟨q66xRead14,q66xRead15⟩⟩,⟨q66xRead12,⟨q66xRead14,q66xRead15⟩⟩⟩,⟨q66xRead17,q66xRead18⟩,⟨q66xRead20,q66xRead21⟩,⟨⟨packedWord(10,38,288231732360693929,0xd3399ed13f4ce67b44f66127c85759849f215d318f4b0a74fa34bebff0000000000000000000318f4b0a74c63d2c29d),packedWord(10,40,288231800961779939,0x810599e42b810599e42b4684e979e94684e979e92cb17674dd1519420a610000000000000000000010ab8b3d7710ab8b3d77)⟩,⟨packedWord(10,41,288233674755816256,0xf3f1d5f40879f8eafa0583a66566973bcd38a161aecb0a8564d7658542b25c3ebf4151ae1f5fa0a8d),packedWord(10,41,288234541730543718,0x110f20626f0887903137934ff1c83f30c27937a66982b7b3a094c15bd9d04934ff1c83f29a7f8e41f9)⟩,⟨packedWord(10,37,288230538360085252,0x2d7112d16b6b88968b530134c5531809a62a989c875ca2d00ba401fb000000000000000000135882d8fe9ac416c7f),packedWord(10,37,288230535738218943,0x2c28cd9b5361466cda928bb85a0f945dc2d07ca2ee1683ee2b983e5c000000000000000000148a0cdce6a45066e73)⟩,⟨packedWord(10,0,288230376151711744,0x0),true⟩,⟨packedWord(10,39,288231958916746219,0x781b3ec5faf0367d8bf5f050a78069c89121641b3f5f6c8df67ebed91bd43749667e286e92ccfc),true⟩⟩⟩
theorem q66xContractValid : q66xContract.Valid 10 := ⟨⟨q66xRead2Ok,q66xRead4Ok⟩,⟨q66xRead5Ok,q66xRead6Ok⟩,⟨q66xRead8Ok,q66xRead9Ok⟩,⟨q66xRead10Ok,q66xRead8Ok⟩,⟨⟨q66xRead12Ok,⟨q66xRead14Ok,q66xRead15Ok⟩⟩,⟨q66xRead12Ok,⟨q66xRead14Ok,q66xRead15Ok⟩⟩⟩,⟨q66xRead17Ok,q66xRead18Ok⟩,⟨q66xRead20Ok,q66xRead21Ok⟩⟩
theorem q66xCheck : Quick.ContractData.empty q66xContract 10 .long q66xInput = true := by decide +kernel
theorem q66xDone  : Solved pMidTen .long 1 10 q66xInput := Quick.empty q66xContractValid q66xCheck
end FreeOrder.FullInfo.Packed.GenMidTenLong
