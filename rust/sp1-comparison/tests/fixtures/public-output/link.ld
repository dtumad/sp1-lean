OUTPUT_ARCH(riscv)
ENTRY(_start)
PHDRS {
  text PT_LOAD FLAGS(5);
  data PT_LOAD FLAGS(4);
}
SECTIONS {
  . = 0x78000000;
  .text : { *(.text.start) *(.text .text.*) } :text
  . = ALIGN(4096);
  .rodata : { *(.rodata .rodata.*) *(.srodata .srodata.*) } :data
  /DISCARD/ : { *(.comment) *(.eh_frame*) *(.riscv.attributes) }
}
