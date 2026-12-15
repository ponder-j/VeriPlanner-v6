"""Offline command records use the same fixed argv grammar as Docker."""
from veriplanner.decomp.musl_prep import tools_config
from veriplanner.kernel.docker import pinned_image
from veriplanner.runtime.docker_runner import DockerRunner, MountSpec


def docker_argv(tool, args, folder, image_tool=None):
    tools = tools_config()["tools"]
    spec = tools[tool]
    image = pinned_image(tools[image_tool or tool]["image"])
    mount = DockerRunner()._mount_arg(MountSpec(folder,"/work",False))
    return ["docker","run","--rm","--network","none","--name","veriplanner-"+"1"*32,
            "--cpus",str(spec["cpu_slots"]),"--memory",f"{spec['mem_mb']}m",
            "--entrypoint",spec["bin"],"--mount",mount,image,*spec["default_args"],*args]
